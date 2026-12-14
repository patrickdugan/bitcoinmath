"use strict";
// CCG-15: audit activation ledgers and select within the finite registry.
function aggregate15(A,read,N){
 const ck=(x,m)=>{if(!x)throw Error(m)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const c=N===16?{names:["direct","prefix11","suffix13","full","fifo"],caps:[492,717,1105,null]}:N===32?{names:["direct","prefix11","quarter","fan-full13","fifo"],caps:[1684,1738,2778,null]}:null;
 ck(c,"size");
 const prior=read("ccg14_r8_n"+N+".json"),rows=c.names.map(k=>read("activation15_r8_n"+N+"_"+k+".json"));
 const historical=read("inventory14_r8_n"+N+".json");
 let banks=0,plans=0,priorMatches=0,oldGreedyMatches=0;
 const compact=x=>({label:x.label,policy:x.policy,cost:x.row.cost,cycles:x.row.liveCycles,prepCycles:x.row.prepCycles,peak:x.row.peak,floor:x.row.floor,starts:x.row.A.starts+x.row.B.starts+x.row.prep.starts,active:x.row.A.on+x.row.B.on+x.row.prep.on,produced:x.row.A.produced+x.row.B.produced+x.row.prep.produced,occupied:x.row.A.area+x.row.B.area+x.row.prep.area,prepDelay:x.row.prepDelay,liveDelay:x.row.liveDelay});
 for(const x of rows){
   const q=prior.rows.find(y=>y.label===x.label&&y.policy===x.policy&&y.profile===x.profile.name);
   ck(q&&q.live.cycles===x.prior.liveCycles&&q.prep.worst===x.prior.prepCycles&&q.peak===x.prior.peak&&q.errorUnits===x.prior.errorUnits&&eq(q.ideal,x.ideal)&&eq(q.fidelityFloor,x.prior.fidelityFloor),"prior matched schedule");
   for(const k of ["prep","A","B"]){const orig=k==="prep"?q.prep.bank:q.live.banks[k],trace=x.traces[k];ck(trace.end===orig.end&&trace.issues.reduce((a,b)=>a+b[1],0)===orig.used,"original demand count")}
   priorMatches++;
   for(const w of x.choices){
    ck(w.feasible===w.rows.length&&w.rows.length>0&&eq(w.best,w.rows[0])&&w.rows.every(z=>z.cost>=w.best.cost),"registered delay options");
    for(const z of w.rows){
     for(const k of ["prep","A","B"]){
      const d=k==="prep"?z.prepDelay:z.liveDelay,tr=x.traces[k],shift={end:tr.end+d,issues:tr.issues.map(([t,n])=>[t+d,n])},y=z[k],on=Array(y.periods).fill(0);
      for(const [a,b] of y.runs){ck(a>=1&&b>=a&&b<=on.length,"run bounds");for(let i=a;i<=b;i++){ck(!on[i-1],"run overlap");on[i-1]=1}}
      const v=A.audit(x.profile,shift,w.weights,on);ck(v&&Object.keys(v).every(k=>v[k]===y[k]),"independent activation ledger");banks++;
     }
     ck(z.cost===z.A.cost+z.B.cost+z.prep.cost&&z.liveCycles===x.prior.liveCycles+z.liveDelay&&z.prepCycles===x.prior.prepCycles+z.prepDelay&&z.peak===x.prior.peak,"plan totals");
     ck(z.extraArea===z.prepDelay*q.prep.peak+z.liveDelay*((2*x.r+2)*x.N+2*x.profile.capacity),"pre-roll allocation");
     const err=BigInt(x.prior.errorUnits)+BigInt(z.extraArea),n=BigInt(x.ideal.num),d=BigInt(x.ideal.den),num=n*10000000000n-d*err,den=d*10000000000n;
     ck(err===BigInt(z.errorUnits)&&z.targetPassed===(100n*num>=99n*den)&&Math.abs(z.floor-Number(num<0n?0n:num)/Number(den))<1e-15,"rational fidelity");plans++;
    }
   }
   if(x.label===historical.label&&x.policy===historical.policy){
    const z=x.choices.find(w=>w.name==="zero").best;
    for(const k of ["prep","A","B"]){ck(eq(x.traces[k].issues,historical.traces[k])&&x.traces[k].end===historical.banks[k].base.end&&z[k].on===historical.banks[k].full.batches,"CCG14A exact minimum batch agreement");oldGreedyMatches++}
   }
 }
 const selections=[],frontiers=[];
 for(const weight of ["zero","cold","warm","warmHigh"]){
   const xs=rows.flatMap(x=>x.choices.find(y=>y.name===weight).rows.map(row=>({label:x.label,policy:x.policy,row}))),sort=(a,b)=>a.row.cost-b.row.cost||a.row.liveCycles-b.row.liveCycles||a.row.peak-b.row.peak||a.row.prepCycles-b.row.prepCycles||a.label.localeCompare(b.label)||a.policy.localeCompare(b.policy);
   const direct=xs.filter(x=>x.label==="direct"&&x.row.targetPassed).sort((a,b)=>a.row.liveCycles-b.row.liveCycles||sort(a,b))[0];
   ck(direct,"qualified direct baseline");const directCycles=direct.row.liveCycles,qual=xs.filter(x=>x.row.targetPassed);
   for(const cap of c.caps)for(const pct of [100,98,97,96,95]){
     const deadline=Math.floor(directCycles*pct/100),pool=qual.filter(x=>(cap===null||x.row.peak<=cap)&&x.row.liveCycles<=deadline).sort(sort);
     selections.push({weight,cap,pct,deadline,directCycles,winner:pool.length?compact(pool[0]):null,pool:pool.length});
   }
   const pareto=qual.filter(x=>!qual.some(y=>y!==x&&y.row.cost<=x.row.cost&&y.row.liveCycles<=x.row.liveCycles&&y.row.peak<=x.row.peak&&(y.row.cost<x.row.cost||y.row.liveCycles<x.row.liveCycles||y.row.peak<x.row.peak))).sort(sort).map(compact);
   frontiers.push({weight,direct:compact(direct),pareto,variants:rows.map(x=>compact({label:x.label,policy:x.policy,row:x.choices.find(y=>y.name===weight).best}))});
 }
 return{status:"CCG15_REGISTRY_PASS",N,q:rows[0].q,profile:rows[0].profile,caps:c.caps,checks:{priorMatches,banks,plans,oldGreedyMatches,selectionCases:selections.length,qualified:selections.filter(y=>y.winner).length},selections,frontiers};
}
if(require.main===module)console.log(JSON.stringify(aggregate15(require("./activation15.js")(),n=>require("./"+n),Number(process.argv[2])),null,2));
module.exports=aggregate15;
