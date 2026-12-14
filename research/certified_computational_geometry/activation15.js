"use strict";
// CCG-15: exact activation, warm-up and storage DP for fixed injection schedules.
function Activation15(){
  const ck=(x,m)=>{if(!x)throw Error(m)};
  const nat=x=>Number.isSafeInteger(x)&&x>=0;
  const fields=["on","starts","productive","produced","spilled","used","stock","peak","area","cost"];
  const zero=()=>Object.fromEntries(fields.map(k=>[k,0]));
  function inputs(p,trace,c){
    const {batch:B,capacity:H,period:P,ports:J}=p,{end,issues}=trace,{warm:W,on:O,start:S,hold:M,spill:V}=c;
    ck([B,H,P,J,W].every(x=>nat(x)&&x>0)&&[end,O,S,M,V].every(nat),"contract");
    const m=Math.floor(end/P),d=new Float64Array(m+1),sub=new Float64Array(m+1),len=new Float64Array(m+1);
    for(let j=0;j<=m;j++)len[j]=Math.min(P,end-j*P);
    let prev=-1,total=0;
    for(const [t,n] of issues){
      ck(nat(t)&&t<=end&&t>prev&&nat(n)&&n>0&&n<=J,"trace");
      const j=Math.floor(t/P);d[j]+=n;sub[j]+=n*(j*P+len[j]-t);total+=n;prev=t;
    }
    ck(nat(total)&&[m*O,m*S,end*H*M,m*B*V].every(nat)&&nat(m*O+m*S+end*H*M+m*B*V),"safe objective");
    return{B,H,P,W,O,S,M,V,m,d,sub,len,total};
  }
  // Independent cycle ledger: arrival after the Wth consecutive active
  // slot, withdrawals after arrival, area counted after withdrawals.
  function audit(p,trace,c,active){
    const z=inputs(p,trace,c),{B,H,P,W,O,S,M,V,m}=z;
    ck(active.length===m&&active.every(x=>x===0||x===1),"binary activation");
    const out=zero();let age=0,i=0;
    for(let t=0;t<=trace.end;t++){
      if(t>0&&t%P===0){
        const u=active[t/P-1];
        if(u){
          out.on++;if(age===0)out.starts++;
          age=Math.min(W,age+1);
          if(age===W){out.productive++;out.produced+=B;out.spilled+=Math.max(0,out.stock+B-H);out.stock=Math.min(H,out.stock+B)}
        }else age=0;
        out.peak=Math.max(out.peak,out.stock);
      }
      if(i<trace.issues.length&&trace.issues[i][0]===t){
        const n=trace.issues[i++][1];if(n>out.stock)return null;
        out.stock-=n;out.used+=n;
      }
      if(t<trace.end)out.area+=out.stock;
    }
    ck(i===trace.issues.length&&out.produced===out.used+out.spilled+out.stock,"conservation");
    out.cost=O*out.on+S*out.starts+M*out.area+V*out.spilled;
    ck(fields.every(k=>nat(out[k])),"safe ledger");return out;
  }
  function solve(p,trace,c){
    const z=inputs(p,trace,c),{B,H,W,O,S,M,V,m,d,sub,len,total}=z;
    if(d[0])return null;
    // Stock immediately before the next arrival and previous warm age.
    // Off (age=0), warming (1..W-1), or productive (W).
    const stride=H+1,K=stride*(W+1);
    ck(K<0x3fffffff,"state size");
    // Checkpoint every 512 periods; reconstruct the exact selected path
    // by replaying the Bellman transitions within each checkpoint block.
    const block=512,checkpoints=[new Float64Array(K).fill(Infinity)];
    checkpoints[0][0]=0;
    let prev=checkpoints[0],next=new Float64Array(K),reachable=0,transitions=0;
    function step(a,b,j,parents=null,offset=0,counts=false){
      b.fill(Infinity);if(parents)parents.fill(-1,offset,offset+K);
      for(let s=0;s<K;s++){
        const v=a[s];if(!Number.isFinite(v))continue;
        if(counts)reachable++;
        const x=s%stride,age=Math.floor(s/stride);
        for(let u=0;u<=1;u++){
          const age2=u?Math.min(W,age+1):0,deposit=u&&age2===W?B:0,y=Math.min(H,x+deposit);
          if(y<d[j])continue;
          const stock=y-d[j],area=y*len[j]-sub[j],spilled=x+deposit-y,k=age2*stride+stock;
          ck(area>=0,"period area");if(counts)transitions++;
          const cost=v+u*O+Number(u&&age===0)*S+M*area+V*spilled;
          if(cost<b[k]){b[k]=cost;if(parents)parents[offset+k]=2*s+u}
        }
      }
    }
    for(let j=1;j<=m;j++){
      step(prev,next,j,null,0,true);
      if(j%block===0||j===m)checkpoints.push(new Float64Array(next));
      // Never overwrite a retained checkpoint.
      prev=new Float64Array(next);
    }
    let best=Infinity,state=-1;
    for(let s=0;s<K;s++)if(prev[s]<best){best=prev[s];state=s}
    if(state<0)return null;
    const active=Array(m).fill(0);let end=m,idx=checkpoints.length-1;
    while(end){
      const start=Math.floor((end-1)/block)*block,n=end-start,parents=new Int32Array(n*K);
      let a=new Float64Array(checkpoints[idx-1]),b=new Float64Array(K);
      for(let j=start+1;j<=end;j++){step(a,b,j,parents,(j-start-1)*K);[a,b]=[b,a]}
      ck(a[state]===checkpoints[idx][state],"checkpoint replay");
      for(let j=end;j>start;j--){
        const u=parents[(j-start-1)*K+state];ck(u>=0,"predecessor");active[j-1]=u%2;state=Math.floor(u/2);
      }
      end=start;idx--;
    }
    ck(state===0&&idx===0,"initial state replay");
    const out=audit(p,trace,c,active);ck(out&&out.used===total&&out.cost===best,"optimal ledger");
    // Compress activation sequence to inclusive run endpoints.
    const runs=[];
    for(let i=0;i<m;i++)if(active[i]){if(runs.length&&runs.at(-1)[1]===i)runs.at(-1)[1]=i+1;else runs.push([i+1,i+1])}
    ck(runs.length===out.starts,"run count");
    return{...out,runs,states:K,periods:m,reachable,transitions,checkpointSlots:checkpoints.length*K,backtrackSlots:Math.min(block,m)*K};
  }
  function brute(p,trace,c){
    const m=Math.floor(trace.end/p.period);ck(m<=16,"brute horizon");
    let best=Infinity,feasible=0;
    for(let mask=0;mask<2**m;mask++){
      const x=audit(p,trace,c,Array.from({length:m},(_,i)=>(mask>>i)&1));
      if(x){best=Math.min(best,x.cost);feasible++}
    }
    return{best,feasible};
  }
  function tests(){
    let cases=0,feasible=0,infeasible=0,warmInfeasible=0;
    const profiles=[{period:1,batch:2,capacity:2,ports:2},{period:2,batch:3,capacity:4,ports:3},{period:2,batch:4,capacity:2,ports:3},{period:3,batch:1,capacity:3,ports:2}];
    for(const p of profiles)for(let k=0;k<256;k++){
      let v=k;const issues=[];
      for(let j=1;j<=4;j++){const n=v%4;v=Math.floor(v/4);if(n&&n<=p.ports)issues.push([j*p.period+(j%2?0:p.period-1),n])}
      const trace={end:5*p.period-1,issues};
      for(const warm of [1,2,3])for(const [on,start,hold,spill] of [[1,0,0,0],[3,11,1,2],[0,7,2,0]]){
        const c={warm,on,start,hold,spill},a=solve(p,trace,c),b=brute(p,trace,c);
        ck(Boolean(a)===Boolean(b.feasible)&&(!a||a.cost===b.best),"Bellman vs exhaustive activation");cases++;
        if(a){feasible++;ck(audit(p,trace,c,Array.from({length:a.periods},(_,i)=>Number(a.runs.some(([l,h])=>l<=i+1&&i+1<=h)))).cost===a.cost,"run ledger")}else{infeasible++;if(warm>1)warmInfeasible++}
      }
    }
    // Long checkpoint crossing and a two-cycle warm-up obstruction.
    const p={period:2,batch:2,capacity:3,ports:2},c={warm:2,on:7,start:13,hold:1,spill:2};
    const early={end:4,issues:[[2,1]]};ck(solve(p,early,c)===null,"initial warm-up");
    const trace={end:2050,issues:[[4,1],[1024,2],[1026,1],[2048,2]]},a=solve(p,trace,c);
    ck(a&&a.periods===1025&&a.used===6&&a.checkpointSlots===4*a.states,"checkpoint witness");
    return{status:"CCG15_ACTIVATION_OPTIMA_PASS",cases,feasible,infeasible,warmInfeasible,checkpointWitness:a};
  }
  function shifted(trace,delay){return{end:trace.end+delay,issues:trace.issues.map(([t,n])=>[t+delay,n])}}
  function activationProfile(p,name){
    // Integer illustrative weights: one full productive or warm slot
    // costs 16B, and a startup costs k such slots. Storage and spills
    // carry their own additive prices. No energy units are implied.
    const config={zero:[1,0,0,0],cold:[1,8,1,1],warm:[2,8,1,1],warmHigh:[3,64,1,1]}[name];
    ck(config,"weight profile");
    const [warm,k,hold,spill]=config;
    return{warm,on:16*p.batch,start:k*16*p.batch,hold,spill};
  }
  function evaluate(t,name){
    const p=t.profile,c=activationProfile(p,name),P=p.period,maxDelay=(c.warm-1)*P;
    const traces={prep:t.prep.bank,A:t.live.banks.A,B:t.live.banks.B};
    const prepChoices=[],liveChoices=[];
    for(const delay of [...new Set([0,maxDelay])]){
      const a=solve(p,shifted(traces.prep,delay),c);
      if(a)prepChoices.push({delay,bank:a});
      const A=solve(p,shifted(traces.A,delay),c),B=solve(p,shifted(traces.B,delay),c);
      if(A&&B)liveChoices.push({delay,A,B,cost:A.cost+B.cost});
    }
    const rows=[],U=10000000000n,n=BigInt(t.ideal.num),d=BigInt(t.ideal.den);
    for(const a of prepChoices)for(const z of liveChoices){
      // Delay the entire fixed gate timeline. Charge supplied data and
      // the offline mask during live pre-roll, and the prior prep peak
      // during offline pre-roll. Bank reservation remains unchanged.
      const extraArea=a.delay*t.prep.peak+z.delay*((2*t.r+2)*t.N+2*p.capacity);
      const error=BigInt(t.errorUnits)+BigInt(extraArea),num=n*U-d*error,den=d*U;
      const floor=Number(num<0n?0n:num)/Number(den);
      rows.push({prepDelay:a.delay,liveDelay:z.delay,prepCycles:t.prep.worst+a.delay,liveCycles:t.live.cycles+z.delay,peak:t.peak,extraArea,errorUnits:String(error),floor,targetPassed:100n*num>=99n*den,cost:a.bank.cost+z.cost,prep:a.bank,A:z.A,B:z.B});
    }
    const best=rows.sort((a,b)=>a.cost-b.cost||a.liveCycles-b.liveCycles||a.prepCycles-b.prepCycles)[0]??null;
    return{name,weights:c,feasible:rows.length,best,rows};
  }
  function summarizeTrace(t){
    const {profile:p}=t,choices=["zero","cold","warm","warmHigh"].map(name=>evaluate(t,name));
    return{r:t.r,N:t.N,w:t.w,label:t.label,policy:t.policy,profile:p,q:t.qPer,packet:t.packet,prior:{liveCycles:t.live.cycles,prepCycles:t.prep.worst,peak:t.peak,errorUnits:t.errorUnits,fidelityFloor:t.fidelityFloor},ideal:t.ideal,choices,traces:{prep:{end:t.prep.bank.end,issues:t.prep.bank.issues},A:{end:t.live.banks.A.end,issues:t.live.banks.A.issues},B:{end:t.live.banks.B.end,issues:t.live.banks.B.issues}}};
  }
  return{audit,solve,tests,evaluate,summarizeTrace};
}
if(require.main===module){const a=process.argv.slice(2);let v;if(a[0]==="--trace"){const B=require("./compiler08.js")(),C=require("./compiler09.js")(B),D=require("./compiler10.js")(B,C),E=require("./compiler11.js")(B,D),J=require("./compiler12.js")(B,D,E),K=require("./compiler13.js")(B,D,E,J),P=require("./compiler14.js")(B,D,E,J,K);v=Activation15().summarizeTrace(P.trace(...a.slice(1,5).map(Number),...a.slice(5,8)))}else v=Activation15().tests();console.log(JSON.stringify(v,null,2))}
module.exports=Activation15;
