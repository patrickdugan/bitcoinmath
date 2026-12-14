"use strict";
function audit16(I,read){
 const ck=(c,m)=>{if(!c)throw Error(m)};
 const cases=[];let ledgers=0,thresholdChecks=0,phaseChecks=0;
 for(const [policy,source] of [["fifo","activation15_r8_n32_fifo.json"],["critical","activation15_r8_n32_quarter.json"]]){
  const x=read(source),r=read("disposal16_"+policy+".json"),th=read("disposal16_"+policy+"_threshold.json"),p=x.profile,prior=x.choices.find(y=>y.name==="warm").best,phase=[];
  ck(r.prior.cost===prior.cost&&r.prior.errorUnits===prior.errorUnits&&r.prior.cycles===prior.liveCycles,"prior");
  const trace=(k,wait)=>{const t=x.traces[k],shift=k==="prep"?prior.prepDelay:prior.liveDelay;return{end:t.end+shift+(k==="prep"?0:wait),issues:t.issues.map(([t,n])=>[t+shift+(k==="B"&&t+shift>=r.cut?wait:0),n])}};
  for(const z of r.rows){
   const c={...r.weights,discard:z.discard};
   for(const k of ["prep","A","B"]){const q=I.audit(p,trace(k,z.wait),c,z[k].runs,z[k].drops);ck(q&&Object.keys(q).every(a=>q[a]===z[k][a]),"ledger");ledgers++}
   ck(z.cost===z.prep.cost+z.A.cost+z.B.cost&&z.cycles===prior.liveCycles+z.wait&&z.peak===prior.peak,"totals");
   const err=BigInt(prior.errorUnits)+BigInt(z.wait*((2*x.r+1)*x.N+2*p.capacity)),n=BigInt(x.ideal.num),d=BigInt(x.ideal.den),num=n*10000000000n-d*err,den=d*10000000000n;
   ck(err===BigInt(z.errorUnits)&&z.targetPassed===(100n*num>=99n*den)&&Math.abs(z.floor-Number(num<0n?0n:num)/Number(den))<1e-15,"fidelity");
  }
  for(let wait=0;wait<p.period;wait++){
   const tr=trace("B",wait),m=Math.floor(tr.end/p.period),d=Array(m+1).fill(0);for(const [t,n] of tr.issues)d[Math.floor(t/p.period)]+=n;
   let R=0,requiredPeak=0,at=0,peakDemand=0;
   for(let j=m;j>=1;j--){R=d[j]+Math.max(0,R-p.batch);if(R>requiredPeak){requiredPeak=R;at=j}peakDemand=Math.max(peakDemand,d[j])}
   const feasible=r.rows.some(z=>z.wait===wait);
   ck(feasible?requiredPeak<=p.capacity:requiredPeak>p.capacity,"phase certificate");phaseChecks++;
   phase.push({wait,requiredPeak,periodOfPeak:at,peakDemand,capacity:p.capacity,feasible});
  }
  const tr=trace("B",0),at=I.solve(p,tr,{...th.weights,discard:th.threshold}),below=I.solve(p,tr,{...th.weights,discard:th.threshold-1});
  ck(th.oldCost===prior.B.cost&&at.cost===th.oldCost&&below.cost<th.oldCost&&at.cost===th.at.cost&&below.cost===th.below.cost,"threshold endpoints");thresholdChecks+=2;
  const picks=r.picks.map(a=>({discard:a.discard,cost:a.best.cost,cycles:a.best.cycles,area:a.best.prep.area+a.best.A.area+a.best.B.area,discarded:a.best.prep.discarded+a.best.A.discarded+a.best.B.discarded,starts:a.best.prep.starts+a.best.A.starts+a.best.B.starts,floor:a.best.floor}));
  cases.push({policy,prior:r.prior,picks,phase,BobThreshold:th.threshold,BobNoDiscardCost:th.oldCost,thresholdBelow:th.below,thresholdAt:th.at});
 }
 return{status:"CCG16_FIXED_TRACE_AND_PHASE_CERTIFICATES_PASS",ledgers,thresholdChecks,phaseChecks,cases};
}
if(require.main===module)console.log(JSON.stringify(audit16(require("./disposal16.js")(),n=>require("./"+n)),null,2));
module.exports=audit16;
