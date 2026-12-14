"use strict";
// Independently audit the completed CCG-14 receipt shards. This is not a fresh gate simulation.
function aggregate14(read){
  const ck=(x,m)=>{if(!x)throw Error(m)},sum=a=>a.reduce((s,x)=>s+x,0),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const names=["ccg14_r8_n16.json","ccg14_r8_n32.json","ccg14_r16_n32.json",...["stream4","batch4-small","batch4-buffered","batch16-buffered"].map(x=>"ccg14_r8_n64_"+x+".json")];
  const tests=["ccg14_tests_small.json","ccg14_tests_large0.json"].map(read),reuse=read("ccg14_reuse.json"),parts=names.map(read),rows=parts.flatMap(x=>x.rows),sels=parts.flatMap(x=>x.selected);
  ck(tests.every(x=>x.status==="CCG14_TESTS_PASS")&&eq(tests[0].banks,tests[1].banks)&&reuse.status==="CCG14_REUSE_WITNESS_PASS"&&reuse.serializedWidth<reuse.originalWidth,"test receipts");
  const channels=tests.flatMap(x=>x.channels);
  ck(channels.length===27&&channels.every(x=>x.garbage===0&&Math.abs(x.fidelity-x.expected)<1e-9&&Math.abs(x.mass-1)<1e-9&&x.measureErr<1e-10),"channel check");
  const rank=(a,b)=>a.live.cycles-b.live.cycles||a.live.reservedArea-b.live.reservedArea||a.live.T-b.live.T||a.peak-b.peak||a.label.localeCompare(b.label)||a.policy.localeCompare(b.policy);
  const small=x=>x?{label:x.label,policy:x.policy,cycles:x.live.cycles,localDepth:x.live.localDepth,peak:x.peak,T:x.live.T,fidelity:x.fidelityFloor.decimal,slots:x.live.reservedArea,oldPeak:Math.max(x.live.oldPeakAlice,x.live.oldPeakBob)}:null;
  const best=[],bankChecks=[],unique=new Set();
  let rowChecks=0,stageChecks=0,selectionChecks=0;
  for(const x of parts){
    ck(x.status==="CCG14_RESOURCE_PASS"&&x.rows.length===14*x.profiles.length,"resource shard");
    const selections=[];
    for(const p of x.profiles){
      const group=x.rows.filter(r=>r.profile===p.name),d=group.filter(r=>r.label==="direct").sort(rank)[0];
      ck(group.length===14,"registered group");
      function bank(b,end){
        ck(b.audited&&b.end===end&&b.produced===Math.floor(end/p.period)*p.batch&&b.produced===b.used+b.spilled+b.stock&&b.area<=p.capacity*end&&b.peak<=p.capacity&&b.stock<=p.capacity&&b.maxIssue<=p.ports,"bank receipt invariant");bankChecks.push(1);
      }
      for(const r of group){
        const k=[x.r,x.N,p.name,r.label,r.policy].join(",");ck(!unique.has(k)&&r.r===x.r&&r.N===x.N&&r.w===x.w&&r.qPer===x.qPer,"row key");unique.add(k);
        const a=r.prep,L=r.live;
        bank(a.bank,a.worst);bank(L.banks.A,L.cycles);bank(L.banks.B,L.cycles);
        ck(a.bank.used===a.T&&L.banks.A.used+L.banks.B.used===L.T,"issued T");
        ck(L.cycles===L.localDepth+L.linkCycles&&L.localDepth===3+sum(L.stages.map(s=>s.depth))&&L.T===sum(L.stages.map(s=>s.T))&&L.meas===sum(L.stages.map(s=>s.measurements))&&L.total===3*r.N+sum(L.stages.map(s=>s.total)),"live sums");
        ck(a.T===sum(a.rows.map(s=>s.T))&&a.total===sum(a.rows.map(s=>s.total))&&a.worst===sum(a.rows.map(s=>s.span)),"prep sums");
        ck(L.activeArea<=L.lifetimeArea&&L.lifetimeArea<=L.reservedArea&&L.reservedArea<=L.allocatedArea&&L.bankReserved===2*p.capacity*L.cycles&&L.bankOccupied===L.banks.A.area+L.banks.B.area,"memory accounting");
        ck(L.peakAlice<=L.oldPeakAlice&&L.peakBob<=L.oldPeakBob&&r.peak===Math.max(a.peak,L.peakAlice,L.peakBob),"width accounting");
        for(const s of L.stages){ck(s.end-s.start===s.depth&&s.depth>=s.lower&&s.lower>=s.critical&&s.width===s.persistent+s.scratchPeak&&s.width<=s.originalWidth&&s.scratchPeak<=s.scratchUsed&&s.slotArea===s.persistent*s.depth+s.scratchArea&&s.reservedArea===s.width*s.depth&&s.originalArea===s.originalWidth*s.depth&&s.slotArea<=s.reservedArea,"live stage receipt");stageChecks++}
        for(const s of a.rows){ck(s.span>=s.lower,"prep stage bound");stageChecks++}
        const T=a.T+L.T,M=a.meas+L.meas,C=a.total+L.total-T-M;
        const err=10n*BigInt(C)+100n*BigInt(T+M)+1001n*BigInt(r.packet)+BigInt(a.area+L.reservedArea+1000*r.N);
        const n=BigInt(r.ideal.num),d0=BigInt(r.ideal.den),den=d0*10000000000n,num=n*10000000000n-d0*err,clamp=num<0n?0n:num;
        ck(err===BigInt(r.errorUnits)&&clamp*BigInt(r.fidelityFloor.den)===BigInt(r.fidelityFloor.num)*den&&r.targetPassed===(100n*num>=99n*den),"exact fidelity receipt");rowChecks++;
      }
      for(const limit of [...x.limits,null]){
        const pool=group.filter(r=>r.label!=="direct"&&(limit===null||r.peak<=limit)),earlier=pool.filter(r=>["prefix11","stream11","half12"].includes(r.label)).sort(rank)[0],winner=pool.sort(rank)[0];
        const q=pool.filter(r=>r.targetPassed&&d.targetPassed&&r.live.cycles<d.live.cycles&&(limit===null||d.peak<=limit)).sort(rank)[0];
        selections.push({profile:p.name,limit,direct:small(d),earlier:small(earlier),best:small(winner),qualified:small(q),pool:pool.length});
      }
      const w=group.filter(r=>r.label!=="direct").sort(rank)[0];
      best.push({r:x.r,N:x.N,w:x.w,qPer:x.qPer,profile:p.name,packet:small(w),direct:small(d),qualified:w.targetPassed&&d.targetPassed&&w.live.cycles<d.live.cycles,unusedSupplyFraction:(w.live.banks.A.spilled+w.live.banks.B.spilled)/(w.live.banks.A.produced+w.live.banks.B.produced)});
    }
    ck(eq(selections,x.selected),"selection replay");selectionChecks+=selections.length;
  }
  const counts={resourceRows:rows.length,bankAudits:bankChecks.length,stageAudits:stageChecks,selections:selectionChecks,qualifiedSelections:sels.filter(x=>x.qualified).length,exactFidelityRechecks:rowChecks,coherentChannels:channels.length,localOutcomeChecks:sum(channels.map(x=>x.local)),bankFixtures:tests[0].banks.cases,intervalFixtures:tests[0].banks.colorCases,reuseWitnessCases:reuse.cases};
  ck(counts.resourceRows===224&&counts.bankAudits===672&&counts.stageAudits===1472&&counts.selections===60,"sweep totals");
  const memory={strictPeakSavingsRows:rows.filter(x=>Math.max(x.live.oldPeakAlice,x.live.oldPeakBob)>Math.max(x.live.peakAlice,x.live.peakBob)).length,maxPeakSlotsSaved:Math.max(...rows.map(x=>Math.max(x.live.oldPeakAlice,x.live.oldPeakBob)-Math.max(x.live.peakAlice,x.live.peakBob))),maxStageSlotsSaved:Math.max(...rows.flatMap(x=>x.live.stages.map(s=>s.originalWidth-s.width))),maxStageWidthReductionPercent:Math.max(...rows.flatMap(x=>x.live.stages.map(s=>100*(1-s.width/s.originalWidth)))),maxReservedAreaReductionPercent:Math.max(...rows.map(x=>100*(1-x.live.reservedArea/x.live.allocatedArea))),maxLifetimeAreaReductionPercent:Math.max(...rows.map(x=>100*(1-x.live.lifetimeArea/x.live.allocatedArea)))};
  return{status:"CCG14_RESOURCE_SWEEP_PASS_COHERENT_PARTIAL",counts,memory,reuse,maximumFidelityDiscrepancy:Math.max(...channels.map(x=>Math.abs(x.fidelity-x.expected))),maximumLocalMeasurementDiscrepancy:Math.max(...channels.map(x=>x.measureErr)),zeroGarbage:channels.every(x=>x.garbage===0),uncompleted:["compiler14.js --tests large 1 (tool timeout)","compiler14.js --tests large 2 (not run)"],best,selected:sels,resourceShards:names};
}
if(require.main===module)console.log(JSON.stringify(aggregate14(n=>require("./"+n)),null,2));
module.exports=aggregate14;
