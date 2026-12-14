"use strict";
// CCG-17: fixed-magic-order earliest scheduling and phase-aware correction retiming.
function Retiming17(P,I){
  const ck=(x,m)=>{if(!x)throw Error(m)},H=P.helpers;
  const isT=g=>g[0]==="T"||g[0]==="TD";
  const sum=a=>a.reduce((x,y)=>x+y,0),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  // Exact earliest schedule for a prescribed total order of magic starts.
  // The order is public, and is extracted from a legal schedule or fixture.
  function fixed(G,b,p,start,order){
    const {g,n,pred,succ,dur}=G,T=order.length;
    ck(T===G.T&&new Set(order).size===T&&order.every(i=>i>=0&&i<n&&isT(g[i])),"magic order");
    const wait=H.heap((a,b)=>a.t<b.t||a.t===b.t&&a.i<b.i),c=H.heap((a,b)=>a<b),ready=new Uint8Array(n);
    const indeg=Int32Array.from(pred,a=>a.length),avail=new Float64Array(n).fill(start),ts=new Float64Array(n).fill(-1),te=new Float64Array(n).fill(-1);
    for(let i=0;i<n;i++)if(!indeg[i])wait.push({i,t:start});
    b.advance(start);const stock0=b.stock;
    let t=start,end=start,k=0,done=0;
    function fire(i){
      ck(ts[i]<0&&avail[i]<=t,"readiness");ts[i]=t;te[i]=t+dur[i];end=Math.max(end,te[i]);done++;
      for(const [j,lag] of succ[i]){avail[j]=Math.max(avail[j],te[i]+lag);if(--indeg[j]===0)wait.push({i:j,t:avail[j]})}
    }
    while(done<n){
      b.advance(t);
      while(wait.length&&wait.peek().t<=t){const {i}=wait.pop();if(isT(g[i]))ready[i]=1;else c.push(i)}
      while(c.length)fire(c.pop());
      let used=0,limit=Math.min(p.ports,b.stock);
      while(k<T&&ready[order[k]]&&used<limit){fire(order[k++]);used++}
      b.take(used);
      if(done===n)break;
      let next=wait.length?wait.peek().t:Infinity;
      if(k<T&&ready[order[k]])next=Math.min(next,b.stock>0?t+1:b.next());
      ck(Number.isFinite(next)&&next>t,"incompatible magic order or deadlock");t=next;
    }
    b.advance(end);ck(k===T,"magic count");
    for(let i=0;i<n;i++){ck(ts[i]>=start&&te[i]-ts[i]===dur[i],"duration");for(const [j,l] of pred[i])ck(ts[i]>=te[j]+l,"dependency")}
    for(let i=1;i<T;i++)ck(ts[order[i]]>=ts[order[i-1]],"fixed order");
    return{start,end,span:end-start,ts,te,stock0,critical:G.critical,edges:sum(pred.map(x=>x.length))};
  }
  function ordered(G,S){return G.g.map((g,i)=>i).filter(i=>isT(G.g[i])).sort((a,b)=>S.ts[a]-S.ts[b]||a-b)}
  function injections(G,S){
    const m=new Map();
    for(let i=0;i<G.n;i++)if(isT(G.g[i]))m.set(S.ts[i],(m.get(S.ts[i])||0)+1);
    return [...m].sort((a,b)=>a[0]-b[0]);
  }
  // Independent cycle-wise validator used by the small exact oracle.
  function feasible(p,issues,end){
    const m=new Map(issues);let stock=0;
    for(let t=0;t<=end;t++){
      if(t&&t%p.period===0)stock=Math.min(p.capacity,stock+p.batch);
      const n=m.get(t)||0;if(n>p.ports||n>stock)return false;stock-=n;
    }
    return true;
  }
  function fixture(mask,edges,n=4){
    const g=Array.from({length:n},(_,i)=>[(mask>>i&1)?"T":"X",i]),pred=Array.from({length:n},()=>[]),succ=Array.from({length:n},()=>[]),dur=Int32Array.from(g,(a,i)=>isT(a)?1:1+(i%2));let bit=0;
    for(let j=1;j<n;j++)for(let i=0;i<j;i++,bit++)if(edges>>bit&1){const lag=(i+j)%3===0?1:0;pred[j].push([i,lag]);succ[i].push([j,lag])}
    const tail=new Float64Array(n);
    for(let i=n-1;i>=0;i--)tail[i]=dur[i]+Math.max(0,...succ[i].map(([j,l])=>tail[j]+l));
    return{g,n,pred,succ,dur,tail,T:g.filter(isT).length,critical:Math.max(...tail)};
  }
  // Exhaustively enumerate magic-start times for these tiny topologically
  // indexed fixtures; for a given set of starts, nonmagic gates are ASAP.
  // Independent supply check uses every cycle, not the event allocator.
  function brute(G,p,start,bound){
    const ts=[],te=[],m=new Map();let best=Infinity,nodes=0;
    function rec(i,previousT,finish){
      nodes++;
      if(i===G.n){best=Math.min(best,finish);return}
      let t=start;
      for(const [j,l] of G.pred[i])t=Math.max(t,te[j]+l);
      const magic=isT(G.g[i]);if(magic)t=Math.max(t,previousT);
      const hi=magic?Math.min(bound,best)-G.dur[i]:t;
      for(let s=t;s<=hi;s++){
        const e=s+G.dur[i];if(e>bound||e>=best)continue;
        if(magic){m.set(s,(m.get(s)||0)+1);if(!feasible(p,[...m],s)){const v=m.get(s)-1;if(v)m.set(s,v);else m.delete(s);continue}}
        ts[i]=s;te[i]=e;rec(i+1,magic?s:previousT,Math.max(finish,e));
        if(magic){const v=m.get(s)-1;if(v)m.set(s,v);else m.delete(s)}
      }
    }
    rec(0,start,start);return{best,nodes};
  }
  function tests(){
    let cases=0,magicCases=0,edges=0,nodes=0,phaseChecks=0;
    const ps=[{period:1,batch:1,capacity:2,ports:1},{period:3,batch:2,capacity:3,ports:2},{period:2,batch:3,capacity:2,ports:1}];
    for(let e=0;e<64;e++)for(const mask of [0,1,5,10,15])for(const p of ps)for(const start of [0,2]){
      const G=fixture(mask,e),order=G.g.map((_,i)=>i).filter(i=>isT(G.g[i])),b=H.bank(p),a=fixed(G,b,p,start,order),r=brute(G,p,start,a.end),z=H.bankStats(p,b,true);
      ck(a.end===r.best&&eq(injections(G,a),z.issues)&&feasible(p,z.issues,z.end),"fixed order optimum");
      cases++;if(G.T)magicCases++;edges+=a.edges;nodes+=r.nodes;
      // Moving a start forward by one period is feasible by waiting
      // a whole period before replaying the original schedule.
      const b2=H.bank(p),v=fixed(G,b2,p,start+p.period,order);
      ck(v.end<=a.end+p.period,"period translation bound");phaseChecks++;
    }
    return{status:"CCG17_FIXED_ORDER_OPTIMA_PASS",cases,magicCases,dependencyEdges:edges,oracleNodes:nodes,phaseChecks};
  }
  const shifted=(t,d)=>({end:t.end+d,issues:t.issues.map(([x,n])=>[x+d,n])});
  function bankBefore(p,prefix,start){
    const b=H.bank(p);for(const [t,n] of prefix){ck(t<start,"prefix cut");b.advance(t);b.take(n)}
    b.advance(start);return b;
  }
  function reserve(p,trace){
    const d=Array(Math.floor(trace.end/p.period)+1).fill(0);for(const [t,n] of trace.issues)d[Math.floor(t/p.period)]+=n;
    let R=0,peak=0;for(let j=d.length-1;j>=1;j--){R=d[j]+Math.max(0,R-p.batch);peak=Math.max(peak,R)}
    return{initial:R,peak,early:d[0]};
  }
  function evaluate(x,old,prices=[16]){
    const p=x.profile,warm=x.choices.find(a=>a.name==="warm"),prior=warm.best,c0=warm.weights;
    const program=H.registry(x.r,x.N,x.w).find(a=>a[0]===x.label)?.[1];
    ck(program&&program.codeLen===x.packet,"program");
    const s=program.stages[2],G=H.graph(s),stage=old.live.stages[2];
    ck(s.name==="B_correct"&&G.T===stage.T&&G.n===stage.total&&G.s.width===stage.originalWidth,"correction identity");
    const ts={prep:shifted(x.traces.prep,prior.prepDelay),A:shifted(x.traces.A,prior.liveDelay),B:shifted(x.traces.B,prior.liveDelay)};
    const cut=stage.start+prior.liveDelay,prefix=ts.B.issues.filter(([t])=>t<cut),baseline=ts.B.issues.filter(([t])=>t>=cut),baseEnd=stage.end+prior.liveDelay;
    ck(baseEnd===prior.liveCycles&&sum(baseline.map(a=>a[1]))===G.T,"baseline trace");
    const b0=bankBefore(p,prefix,cut),S0=H.schedule(G,b0,p,cut,x.policy),L0=H.lifetimes(G,S0);
    ck(S0.end===baseEnd&&eq(injections(G,S0),baseline)&&L0.width===stage.width&&L0.reservedArea===stage.reservedArea,"baseline correction replay");
    const orders={};for(const pol of ["fifo","critical"]){const b=bankBefore(p,prefix,cut),S=H.schedule(G,b,p,cut,pol);orders[pol]=ordered(G,S)}
    const plans=[],schedules=[],traceMap=new Map(),U=10000000000n,n=BigInt(x.ideal.num),d=BigInt(x.ideal.den),den=d*U;
    const base=(2*x.r+1)*x.N,other=x.r*x.N,fixPeak=Math.max(old.prep.peak,(x.r+2)*x.N+p.capacity,...old.live.stages.slice(0,2).map(a=>a.width+p.capacity));
    ck(Math.max(fixPeak,stage.width+p.capacity)===prior.peak,"baseline peak");
    for(let wait=0;wait<p.period;wait++)for(const pol of ["fifo","critical"])for(const method of ["fixed","adaptive"]){
      const start=cut+wait,b=bankBefore(p,prefix,start);
      const S=method==="fixed"?fixed(G,b,p,start,orders[pol]):H.schedule(G,b,p,start,pol),L=H.lifetimes(G,S),q=H.bankStats(p,b,true);
      const inj=injections(G,S),issues=[...prefix,...inj];
      ck(eq(q.issues,issues)&&q.used===sum(ts.B.issues.map(a=>a[1])),"new trace audit");
      const R=reserve(p,{end:S.end,issues});ck(R.early===0&&R.peak<=p.capacity,"reserve feasible");
      if(method==="fixed"&&pol===x.policy){
        ck(S.end<=baseEnd+(wait? p.period:0),"period translation bound");
        if(!wait)ck(S.end===baseEnd&&eq(inj,baseline),"fixed baseline");
      }
      const extraArea=wait*(base+2*p.capacity)+(L.width+other+2*p.capacity)*S.span-(stage.width+other+2*p.capacity)*stage.depth;
      const peak=Math.max(fixPeak,L.width+p.capacity),error=BigInt(prior.errorUnits)+BigInt(extraArea),num=n*U-d*error;
      const schedule={id:schedules.length,wait,policy:pol,method,start,end:S.end,depth:S.span,stageWidth:L.width,peak,extraArea,errorUnits:String(error),floor:Number(num<0n?0n:num)/Number(den),targetPassed:100n*num>=99n*den,T:G.T,requiredPeak:R.peak,stageSlotArea:L.slotArea,stageReservedArea:L.reservedArea,critical:G.critical,issueCycles:inj.length,stageIssues:inj};
      schedules.push(schedule);
      const key=JSON.stringify([S.end,inj]);if(!traceMap.has(key))traceMap.set(key,{schedule,ids:[],trace:{end:S.end,issues}});traceMap.get(key).ids.push(schedule.id);
    }
    // Only unique demand traces need the exact activation/disposal DP.
    // Width and error remain schedule-specific even for equal demand.
    let solves=0;
    for(const discard of prices){
      const c={...c0,discard},prep=I.solve(p,ts.prep,c),cacheA=new Map();solves++;ck(prep,"prep");
      for(const v of traceMap.values()){
        const end=v.trace.end;
        if(!cacheA.has(end)){cacheA.set(end,I.solve(p,{end,issues:ts.A.issues},c));solves++}
        const A=cacheA.get(end),B=I.solve(p,v.trace,c);solves++;
        ck(A&&B,"warm trace feasibility after retiming");
        ck(prep.used===prior.prep.used&&A.used===prior.A.used&&B.used===prior.B.used,"T totals");
        plans.push({discard,ids:v.ids,cost:prep.cost+A.cost+B.cost,prep,A,B});
      }
    }
    const expanded=plans.flatMap(v=>v.ids.map(i=>({id:i,discard:v.discard,cost:v.cost,cycles:schedules[i].end,peak:schedules[i].peak,floor:schedules[i].floor,qualified:schedules[i].targetPassed,area:v.prep.area+v.A.area+v.B.area,discarded:v.prep.discarded+v.A.discarded+v.B.discarded})));
    const selections=[];
    for(const discard of prices)for(const maxWait of [0,p.period-1])for(const deadline of [baseEnd,baseEnd+p.period,baseEnd+32]){
      const a=expanded.filter(z=>z.discard===discard&&schedules[z.id].wait<=maxWait&&z.cycles<=deadline&&z.peak<=prior.peak&&z.qualified).sort((a,b)=>a.cost-b.cost||a.cycles-b.cycles||a.peak-b.peak||a.id-b.id);
      selections.push({discard,maxWait,deadline,widthCap:prior.peak,best:a[0]??null,pool:a.length});
    }
    return{status:"CCG17_CORRECTION_RETIME_PASS",r:x.r,N:x.N,w:x.w,label:x.label,policy:x.policy,profile:p,weights:c0,cut,baseline:{end:baseEnd,depth:stage.depth,stageWidth:stage.width,peak:prior.peak,cost:prior.cost,floor:prior.floor},counts:{schedules:schedules.length,uniqueTraces:traceMap.size,solves,planRows:plans.length,selections:selections.length},schedules,plans,expanded,selections};
  }
  return{fixed,tests,evaluate,ordered,injections,reserve};
}
function load17(){
 const B=require("./compiler08.js")(),C=require("./compiler09.js")(B),D=require("./compiler10.js")(B,C),E=require("./compiler11.js")(B,D),J=require("./compiler12.js")(B,D,E),K=require("./compiler13.js")(B,D,E,J),P=require("./compiler14.js")(B,D,E,J,K),I=require("./disposal16.js")();return Retiming17(P,I);
}
if(require.main===module){
 const a=process.argv.slice(2),R=load17();let z;
 if(a[0]==="--trace"){const x=require("./"+a[1]),old=require("./ccg14_r8_n"+x.N+".json").rows.find(r=>r.label===x.label&&r.policy===x.policy&&r.profile===x.profile.name);z=R.evaluate(x,old,a.length>2?a.slice(2).map(Number):[16]);}
 else z=R.tests();
 console.log(JSON.stringify(z,null,2));
}
module.exports=Retiming17;
