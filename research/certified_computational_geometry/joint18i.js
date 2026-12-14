"use strict";
// CCG-18I: generic production-opportunity block compression.
function edfBank(m,t,windows,x,a,memo,met){
  // Deadline buckets, before current cycle arrivals. Identical-deadline
  // released jobs are interchangeable under this window-only contract.
  const T=m.T,deadlines=[...new Set(windows.map(w=>w[1]))].sort((a,b)=>a-b);
  const idx=new Map(deadlines.map((d,i)=>[d,i])),arr=Array.from({length:T-t},()=>Array(deadlines.length).fill(0));
  for(const [e,l] of windows){if(!(t<=e&&e<=l&&l<T))throw Error("invalid window");arr[e-t][idx.get(l)]++;}
  function dp(u,p,x,a){
    if(u===T)return p.every(q=>q===0)?0:Infinity;
    const key=[u,p.join(","),x,a].join("|");
    if(memo.has(key))return memo.get(key);
    met.relaxStates++;
    const ready=p.map((q,i)=>q+arr[u-t][i]);
    if(ready.some((q,i)=>q&&deadlines[i]<u))throw Error("expired queue");
    const total=ready.reduce((a,b)=>a+b,0),urgent=idx.has(u)?ready[idx.get(u)]:0;
    const successors=[];
    for(let d=urgent;d<=Math.min(m.J,total);d++){
      const next=ready.slice();let rem=d;
      for(let j=0;j<next.length&&rem;j++){const take=Math.min(next[j],rem);next[j]-=take;rem-=take;}
      successors.push([d,next]);
      if("queueTransitions" in met)met.queueTransitions++;
    }
    let best=Infinity;
    function take(stock,age,c){
      for(const [d,next] of successors)if(d<=stock){
        met.relaxTransitions++;
        best=Math.min(best,c+m.M*(stock-d)+dp(u+1,next,stock-d,age));
      }
    }
    if(!(u>0&&u%m.P===0))take(x,a,0);
    else for(const on of [0,1]){
      const age=on?Math.min(m.W,a+1):0,raw=x+(on&&age===m.W?m.B:0),y=Math.min(m.H,raw);
      const c=m.O*on+(on&&a===0?m.S:0)+m.V*(raw-y);
      for(let kept=0;kept<=y;kept++)take(kept,age,c+m.D*(y-kept));
    }
    memo.set(key,best);return best;
  }
  return dp(t,Array(deadlines.length).fill(0),x,a);
}
function classifyWindows(t,T,w,J,met){
  // Boundary index i means cumulative service through cycle t+i-1.
  const K=T-t,N=w.length,lo=Array(K+1).fill(0),hi=Array(K+1).fill(0);
  if(!Number.isInteger(J)||J<0||K<0)throw Error("invalid capacity/horizon");
  for(const [e,l] of w){
    if(!(Number.isInteger(e)&&Number.isInteger(l)&&t<=e&&e<=l&&l<T))throw Error("invalid window");
    lo[l-t+1]++;hi[e-t+1]++;
  }
  for(let i=1;i<=K;i++){lo[i]+=lo[i-1];hi[i]+=hi[i-1];}
  for(let i=K-1;i>=0;i--)lo[i]=Math.max(lo[i],lo[i+1]-J);
  for(let i=1;i<=K;i++)hi[i]=Math.min(hi[i],hi[i-1]+J);
  met.classifications++;
  if(lo.some((v,i)=>v>hi[i])){met.empty++;return {kind:"empty",lo,hi};}
  const sorted=w.slice().sort((a,b)=>b[0]-a[0]||a[1]-b[1]);
  let nested=false,minLater=Infinity;
  for(let i=0;i<sorted.length;){
    let j=i,minGroup=Infinity;
    while(j<sorted.length&&sorted[j][0]===sorted[i][0]){
      met.nestingChecks++;
      if(sorted[j][1]>minLater)nested=true;
      minGroup=Math.min(minGroup,sorted[j][1]);j++;
    }
    minLater=Math.min(minLater,minGroup);i=j;
  }
  if(!nested){met.fastRedundant++;return {kind:"redundant",reason:"no_strict_nesting",lo,hi};}
  const deadlines=[...new Set(w.map(z=>z[1]))].sort((a,b)=>a-b),idx=new Map(deadlines.map((d,i)=>[d,i]));
  const hist=Array(deadlines.length).fill(0);
  for(let i=0;i<sorted.length;){
    const a=sorted[i][0];let j=i;
    while(j<sorted.length&&sorted[j][0]===a){hist[idx.get(sorted[j][1])]++;j++;}
    let contained=0;
    for(let d=0;d<deadlines.length;d++){
      contained+=hist[d];const b=deadlines[d];
      if(!contained||b<a)continue;
      met.endpointChecks++;
      const minimum=Math.max(0,lo[b-t+1]-hi[a-t]);
      if(minimum<contained){
        met.gap++;
        return {kind:"gap",lo,hi,interval:[a,b],minimum,contained};
      }
    }i=j;
  }
  met.portRedundant++;return {kind:"redundant",reason:"port_envelope",lo,hi};
}
function prefixBank18e(m,t,lower,upper,x,a,memo,met,wantTrace){
  const N=lower.length?lower[lower.length-1]:0;
  const key=(u,q,x,a)=>[u,q,x,a].join(",");
  function dp(u,q,x,a){
    if(u===m.T)return {cost:q===N?0:Infinity,choice:null};
    const id=key(u,q,x,a);if(memo.has(id))return memo.get(id);
    met.relaxStates++;
    const i=u-t,lo=Math.max(0,lower[i]-q),hi=Math.min(m.J,upper[i]-q,N-q);
    let best={cost:Infinity,choice:null};
    function take(stock,age,c){
      for(let d=lo;d<=Math.min(hi,stock);d++){
        met.relaxTransitions++;
        const next=[u+1,q+d,stock-d,age],cost=c+m.M*(stock-d)+dp(...next).cost;
        if(cost<best.cost)best={cost,choice:[d,next]};
      }
    }
    if(!(u>0&&u%m.P===0))take(x,a,0);
    else for(const on of [0,1]){
      const age=on?Math.min(m.W,a+1):0,raw=x+(on&&age===m.W?m.B:0),y=Math.min(m.H,raw);
      const c=m.O*on+(on&&a===0?m.S:0)+m.V*(raw-y);
      for(let kept=0;kept<=y;kept++)take(kept,age,c+m.D*(y-kept));
    }
    memo.set(id,best);return best;
  }
  let state=[t,0,x,a],cost=dp(...state).cost,trace=null;
  if(wantTrace&&cost<Infinity){
    trace=[];
    while(state[0]<m.T){const entry=memo.get(key(...state));if(!entry||!entry.choice)throw Error("missing prefix witness");
      trace.push(entry.choice[0]);state=entry.choice[1];met.traceSteps++;}
  }
  return {cost,trace};
}
function traceAssignable18e(t,w,q,met){
  // Deterministic EDF validation, independent of the cost DP.
  const left=w.map(([e,l],i)=>({e,l,i}));
  for(let k=0;k<q.length;k++){
    const u=t+k;
    met.assignmentCycles++;
    if(left.some(j=>j.l<u))return false;
    const ready=left.filter(j=>j.e<=u).sort((a,b)=>a.l-b.l||a.i-b.i);
    if(ready.length<q[k])return false;
    for(let j=0;j<q[k];j++){left.splice(left.indexOf(ready[j]),1);met.assignmentServices++;}
    if(left.some(j=>j.l<=u))return false;
  }
  return left.length===0;
}
function newWork18e(){
  return {relaxStates:0,relaxTransitions:0,queueTransitions:0,classifications:0,empty:0,fastRedundant:0,portRedundant:0,gap:0,nestingChecks:0,endpointChecks:0,prefixCalls:0,edfCalls:0,skipEmpty:0,skipRedundant:0,skipPrefixInfeasible:0,skipWitness:0,fallback:0,traceSteps:0,assignmentCycles:0,assignmentServices:0};
}
function selective18e(m,t,w,lower,upper,x,a,mode,cache,met){
  // Cache signatures must retain paired windows for EDF and classification;
  // marginal arrays suffice only for the prefix DP.
  const sorted=w.slice().sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
  const pairKey=t+"|"+JSON.stringify(sorted),margKey=t+"|"+lower.join(",")+"|"+upper.join(",");
  function memo(store,id){if(!store.has(id))store.set(id,new Map());return store.get(id);}
  function prefix(wantTrace=false){
    met.prefixCalls++;return prefixBank18e(m,t,lower,upper,x,a,memo(cache.prefix,margKey),met,wantTrace);
  }
  function edf(){
    met.edfCalls++;return edfBank(m,t,sorted,x,a,memo(cache.edf,pairKey),met);
  }
  if(mode==="envelope")return prefix().cost;
  if(mode==="edf")return edf();
  if(!cache.classes.has(pairKey))cache.classes.set(pairKey,classifyWindows(t,m.T,sorted,m.J,met));
  const cl=cache.classes.get(pairKey);
  if(cl.kind==="empty"){met.skipEmpty++;return Infinity;}
  if(cl.kind==="redundant"){met.skipRedundant++;return prefix().cost;}
  if(mode==="selective_witness"){
    const p=prefix(true);
    if(p.cost===Infinity){met.skipPrefixInfeasible++;return Infinity;}
    if(traceAssignable18e(t,sorted,p.trace,met)){met.skipWitness++;return p.cost;}
  }
  met.fallback++;return edf();
}


function resourceBank18g(m,t,lower,upper,x,a,met){
  const K=m.T-t,N=K?lower[K-1]:0,INF=Infinity;
  if(!K)return {cost:0,feasible:true,holding:0,excess:0,greedy:[],reserve:[]};
  met.resourceCalls++;
  const bmin=Math.ceil(Math.max(0,N-x)/m.B);
  const active=bmin?bmin+Math.max(0,m.W-1-a):0;
  const base=m.O*active+(active&&a===0?m.S:0);
  const batch=Array(K).fill(0),greedy=Array(K).fill(0),tight=lower.slice(),reserve=Array(K).fill(0);
  let q=0,r=x,age=a,firstOpportunity=K,fail=-1;
  for(let i=0;i<K;i++){
    met.resourceForward++;
    const u=t+i;
    if(u>0&&u%m.P===0){
      firstOpportunity=Math.min(firstOpportunity,i);
      age=Math.min(m.W,age+1);
      if(age===m.W)batch[i]=m.B;
      r=Math.min(m.H,r+batch[i]);
    }
    const d=Math.min(m.J,upper[i]-q,r);
    if(d<0)throw Error("nonmonotone upper envelope");
    r-=d;q+=d;greedy[i]=q;
    if(q<lower[i]&&fail<0)fail=i;
  }
  if(fail>=0||q!==N){
    met.resourceInfeasible++;
    return {cost:INF,feasible:false,greedy,fail:fail>=0?fail:K-1};
  }
  // Every prefix path must also meet future cumulative demand at the port cap.
  for(let i=K-2;i>=0;i--)tight[i]=Math.max(tight[i],tight[i+1]-m.J);
  reserve[K-1]=tight[K-1];
  for(let i=K-2;i>=0;i--)reserve[i]=Math.max(tight[i],reserve[i+1]-batch[i+1]);
  let area=0;
  for(let i=0;i<K;i++){
    met.resourceBackward++;
    // Future gross production is bounded by the always-on word.
    // Before the first disposal opportunity the initial stock is conserved.
    const need=Math.max(0,reserve[i]-greedy[i],i<firstOpportunity?x-greedy[i]:0);
    // Charge only nonterminal stock here, to avoid counting terminal holding twice.
    if(i<K-1)area+=need;
  }
  const excess=x+bmin*m.B-N;
  const holding=m.M*area,conservation=Math.min(m.M,m.V,m.D)*excess;
  const cost=base+holding+conservation;
  if(holding>0)met.resourcePositiveHolding++;
  if(conservation>0)met.resourcePositiveExcess++;
  if(cost>base)met.resourcePriceStronger++;
  return {cost,feasible:true,base,holding,excess:conservation,greedy,reserve};
}

function production18h(m,t,L,U,x,a,prices,pareto,met,witness=false){
  const [O,S,C]=prices,N=L.at(-1)??0,I=Infinity;
  met.calls++;
  let layer=[{q:0,s:x,a,c:0,p:null,step:null}];
  function filter(rows){
    if(!pareto)return rows;
    const groups=new Map(),keep=[];
    for(const v of rows){if(!groups.has(v.a))groups.set(v.a,[]);groups.get(v.a).push(v);}
    for(const g of groups.values()){
      g.sort((a,b)=>b.q-a.q||b.s-a.s||a.c-b.c);
      const coords=[...new Set(g.map(v=>v.s))].sort((a,b)=>b-a);
      const idx=new Map(coords.map((x,i)=>[x,i+1])),tree=Array(coords.length+1).fill(I);
      for(const v of g){
        const j=idx.get(v.s);let min=I;
        met.queries++;
        for(let i=j;i>0;i-=i&-i){min=Math.min(min,tree[i]);met.fenwick++;}
        if(min<=v.c){met.pruned++;continue;}
        keep.push(v);
        for(let i=j;i<tree.length;i+=i&-i){tree[i]=Math.min(tree[i],v.c);met.fenwick++;}
      }
    }return keep;
  }
  for(let u=t;u<m.T;u++){
    const i=u-t,next=new Map(),opp=u>0&&u%m.P===0;
    met.states+=layer.length;met.peak=Math.max(met.peak,layer.length);
    for(const v of layer)for(const on of opp?[0,1]:[null]){
      met.transitions++;
      const a=on===null?v.a:on?Math.min(m.W,v.a+1):0;
      const b=on&&a===m.W?m.B:0,s=Math.min(v.s+b,v.q+m.H),q=Math.min(U[i],v.q+m.J,s);
      if(q<L[i])continue;
      const c=v.c+(on?O+(v.a===0?S:0):0)+(b?C:0);
      const key=[q,s,a].join(","),old=next.get(key);
      if(!old||c<old.c)next.set(key,{q,s,a,c,p:witness?v:null,step:witness?[on,q-v.q,b]:null});
    }
    met.rawPeak=Math.max(met.rawPeak,next.size);layer=filter([...next.values()]);
    met.peak=Math.max(met.peak,layer.length);
    if(!layer.length)break;
  }
  let best=null;
  for(const v of layer)if(v.q===N&&(!best||v.c<best.c))best=v;
  if(!best)return {cost:I,witness:null};
  const steps=[];
  if(witness){for(let v=best;v.p;v=v.p)steps.push(v.step);steps.reverse();}
  return {cost:best.c,witness:witness?steps:null};
}
function productionWork18h(){return {calls:0,states:0,transitions:0,peak:0,rawPeak:0,pruned:0,queries:0,fenwick:0,compileCycles:0,blocks:0};}
function budgetWork18h(){return {resourceCalls:0,resourceForward:0,resourceBackward:0,resourceInfeasible:0,resourcePositiveHolding:0,resourcePositiveExcess:0,resourcePriceStronger:0,production:productionWork18h()};}
function budgetBound18h(m,t,L,U,x,a,met,solver=production18h,prune=true){
  const r=resourceBank18g(m,t,L,U,x,a,met);
  if(!r.feasible)return {cost:Infinity,resource:r.cost};
  const beta=Math.min(m.M,m.V,m.D),N=L.at(-1)??0;
  if(m.O===0&&m.S===0&&beta===0)return {cost:r.cost,resource:r.cost};
  const p=solver(m,t,L,U,x,a,[m.O,m.S,beta*m.B],prune,met.production);
  const cost=r.holding+p.cost+beta*(x-N);
  if(!Number.isFinite(cost)||cost<r.cost)throw Error("production bound invariant");
  return {cost,resource:r.cost};
}

function compileBlocks18i(m,t,L,U,met){
  const blocks=[];
  for(let u=t;u<m.T;){
    const op=u>0&&u%m.P===0;
    let v=u+1;
    while(v<m.T&&!(v>0&&v%m.P===0))v++;
    let cap=Infinity,qMin=-Infinity,sMin=0,possible=true;
    for(let j=u;j<v;j++){
      const i=j-t,k=j-u+1;
      cap=Math.min(U[i],cap+m.J);
      qMin=Math.max(qMin,L[i]-m.J*k);
      sMin=Math.max(sMin,L[i]);
      if(cap<L[i])possible=false;
      met.compileCycles++;
    }
    blocks.push({u,v,op,cap,qMin,sMin,possible,advance:m.J*(v-u)});
    met.blocks++;
    u=v;
  }
  return blocks;
}
function applyBlock18i(m,block,q,s,b){
  const available=Math.min(s+b,q+m.H);
  if(!block.possible||q<block.qMin||available<block.sMin)return null;
  return {q:Math.min(available,q+block.advance,block.cap),s:available};
}
function production18i(m,t,L,U,x,a,prices,pareto,met,witness=false){
  const [O,S,C]=prices,N=L.at(-1)??0,I=Infinity;
  met.calls++;
  let layer=[{q:0,s:x,a,c:0,p:null,step:null}];
  function filter(rows){
    if(!pareto)return rows;
    const groups=new Map(),keep=[];
    for(const v of rows){if(!groups.has(v.a))groups.set(v.a,[]);groups.get(v.a).push(v);}
    for(const g of groups.values()){
      g.sort((a,b)=>b.q-a.q||b.s-a.s||a.c-b.c);
      const coords=[...new Set(g.map(v=>v.s))].sort((a,b)=>b-a);
      const idx=new Map(coords.map((x,i)=>[x,i+1])),tree=Array(coords.length+1).fill(I);
      for(const v of g){
        const j=idx.get(v.s);let min=I;
        met.queries++;
        for(let i=j;i>0;i-=i&-i){min=Math.min(min,tree[i]);met.fenwick++;}
        if(min<=v.c){met.pruned++;continue;}
        keep.push(v);
        for(let i=j;i<tree.length;i+=i&-i){tree[i]=Math.min(tree[i],v.c);met.fenwick++;}
      }
    }return keep;
  }
  for(const block of compileBlocks18i(m,t,L,U,met)){
    const next=new Map(),opp=block.op;
    met.states+=layer.length;met.peak=Math.max(met.peak,layer.length);
    for(const v of layer)for(const on of opp?[0,1]:[null]){
      met.transitions++;
      const a=on===null?v.a:on?Math.min(m.W,v.a+1):0;
      const b=on&&a===m.W?m.B:0,step=applyBlock18i(m,block,v.q,v.s,b);
      if(!step)continue;
      const {q,s}=step;
      const c=v.c+(on?O+(v.a===0?S:0):0)+(b?C:0);
      const key=[q,s,a].join(","),old=next.get(key);
      if(!old||c<old.c)next.set(key,{q,s,a,c,p:witness?v:null,step:witness?{block,on,b}:null});
    }
    met.rawPeak=Math.max(met.rawPeak,next.size);layer=filter([...next.values()]);
    met.peak=Math.max(met.peak,layer.length);
    if(!layer.length)break;
  }
  let best=null;
  for(const v of layer)if(v.q===N&&(!best||v.c<best.c))best=v;
  if(!best)return {cost:I,witness:null};
  const steps=[];
  if(witness){
    const chain=[];for(let v=best;v.p;v=v.p)chain.push(v.step);chain.reverse();
    let q=0,s=x;
    for(const {block,on,b} of chain){
      s=Math.min(s+b,q+m.H);
      for(let u=block.u;u<block.v;u++){
        const next=Math.min(U[u-t],q+m.J,s);
        steps.push([u===block.u?on:null,next-q,u===block.u?b:0]);q=next;
      }
    }
    if(steps.length!==m.T-t||q!==best.q||s!==best.s)throw Error("block witness mismatch");
  }
  return {cost:best.c,witness:witness?steps:null};
}

function suite18i(){
  const I=Infinity,assert=(v,s)=>{if(!v)throw Error(s);};
  const count={families:0,comparisons:0,feasible:0,infeasible:0,budgetDecisions:0,histories:0,oracleNodes:0,
    activeStrict:0,weightedStrict:0,resourceStrict:0,tightFinite:0,dominanceComparisons:0,witnessReplays:0,blockComparisons:0};
  const work={activeFull:productionWork18h(),activePareto:productionWork18h(),weightedFull:productionWork18h(),weightedPareto:productionWork18h(),activeBlock:productionWork18h(),activeBlockPareto:productionWork18h(),weightedBlock:productionWork18h(),weightedBlockPareto:productionWork18h(),bound:budgetWork18h(),blockBound:budgetWork18h()};
  const profiles=[
    {P:2,B:1,H:2,J:2,W:1,O:2,S:3,M:1,V:2,D:1},
    {P:1,B:2,H:2,J:2,W:2,O:1,S:4,M:2,V:1,D:3},
    {P:3,B:1,H:1,J:1,W:1,O:1,S:0,M:1,V:0,D:0},
    {P:2,B:3,H:2,J:2,W:2,O:0,S:0,M:3,V:4,D:5},
    {P:1,B:2,H:3,J:1,W:3,O:5,S:7,M:0,V:4,D:2}
  ],types=[],traces=Array.from({length:5},()=>[]);
  for(let e=0;e<4;e++)for(let l=e;l<4;l++)types.push([e,l]);
  function gen(q,rem){if(q.length===4){traces[q.reduce((a,b)=>a+b,0)].push(q);return;}for(let d=0;d<=rem;d++)gen(q.concat(d),rem-d);}gen([],4);
  const configs=[];
  for(const p of profiles)for(const t of [0,1,3])for(const i of [0,1,2])configs.push({m:{...p,T:t+4},t,x:i===0?0:i===1?p.H:Math.min(1,p.H),a:i===0?0:i===1?p.W:Math.max(0,p.W-1),cache:new Map()});
  // Exhaustive independent fixed-trace history oracle, including disposal.
  function fixed(config,q){
    const {m,t,x,a,cache}=config,key=q.join(",");if(cache.has(key))return cache.get(key);
    const beta=Math.min(m.M,m.V,m.D);
    let active=I,weighted=I,full=I,bits=0;
    function rec(i,x,a,c,k,s,b){
      count.oracleNodes++;
      if(i===q.length){count.histories++;active=Math.min(active,k);weighted=Math.min(weighted,m.O*k+m.S*s+beta*m.B*b);full=Math.min(full,c);bits|=1<<k;return;}
      const u=t+i,d=q[i];if(d>m.J)return;
      if(!(u>0&&u%m.P===0)){if(x>=d)rec(i+1,x-d,a,c+m.M*(x-d),k,s,b);return;}
      for(const on of [0,1]){
        const age=on?Math.min(m.W,a+1):0,batch=on&&age===m.W?m.B:0,raw=x+batch,y=Math.min(m.H,raw);
        for(let disc=0;disc<=y-d;disc++){
          const r=y-disc-d,st=on&&a===0?1:0;
          rec(i+1,r,age,c+m.O*on+m.S*st+m.V*(raw-y)+m.D*disc+m.M*r,k+on,s+st,b+(batch?1:0));
        }
      }
    }rec(0,x,a,0,0,0,0);
    const v={active,weighted,full,bits};cache.set(key,v);return v;
  }
  function replay(m,t,L,U,x,a,p,r){
    let q=0,c=0,k=0,s=0,b=0;
    assert(r.witness&&r.witness.length===L.length,"missing witness");
    for(let i=0;i<L.length;i++){
      const u=t+i,[on,d,batch]=r.witness[i];
      if(u>0&&u%m.P===0){
        assert(on===0||on===1,"bad activation");const st=on&&a===0?1:0;a=on?Math.min(m.W,a+1):0;
        const offered=on&&a===m.W?m.B:0;assert(batch===offered,"bad batch");
        x=Math.min(m.H,x+offered);c+=p[0]*on+p[1]*st+p[2]*(offered?1:0);k+=on;s+=st;b+=offered?1:0;
      }else assert(on===null&&batch===0,"bad phase");
      assert(Number.isInteger(d)&&d>=0&&d<=m.J&&d<=x,"bad service");q+=d;x-=d;
      assert(q>=L[i]&&q<=U[i],"bad envelope");
    }
    assert(c===r.cost&&q===L.at(-1),"bad witness cost");count.witnessReplays++;
    return {active:k,startups:s,batches:b,cost:c,steps:r.witness};
  }
  let activeWitness=null,weightedWitness=null,resourceWitness=null;
  function evalCase(w,config,words,save=false){
    const {m,t,x,a}=config,N=w.length,L=Array.from({length:m.T-t},(_,i)=>w.filter(j=>j[1]<=t+i).length),U=Array.from({length:m.T-t},(_,i)=>w.filter(j=>j[0]<=t+i).length);
    let A=I,W=I,F=I,bits=0;
    for(const q of words){
      let c=0;if(q.some((d,i)=>{c+=d;return c<L[i]||c>U[i];}))continue;
      const v=fixed(config,q);A=Math.min(A,v.active);W=Math.min(W,v.weighted);F=Math.min(F,v.full);bits|=v.bits;
    }
    const p=[m.O,m.S,Math.min(m.M,m.V,m.D)*m.B],unit=[1,0,0];
    const results={
      activeFull:production18h(m,t,L,U,x,a,unit,false,work.activeFull,true),
      activePareto:production18h(m,t,L,U,x,a,unit,true,work.activePareto,true),
      weightedFull:production18h(m,t,L,U,x,a,p,false,work.weightedFull,true),
      weightedPareto:production18h(m,t,L,U,x,a,p,true,work.weightedPareto,true),
      activeBlock:production18i(m,t,L,U,x,a,unit,false,work.activeBlock,true),
      activeBlockPareto:production18i(m,t,L,U,x,a,unit,true,work.activeBlockPareto,true),
      weightedBlock:production18i(m,t,L,U,x,a,p,false,work.weightedBlock,true),
      weightedBlockPareto:production18i(m,t,L,U,x,a,p,true,work.weightedBlockPareto,true)
    };
    for(const [name,r] of Object.entries(results))assert(r.cost===(name.startsWith("active")?A:W),"oracle mismatch "+JSON.stringify({m,t,w,x,a,name,A,W,r}));
    count.comparisons++;count.dominanceComparisons+=2;count.blockComparisons+=4;
    const opp=Array.from({length:L.length},(_,i)=>t+i).filter(u=>u>0&&u%m.P===0).length;
    for(let k=0;k<=opp;k++){assert((A<=k)===((bits&((1<<(k+1))-1))!==0),"budget threshold");count.budgetDecisions++;}
    const bound=budgetBound18h(m,t,L,U,x,a,work.bound);
    const blockBound=budgetBound18h(m,t,L,U,x,a,work.blockBound,production18i);
    assert(blockBound.cost===bound.cost&&blockBound.resource===bound.resource,"block bound differs");
    assert(bound.resource<=bound.cost&&bound.cost<=F&&(bound.cost===I)===(F===I),"bound admissibility");
    if(A===I){count.infeasible++;return null;}
    count.feasible++;
    const n=Math.ceil(Math.max(0,N-x)/m.B),base=n?n+Math.max(0,m.W-1-a):0,weighted=m.O*base+(base&&a===0?m.S:0)+p[2]*n;
    assert(A>=base&&W>=weighted,"aggregate lower bound");
    const witnesses=Object.fromEntries(Object.entries(results).map(([name,r])=>[name,replay(m,t,L,U,x,a,name.startsWith("active")?unit:p,r)]));
    const record=()=>({w,m,t,x,a,countActive:base,minimumActive:A,countWeighted:weighted,minimumWeighted:W,resource:bound.resource,budgetBound:bound.cost,prefixOptimum:F,witnesses});
    if(A>base){count.activeStrict++;if(!activeWitness)activeWitness=record();}
    if(W>weighted){count.weightedStrict++;if(!weightedWitness)weightedWitness=record();}
    if(bound.cost>bound.resource){count.resourceStrict++;if(!resourceWitness)resourceWitness=record();}
    if(bound.cost===F)count.tightFinite++;
    return save?record():null;
  }
  function multisets(w,lo){count.families++;for(const c of configs)evalCase(w.map(([e,l])=>[e+c.t,l+c.t]),c,traces[w.length]);if(w.length===4)return;for(let i=lo;i<types.length;i++)multisets(w.concat([types[i]]),i);}
  multisets([],0);
  // Demand at 1,3,4. One extra activation bridges the idle cycle.
  const tradeoff=evalCase([[1,1],[3,3],[4,4]],{m:{T:5,P:1,B:1,H:1,J:1,W:1,O:1,S:10,M:0,V:0,D:0},t:1,x:0,a:0,cache:new Map()},[[1,0,1,1]],true);
  assert(tradeoff.minimumActive===3&&tradeoff.minimumWeighted===14&&tradeoff.witnesses.weightedPareto.active===4,"fragmentation tradeoff "+JSON.stringify(tradeoff));
  return {count,work,configs:configs.length,activeWitness,weightedWitness,resourceWitness,tradeoff};
}

function blockSuite18i(){
  const assert=(p,s)=>{if(!p)throw Error(s);};
  let comparisons=0,feasible=0,infeasible=0,interiorFailures=0,terminalOnlyFalsePositives=0;
  // Independent enumerator: all length <= 5 nondecreasing L,U
  // with 0<=L<=U<=4, multiple starting service/stock and deposit values.
  const work=productionWork18h();
  let interiorWitness=null;
  for(let length=1;length<=5;length++){
    function gen(L,U){
      if(L.length===length){
        for(const J of [0,1,2,4]){
          const m={T:length,P:length+1,H:3,J};
          const block=compileBlocks18i(m,0,L,U,work)[0];
          for(let q=0;q<=U[0];q++)for(let stock=0;stock<=3;stock++)for(const batch of [0,1,4]){
            const s=q+stock,avail=Math.min(s+batch,q+m.H);
            let g=q,ok=true,failedAt=-1;
            for(let i=0;i<length;i++){
              g=Math.min(U[i],g+J,avail);
              if(g<L[i]){ok=false;if(failedAt<0)failedAt=i;}
            }
            const r=applyBlock18i(m,block,q,s,batch);
            assert((r!==null)===ok&&(!r||(r.q===g&&r.s===avail)),"block mismatch "+JSON.stringify({m,L,U,q,s,batch,block,r,g,ok}));
            comparisons++;
            if(ok)feasible++;else{
              infeasible++;
              if(failedAt<length-1)interiorFailures++;
              if(g>=L.at(-1)){
                terminalOnlyFalsePositives++;
                if(!interiorWitness)interiorWitness={L:L.slice(),U:U.slice(),J,q,stock,batch,failedAt,end:g};
              }
            }
          }
        }
        return;
      }
      for(let l=L.at(-1)??0;l<=4;l++)for(let u=Math.max(l,U.at(-1)??0);u<=4;u++)gen(L.concat(l),U.concat(u));
    }
    gen([],[]);
  }
  return {comparisons,feasible,infeasible,interiorFailures,terminalOnlyFalsePositives,interiorWitness,compile:work};
}
function scalingFixtures18i(){
  const cases=[];
  let seed=781931;
  function draw(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
  for(const P of [1,4,16,64])for(let kind=0;kind<8;kind++){
    const t=kind%3,T=t+14*P+1,H=kind%2?8:4,B=kind%3===0?5:3,J=kind%2?2:1,W=1+kind%3;
    const m={T,P,H,B,J,W,O:3,S:7,M:1,V:2,D:3},x=kind%2?H:0,a=kind%2?W:0;
    let stock=x,age=a;const windows=[];
    // Construct a feasible count trace, then broaden each assigned unit's window.
    for(let u=t;u<T;u++){
      if(u>0&&u%P===0){age=Math.min(W,age+1);if(age===W)stock=Math.min(H,stock+B);}
      let demand=Math.min(stock,J,draw(3));
      if(P>1&&u%P>Math.min(4,P-1))demand=0;
      stock-=demand;
      for(let j=0;j<demand;j++){
        const spread=kind%4===0?0:kind%4===1?P:kind%4===2?2*P:3*P;
        const e=Math.max(t,u-draw(spread+1)),l=Math.min(T-1,u+draw(spread+1));
        windows.push([e,l]);
      }
    }
    const L=Array.from({length:T-t},(_,i)=>windows.filter(w=>w[1]<=t+i).length);
    const U=Array.from({length:T-t},(_,i)=>windows.filter(w=>w[0]<=t+i).length);
    cases.push({P,kind,m,t,x,a,N:windows.length,L,U,prices:[m.O,m.S,Math.min(m.M,m.V,m.D)*B]});
  }
  return cases;
}
function scaling18i(){
  const rows=[],cases=scalingFixtures18i();
  for(const P of [1,4,16,64]){
    const modes={cycle:productionWork18h(),cyclePareto:productionWork18h(),block:productionWork18h(),blockPareto:productionWork18h()};
    let demand=0,totalCycles=0;
    for(const z of cases.filter(c=>c.P===P)){
      const {m,t,L,U,x,a,prices}=z;
      demand+=z.N;totalCycles+=m.T-t;
      const values=[production18h(m,t,L,U,x,a,prices,false,modes.cycle).cost,production18h(m,t,L,U,x,a,prices,true,modes.cyclePareto).cost,production18i(m,t,L,U,x,a,prices,false,modes.block).cost,production18i(m,t,L,U,x,a,prices,true,modes.blockPareto).cost];
      if(!Number.isFinite(values[0])||values.some(v=>v!==values[0]))throw Error("scaling mismatch "+JSON.stringify({z,values}));
    }
    rows.push({P,fixtures:8,demand,totalCycles,modes});
  }
  return {fixtures:cases.length,comparisons:cases.length*4,rows};
}
function benchmark18i(repetitions=7,batches=32){
  const cases=scalingFixtures18i(),rows=[];
  for(const P of [1,4,16,64]){
    const selected=cases.filter(c=>c.P===P);
    const defs=[["cycle",production18h,false],["cyclePareto",production18h,true],["block",production18i,false],["blockPareto",production18i,true]];
    function run(fn,pareto){let checksum=0;for(const {m,t,L,U,x,a,prices} of selected)checksum+=fn(m,t,L,U,x,a,prices,pareto,productionWork18h()).cost;return checksum;}
    const reference=run(production18h,false);
    for(const [,fn,p] of defs)if(run(fn,p)!==reference)throw Error("benchmark warmup");
    const samples=Object.fromEntries(defs.map(d=>[d[0],[]]));
    for(let i=0;i<repetitions;i++)for(const [name,fn,p] of (i%2===0?defs:defs.slice().reverse())){
      const start=Date.now();let value=0;
      for(let k=0;k<batches;k++)value+=run(fn,p);
      const elapsed=Date.now()-start;
      if(value!==reference*batches)throw Error("benchmark cost mismatch");
      samples[name].push(elapsed);
    }
    rows.push({P,fixtures:selected.length,checksum:reference,samples,median:Object.fromEntries(Object.entries(samples).map(([k,a])=>[k,a.slice().sort((a,b)=>a-b)[Math.floor(a.length/2)]]))});
  }
  return {timer:"Date.now milliseconds; exploratory host-dependent wall-clock, one warmup per mode, alternating fixed order; samples are total milliseconds per batch",repetitions,batches,rows};
}
function integrated18i(){
  "use strict";
  const INF=Infinity, assert=(v,s)=>{if(!v)throw Error(s);};
  const op=(m,t)=>t>0&&t%m.P===0,done=q=>q<=-2;
  const sum=a=>a.reduce((x,y)=>x+y,0);
  const encode=v=>Number.isFinite(v)?v:"infeasible";
  const checks={fixtures:0,feasible:0,infeasible:0,absoluteSchedules:0,legalSchedules:0,bankOracleNodes:0,oracleTraces:0,
    initialBoundChecks:0,initialEnvelopeTight:0,initialEnvelopeStrict:0,initialEnvelopeInfeasible:0,
    initialEnvelopeStronger:0,edfStronger:0,edfExtraInfeasible:0,edfFiniteStronger:0,edfTight:0,certificates:0,finiteIncumbents:0,witnessReplays:0,heuristicOrderChecks:0,strictFiniteGaps:0,stoppedChecks:0,resumePrefixChecks:0,resourceInitialStronger:0,resourceInitialExtraInfeasible:0,resourceInitialFiniteStronger:0,resourceInitialEqualsPrefix:0,budgetInitialStronger:0,budgetInitialEqualsPrefix:0};
  // Independent exact oracle, using absolute start vectors and exhaustive
  // factory histories. It does not use the relaxed windows or search states.
  function ledger(m,s){
    const n=m.d.length,finish=s.map((v,i)=>v+m.d[i]);
    if(s.length!==n||s.some((v,i)=>!Number.isInteger(v)||v<m.release[i]||finish[i]>m.T))return null;
    for(const [i,j,l] of m.edges)if(finish[i]+l>s[j])return null;
    const demand=Array(m.T).fill(0),width=Array(m.T).fill(0);
    for(let i=0;i<n;i++)if(m.magic[i])demand[s[i]]++;
    for(const [i,j,w] of m.intervals)for(let t=s[i];t<finish[j];t++)width[t]+=w;
    if(demand.some(v=>v>m.J)||width.some(v=>v>m.cap))return null;
    return {demand,area:sum(width)};
  }
  function bankOracle(m,d,t=0,x=0,a=0){
    checks.bankOracleNodes++;
    if(t===m.T)return 0;
    if(!op(m,t))return x<d[t]?INF:m.M*(x-d[t])+bankOracle(m,d,t+1,x-d[t],a);
    let best=INF;
    for(const on of [0,1]){
      const age=on?Math.min(m.W,a+1):0,raw=x+(on&&age===m.W?m.B:0),y=Math.min(m.H,raw);
      const c=m.O*on+(on&&a===0?m.S:0)+m.V*(raw-y);
      for(let discard=0;discard<=y-d[t];discard++){
        const r=y-discard-d[t];
        best=Math.min(best,c+m.D*discard+m.M*r+bankOracle(m,d,t+1,r,age));
      }
    }
    return best;
  }
  function oracle(m){
    const s=Array(m.d.length).fill(0),cache=new Map();let best=INF;
    function rec(i){
      if(i===s.length){
        checks.absoluteSchedules++;
        const l=ledger(m,s);if(!l)return;
        checks.legalSchedules++;
        const key=l.demand.join(",");
        if(!cache.has(key)){checks.oracleTraces++;cache.set(key,bankOracle(m,l.demand));}
        best=Math.min(best,cache.get(key)+m.lambda*l.area);return;
      }
      let lb=m.release[i];
      for(const [u,v,l] of m.edges)if(v===i)lb=Math.max(lb,s[u]+m.d[u]+l);
      for(let t=lb;t+m.d[i]<=m.T;t++){s[i]=t;rec(i+1);}
    }
    rec(0);return best;
  }
  function replay(m,v){
    const l=ledger(m,v.s);assert(l&&v.p.length===m.T,"invalid witness");
    let x=0,a=0,c=m.lambda*l.area;
    for(let t=0;t<m.T;t++){
      if(op(m,t)){
        const [on,discard]=v.p[t];assert(on===0||on===1,"bad activation");
        if(on){c+=m.O+(a===0?m.S:0);a=Math.min(m.W,a+1);if(a===m.W)x+=m.B;}else a=0;
        if(x>m.H){c+=m.V*(x-m.H);x=m.H;}
        assert(Number.isInteger(discard)&&discard>=0&&discard<=x,"bad disposal");
        x-=discard;c+=m.D*discard;
      }else assert(v.p[t]===null,"bad phase");
      x-=l.demand[t];assert(x>=0,"bank shortage");c+=m.M*x;
    }
    assert(c===v.c,"bad objective");checks.witnessReplays++;
  }
  // All edges follow the input topological order. Distances bound start
  // separation along precedence paths, with duration on each outgoing edge.
  function geometry(m){
    const n=m.d.length,L=Math.max(0,...m.edges.map(e=>e[2]));
    const path=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?0:-INF));
    for(let i=0;i<n;i++)for(let u=i;u<n;u++)if(path[i][u]>-INF)
      for(const [a,b,l] of m.edges)if(a===u)path[i][b]=Math.max(path[i][b],path[i][u]+m.d[u]+l);
    for(const [i,j,w] of m.intervals)assert(path[i][j]>-INF&&w>=0,"interval contract");
    const k=Array(m.T+1).fill(0);
    for(let t=m.T-1;t>=0;t--)k[t]=op(m,t)?Math.max(m.V,Math.min(m.D,m.M+k[t+1])):m.M+k[t+1];
    return {L,path,k};
  }
  function windows(m,g,v){
    const {t,z}=v,n=z.length,e=Array(n).fill(t),l=m.d.map(d=>m.T-d),f=Array(n).fill(t);
    for(let i=0;i<n;i++){
      if(done(z[i])){f[i]=t-(-2-z[i]);continue;}
      if(z[i]>0){f[i]=t+z[i];if(f[i]>m.T)return null;continue;}
      e[i]=Math.max(t,m.release[i]);
      for(const [u,j,lag] of m.edges)if(j===i)e[i]=Math.max(e[i],f[u]+lag);
      f[i]=e[i]+m.d[i];
    }
    for(let i=n-1;i>=0;i--)if(z[i]===-1){
      for(const [u,j,lag] of m.edges)if(u===i){
        assert(z[j]===-1,"inconsistent started set");
        l[i]=Math.min(l[i],l[j]-m.d[i]-lag);
      }
      if(e[i]>l[i])return null;
    }
    const lower=Array(m.T-t).fill(0),upper=Array(m.T-t).fill(0),compulsory=Array(m.T-t).fill(0);
    let area=0,remaining=0;
    for(let i=0;i<n;i++)if(z[i]===-1&&m.magic[i]){
      remaining++;
      for(let u=t;u<m.T;u++){if(l[i]<=u)lower[u-t]++;if(e[i]<=u)upper[u-t]++;}
    }
    for(const [i,j,w] of m.intervals){
      if(done(z[j]))continue;
      const startLatest=z[i]===-1?l[i]:t;
      // Already-started intervals are charged only on future cycles.
      const length=z[i]===-1?Math.max(g.path[i][j]+m.d[j],f[j]-l[i]):Math.max(0,f[j]-t);
      area+=w*length;
      for(let u=Math.max(t,startLatest);u<Math.min(m.T,f[j]);u++)compulsory[u-t]+=w;
    }
    if(compulsory.some(q=>q>m.cap)||area>m.cap*(m.T-t))return null;
    return {lower,upper,area,remaining,e,l};
  }
  const modes=["eager","lazy_prefix","lazy_resource","lazy_budget","lazy_block","lazy_block_full"];
  const metrics=Object.fromEntries(modes.map(mode=>[mode,{...newWork18e(),productionCalls:0,productionStates:0,productionTransitions:0,productionPeak:0,productionRawPeak:0,productionPruned:0,productionQueries:0,productionFenwick:0,productionCompileCycles:0,productionBlocks:0,expanded:0,generated:0,accepted:0,exactDuplicate:0,
    lowerPruned:0,impossibleBound:0,dominanceRemoved:0,dominanceRejected:0,dominanceChecks:0,reopened:0,
    peakOpen:0,heuristicCalls:0,windowBuilds:0,relaxStates:0,relaxTransitions:0,queueTransitions:0,firstIncumbentExpansionSum:0,incumbentCases:0,
    levelRequests:[0,0,0,0,0],levelMisses:[0,0,0,0,0],resourceCalls:0,resourceForward:0,resourceBackward:0,resourceInfeasible:0,resourcePositiveHolding:0,resourcePositiveExcess:0,resourcePriceStronger:0,pops:0,refinementSteps:0,refinementRaises:0,refinementInfinity:0,
    refinementRequeues:0,refinementPruned:0,unrefinedAtStop:0,unrefinedDiscarded:0,heapPushes:0,stalePops:0,terminalLive:0}]));
  function bounder(m,g,mode,met){
    const windowCache=new Map(),boundCache=new Map(),cache={prefix:new Map(),edf:new Map(),classes:new Map()};
    function cheap(v,w){
      const batches=Math.ceil(Math.max(0,w.remaining-v.x)/m.B);
      const active=batches?batches+Math.max(0,m.W-1-v.a):0;
      let opportunities=0;
      for(let u=v.t;u<m.T;u++)if(op(m,u))opportunities++;
      if(active>opportunities)return INF;
      return m.lambda*w.area+m.O*active+(active&&v.a===0?m.S:0);
    }
    return function h(v,level){
      met.heuristicCalls++;met.levelRequests[level]++;
      const zkey=v.t+"|"+v.z.join(","),key=zkey+"|"+v.x+"|"+v.a;
      let values=boundCache.get(key);
      if(!values){values=[undefined,undefined,undefined,undefined,undefined];boundCache.set(key,values);}
      if(values[level]!==undefined)return values[level];
      met.levelMisses[level]++;
      if(!windowCache.has(zkey)){met.windowBuilds++;windowCache.set(zkey,windows(m,g,v));}
      const w=windowCache.get(zkey),c=w?cheap(v,w):INF;
      let value=c;
      if(w&&c<INF&&level===1){
        value=resourceBank18g(m,v.t,w.lower,w.upper,v.x,v.a,met).cost+m.lambda*w.area;
        assert(c<=value,"resource weaker than count");checks.heuristicOrderChecks++;
      }
      if(w&&c<INF&&level===2){
        const p=productionWork18h();met.production=p;
        value=budgetBound18h(m,v.t,w.lower,w.upper,v.x,v.a,met,mode.startsWith("lazy_block")?production18i:production18h,mode!=="lazy_block_full").cost+m.lambda*w.area;
        delete met.production;
        for(const [k,v] of Object.entries(p)){const name="production"+k[0].toUpperCase()+k.slice(1);if(k==="peak"||k==="rawPeak")met[name]=Math.max(met[name],v);else met[name]+=v;}
        assert(c<=value,"budget weaker than count");checks.heuristicOrderChecks++;
      }
      if(w&&c<INF&&level>=3){
        const pairs=v.z.flatMap((q,i)=>q===-1&&m.magic[i]?[[w.e[i],w.l[i]]]:[]);
        value=selective18e(m,v.t,pairs,w.lower,w.upper,v.x,v.a,level===3?"envelope":"selective_witness",cache,met)+m.lambda*w.area;
        assert(c<=value,"weaker than count bound");checks.heuristicOrderChecks++;
      }
      for(let j=0;j<5;j++)if(values[j]!==undefined){
        assert(j<level?values[j]<=value:value<=values[j],"bound order");checks.heuristicOrderChecks++;
      }
      values[level]=value;return value;
    };
  }
  class Heap{
    constructor(met){this.a=[];this.met=met;}
    less(a,b){return a.f!==b.f?a.f<b.f:a.t!==b.t?a.t>b.t:a.id<b.id;}
    push(v){this.met.heapPushes++;let i=this.a.length;this.a.push(v);while(i){let p=(i-1)>>1;if(!this.less(v,this.a[p]))break;this.a[i]=this.a[p];i=p;}this.a[i]=v;}
    pop(){const a=this.a,r=a[0],x=a.pop();if(a.length){let i=0;while(2*i+1<a.length){let j=2*i+1;if(j+1<a.length&&this.less(a[j+1],a[j]))j++;if(!this.less(a[j],x))break;a[i]=a[j];i=j;}a[i]=x;}return r;}
    top(){while(this.a.length&&!this.a[0].live){this.pop();this.met.stalePops++;}return this.a[0];}
  }
  function search(m,g,mode,exact,options={}){
    const met=options.met||metrics[mode],h=bounder(m,g,mode,met),heap=new Heap(met),live=new Map(),closed=new Map();
    const n=m.d.length,levels=mode==="eager"?[4]:mode==="lazy_prefix"?[3,4]:mode==="lazy_resource"?[1,4]:[2,4];
    const budget=options.budget??INF;
    let U=INF,incumbent=null,id=0,expanded=0,pops=0,certified=0;
    const key=v=>v.t+"|"+v.z.join(",")+"|"+v.x+"|"+v.a;
    function remove(v){
      v.live=false;live.delete(v.key);
    }
    function insert(v){
      met.generated++;
      if(v.t===m.T){
        if(v.z.every(done)&&v.c<U){
          if(!incumbent){met.incumbentCases++;met.firstIncumbentExpansionSum+=expanded;}
          U=v.c;incumbent=v;replay(m,v);
        }
        return;
      }
      v.key=key(v);
      const old=live.get(v.key);
      if((old&&old.c<=v.c)||(closed.has(v.key)&&closed.get(v.key)<=v.c)){met.exactDuplicate++;return;}
      v.stage=0;
      const b=h(v,levels[v.stage]);
      if(b===INF){met.impossibleBound++;return;}
      v.f=v.c+b;
      if(v.f>=U){met.lowerPruned++;return;}
      if(old&&old.live){if(old.stage<levels.length-1)met.unrefinedDiscarded++;remove(old);}
      if(closed.has(v.key))met.reopened++;
      v.id=id++;v.live=true;live.set(v.key,v);
      heap.push(v);met.accepted++;met.peakOpen=Math.max(met.peakOpen,live.size);
    }
    const initial={t:0,z:Array(n).fill(-1),x:0,a:0,c:0,s:Array(n).fill(-1),p:[]};
    const initialBound=h(initial,levels[0]);
    insert(initial);
    const snapshots=[];
    function snapshot(record=false){
      const top=heap.top(),raw=Math.min(U,top?top.f:INF);
      certified=Math.max(certified,raw);
      assert(raw<=exact&&certified<=exact&&exact<=U,"invalid global interval "+JSON.stringify({mode,raw,certified,exact,U,m}));
      if(U<INF){checks.finiteIncumbents++;if(certified<U)checks.strictFiniteGaps++;}
      checks.certificates++;
      if(record)snapshots.push({pops,expanded,raw:encode(raw),lower:encode(certified),upper:U===INF?"no_incumbent":U});
      return certified;
    }
    snapshot(true);
    while(heap.top()&&heap.top().f<U&&pops<budget){
      const v=heap.pop();pops++;met.pops++;
      // A refinement only changes the queue key. It never closes a state.
      // Stop/checkpoint only after this operation is fully committed.
      let deferred=false;
      while(v.stage<levels.length-1){
        const previous=v.f;
        v.stage++;
        const b=h(v,levels[v.stage]),f=v.c+b;
        met.refinementSteps++;
        assert(f>=previous,"refinement lowered queue key");
        if(f>previous)met.refinementRaises++;
        v.f=f;
        if(f===INF){met.refinementInfinity++;remove(v);deferred=true;break;}
        if(f>=U){met.refinementPruned++;remove(v);deferred=true;break;}
        if(f>previous){
          heap.push(v);met.refinementRequeues++;deferred=true;break;
        }
        // Equal key: the popped label is still a minimum, so refine in place.
      }
      if(deferred){snapshot([1,4,16,64,256,1024].includes(pops));continue;}
      remove(v);closed.set(v.key,v.c);
      const t=v.t;expanded++;met.expanded++;
      const eligible=[];
      for(let i=0;i<n;i++)if(v.z[i]===-1&&t>=m.release[i]&&t+m.d[i]<=m.T&&
        m.edges.every(([u,j,l])=>j!==i||v.z[u]<=-2-l))eligible.push(i);
      for(let mask=0;mask<(1<<eligible.length);mask++){
        const z=v.z.slice(),s=v.s.slice();let demand=0;
        for(let j=0;j<eligible.length;j++)if(mask&(1<<j)){const i=eligible[j];z[i]=m.d[i];s[i]=t;demand+=m.magic[i];}
        if(demand>m.J)continue;
        let width=0;
        for(const [i,j,w] of m.intervals)if(z[i]!==-1&&!done(z[j]))width+=w;
        if(width>m.cap)continue;
        const nz=z.map(q=>q===-1?-1:q>1?q-1:q===1?-2:Math.max(-2-g.L,q-1));
        function put(stock,age,c,action){
          if(stock<demand)return;
          const r=stock-demand;
          insert({t:t+1,z:nz,x:r,a:age,c:v.c+c+m.M*r+m.lambda*width,s,p:v.p.concat([action])});
        }
        if(!op(m,t))put(v.x,v.a,0,null);
        else for(const on of [0,1]){
          const a=on?Math.min(m.W,v.a+1):0,raw=v.x+(on&&a===m.W?m.B:0),y=Math.min(raw,m.H);
          const c=m.O*on+(on&&v.a===0?m.S:0)+m.V*(raw-y);
          for(let keep=demand;keep<=y;keep++)put(keep,a,c+m.D*(y-keep),[on,y-keep]);
        }
      }
      snapshot([1,4,16,64,256,1024].includes(pops));
    }
    const lower=snapshot(true),finished=!heap.top()||heap.top().f>=U;
    if(finished)assert(lower===U&&U===exact,"unclosed optimum");
    else {assert(pops===budget&&lower<=exact&&exact<=U,"invalid budget stop");checks.stoppedChecks++;}
    met.terminalLive+=live.size;
    for(const v of live.values())if(v.stage<levels.length-1)met.unrefinedAtStop++;
    return {cost:U,lower,finished,initialBound,expanded,pops,snapshots,witness:incumbent&&{s:incumbent.s,p:incumbent.p,c:incumbent.c}};
  }
  const profiles=[
    {P:2,B:2,H:2,J:1,W:1,O:2,S:3,M:1,V:2,D:1,lambda:1},
    {P:1,B:1,H:2,J:2,W:2,O:1,S:4,M:2,V:1,D:3,lambda:2}
  ],pairs=[[0,1],[0,2],[1,2]];
  const selected=[];
  const families={threeTask:0,fourTask:0,fiveTask:0,sixTask:0,sevenTask:0,designed:0};
  function fixture(m,tag,keep){
    const g=geometry(m),exact=oracle(m);checks.fixtures++;families[tag]++;
    if(exact===INF)checks.infeasible++;else checks.feasible++;
    const result={};
    for(const mode of modes)result[mode]=search(m,g,mode,exact);

    const strong=result.eager.initialBound,prefix=result.lazy_prefix.initialBound;
    const resource=result.lazy_resource.initialBound,budget=result.lazy_budget.initialBound;
    for(const name of ["lazy_block","lazy_block_full"]){
      const r=result[name],ref=result.lazy_budget;
      assert(r.initialBound===ref.initialBound&&r.expanded===ref.expanded&&r.pops===ref.pops&&JSON.stringify(r.snapshots)===JSON.stringify(ref.snapshots),"compressed search differs");
    }
    assert(resource<=budget&&budget<=prefix&&prefix<=strong&&strong<=exact,"initial bound order");
    assert((resource===INF)===(prefix===INF)&&(budget===INF)===(prefix===INF),"budget feasibility");
    if(resource===prefix)checks.resourceInitialEqualsPrefix++;
    if(budget>resource)checks.budgetInitialStronger++;
    if(budget===prefix)checks.budgetInitialEqualsPrefix++;
    checks.initialBoundChecks++;
    if(prefix===INF)checks.initialEnvelopeInfeasible++;
    else if(prefix===exact)checks.initialEnvelopeTight++;
    else checks.initialEnvelopeStrict++;
    if(strong>prefix){checks.edfStronger++;if(strong===INF)checks.edfExtraInfeasible++;else checks.edfFiniteStronger++;}
    if(strong===exact&&strong<INF)checks.edfTight++;
    if(keep){
      // Actual independent finite-budget reruns, not only passive snapshots.
      // Reconstruct identical metric shape without mutating the matched totals.
      for(const mode of modes)for(const budget of [1,4,16]){
        const met=Object.fromEntries(Object.entries(metrics[mode]).map(([k,v])=>[k,Array.isArray(v)?v.map(()=>0):0]));
        const r=search(m,g,mode,exact,{budget,met}),full=result[mode];
        const last=r.snapshots.at(-1),match=full.snapshots.find(x=>x.pops===r.pops);
        assert(r.pops<=budget&&last.pops===r.pops&&r.lower<=exact&&exact<=r.cost,"budget receipt");
        assert(match&&match.lower===last.lower&&match.upper===last.upper&&match.expanded===last.expanded,"rerun checkpoint divergence");
        checks.resumePrefixChecks++;
      }
    }
    if(keep)selected.push({tag,m,exact:encode(exact),results:Object.fromEntries(modes.map(mode=>{
      const r=result[mode];return [mode,{initialBound:encode(r.initialBound),expanded:r.expanded,pops:r.pops,snapshots:r.snapshots,witness:r.witness}];
    }))});
  }
  for(let e=0;e<8;e++)for(let magic=0;magic<8;magic++)for(let lag=0;lag<2;lag++)
  for(let dur=0;dur<2;dur++)for(let f=0;f<2;f++)for(const cap of [2,6]){
    const edges=pairs.flatMap(([i,j],q)=>e&(1<<q)?[[i,j,lag*(1+q%2)]]:[]);
    fixture({...profiles[f],T:6,cap,d:[1,1+dur,1],release:[0,0,1],
      magic:[0,1,2].map(i=>(magic>>i)&1),edges,
      intervals:[[0,0,1],[1,1,1],[2,2,1],...edges.map(([i,j])=>[i,j,1])]},"threeTask",
      e===1&&magic===3&&lag===0&&dur===0&&f===0&&cap===6);
  }
  const graphs=[[],[[0,2,0],[1,3,0]],[[0,2,1],[1,2,0],[2,3,0]],[[0,1,0],[1,2,1],[2,3,0]]];
  for(let i=0;i<graphs.length;i++)for(const magic of [5,10,15])for(let f=0;f<2;f++)for(const cap of [3,8]){
    const edges=graphs[i];
    fixture({...profiles[f],T:7,cap,d:[1,2,1,1],release:[0,0,1,2],magic:[0,1,2,3].map(j=>(magic>>j)&1),
      edges,intervals:[[0,0,1],[1,1,1],[2,2,1],[3,3,1],...edges.map(([u,v])=>[u,v,1])]},
      "fourTask",i===1&&magic===15&&f===1&&cap===8);
  }
  const graphs5=[[[0,2,0],[1,3,1],[2,4,0]],[[0,3,0],[1,3,0],[2,4,1],[3,4,0]]];
  for(const edges of graphs5)for(const magic of [21,31])for(let f=0;f<2;f++)for(const cap of [4,10]){
    fixture({...profiles[f],T:8,cap,d:[1,2,1,1,1],release:[0,1,0,2,3],magic:[0,1,2,3,4].map(j=>(magic>>j)&1),
      edges,intervals:[[0,0,1],[1,1,1],[2,2,1],[3,3,1],[4,4,1],...edges.map(([u,v])=>[u,v,1])]},"fiveTask",false);
  }
  const graphs6=[
    [[0,2,0],[2,4,0],[1,3,1],[3,5,0]],
    [[0,2,0],[1,2,0],[2,4,1],[3,5,0],[4,5,0]]
  ];
  for(let gi=0;gi<graphs6.length;gi++)for(const magic of [21,63])for(let f=0;f<2;f++)for(const cap of [5,12]){
    const edges=graphs6[gi];
    fixture({...profiles[f],T:9,cap,d:[1,1,2,1,1,1],release:[0,0,1,2,3,3],magic:[0,1,2,3,4,5].map(j=>(magic>>j)&1),
      edges,intervals:[...Array.from({length:6},(_,i)=>[i,i,1]),...edges.map(([u,v])=>[u,v,1])]},
      "sixTask",gi===0&&magic===63&&f===1&&cap===12);
  }
  const edges7=[[0,2,0],[2,4,1],[4,6,0],[1,3,0],[3,5,0],[5,6,0]];
  for(const magic of [85,127])for(let f=0;f<2;f++)for(const cap of [5,14]){
    fixture({...profiles[f],T:10,cap,d:[1,2,1,1,1,1,1],release:[0,1,1,2,3,4,5],magic:[0,1,2,3,4,5,6].map(j=>(magic>>j)&1),
      edges:edges7,intervals:[...Array.from({length:7},(_,i)=>[i,i,1]),...edges7.map(([u,v])=>[u,v,1])]},
      "sevenTask",magic===85&&f===0&&cap===14);
  }
  // Two independently constructed full-calendar cases with the same broad
  // window and an interior singleton. One has a positive cost gap.
  fixture({T:5,cap:2,d:[1,2],release:[2,3],magic:[1,1],edges:[],intervals:[[0,0,1],[1,1,1]],
      P:2,B:1,H:1,J:1,W:1,O:1,S:0,M:1,V:0,D:0,lambda:1},"designed",true);
  // Two tasks both forced into the interior cycle: port limit violates Hall
  // although cumulative bounds allow demand on either adjacent cycle.
  fixture({T:5,cap:3,d:[1,2,2],release:[2,3,3],magic:[1,1,1],edges:[],intervals:[],
      P:1,B:2,H:4,J:1,W:1,O:1,S:0,M:0,V:0,D:0,lambda:0},"designed",true);
  // Explicit limitation of prefix-count envelopes: demand at cycles 1 and 3
  // satisfies cumulative windows but cannot cover the task fixed at cycle 2.
  const ew=[[1,3],[2,2]],q=[1,0,1];let cumulative=0;
  const witnessEnvelope=q.map((d,i)=>{const u=i+1;cumulative+=d;return {u,q:d,cumulative,lower:ew.filter(w=>w[1]<=u).length,upper:ew.filter(w=>w[0]<=u).length};});
  assert(witnessEnvelope.every(r=>r.lower<=r.cumulative&&r.cumulative<=r.upper)&&q[1]===0,"window gap witness");
  return {status:"CCG18I_GENERIC_BLOCK_SEARCH_PASS",scope:"generic deterministic synthetic task calendars only",checks,families,metrics,
    envelopeGap:{windows:ew,trace:witnessEnvelope,assignable:false},selected,
    limitations:["All refinements are generic independent-window bounds; precedence and occupancy correlations remain relaxed.","Expansion and frontier counts are not runtime benchmarks.","No full-size inherited schedule, hardware, coherent simulation, or Lean proof."]};
}
function run18i(){return {status:'CCG18I_GENERIC_BLOCK_PASS',block:blockSuite18i(),bank:suite18i(),scaling:scaling18i(),integrated:integrated18i()};}
if (typeof module !== 'undefined' && require.main === module) console.log(JSON.stringify(process.argv.includes('--benchmark')?benchmark18i():run18i(),null,2));
