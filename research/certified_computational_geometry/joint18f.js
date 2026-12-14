"use strict";
// CCG-18F: generic finite-calendar lazy bound refinement, adapted from pinned CCG-18E.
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

function run18f(){
  "use strict";
  const INF=Infinity, assert=(v,s)=>{if(!v)throw Error(s);};
  const op=(m,t)=>t>0&&t%m.P===0,done=q=>q<=-2;
  const sum=a=>a.reduce((x,y)=>x+y,0);
  const encode=v=>Number.isFinite(v)?v:"infeasible";
  const checks={fixtures:0,feasible:0,infeasible:0,absoluteSchedules:0,legalSchedules:0,bankOracleNodes:0,oracleTraces:0,
    initialBoundChecks:0,initialEnvelopeTight:0,initialEnvelopeStrict:0,initialEnvelopeInfeasible:0,
    initialEnvelopeStronger:0,edfStronger:0,edfExtraInfeasible:0,edfFiniteStronger:0,edfTight:0,certificates:0,finiteIncumbents:0,witnessReplays:0,heuristicOrderChecks:0,strictFiniteGaps:0,stoppedChecks:0,resumePrefixChecks:0};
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
  const modes=["eager","lazy_prefix","lazy_count","lazy_three"];
  const metrics=Object.fromEntries(modes.map(mode=>[mode,{...newWork18e(),expanded:0,generated:0,accepted:0,exactDuplicate:0,
    lowerPruned:0,impossibleBound:0,dominanceRemoved:0,dominanceRejected:0,dominanceChecks:0,reopened:0,
    peakOpen:0,heuristicCalls:0,windowBuilds:0,relaxStates:0,relaxTransitions:0,queueTransitions:0,firstIncumbentExpansionSum:0,incumbentCases:0,
    levelRequests:[0,0,0],levelMisses:[0,0,0],pops:0,refinementSteps:0,refinementRaises:0,refinementInfinity:0,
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
      if(!values){values=[undefined,undefined,undefined];boundCache.set(key,values);}
      if(values[level]!==undefined)return values[level];
      met.levelMisses[level]++;
      if(!windowCache.has(zkey)){met.windowBuilds++;windowCache.set(zkey,windows(m,g,v));}
      const w=windowCache.get(zkey),c=w?cheap(v,w):INF;
      let value=c;
      if(w&&c<INF&&level!==0){
        const pairs=v.z.flatMap((q,i)=>q===-1&&m.magic[i]?[[w.e[i],w.l[i]]]:[]);
        value=selective18e(m,v.t,pairs,w.lower,w.upper,v.x,v.a,level===1?"envelope":"selective_witness",cache,met)+m.lambda*w.area;
        assert(c<=value,"weaker than count bound");checks.heuristicOrderChecks++;
      }
      for(let j=0;j<3;j++)if(values[j]!==undefined){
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
    const n=m.d.length,levels=mode==="eager"?[2]:mode==="lazy_prefix"?[1,2]:mode==="lazy_count"?[0,2]:[0,1,2];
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

    const strong=result.eager.initialBound,prefix=result.lazy_prefix.initialBound,cheap=result.lazy_count.initialBound;
    assert(cheap===result.lazy_three.initialBound&&cheap<=prefix&&prefix<=strong&&strong<=exact,"initial bound order");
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
  return {status:"CCG18F_GENERIC_LAZY_REFINEMENT_PASS",scope:"generic deterministic synthetic task calendars only",checks,families,metrics,
    envelopeGap:{windows:ew,trace:witnessEnvelope,assignable:false},selected,
    limitations:["All refinements are generic independent-window bounds; precedence and occupancy correlations remain relaxed.","Expansion and frontier counts are not runtime benchmarks.","No full-size inherited schedule, hardware, coherent simulation, or Lean proof."]};
}
if (typeof module !== 'undefined' && require.main === module) console.log(JSON.stringify(run18f(),null,2));
