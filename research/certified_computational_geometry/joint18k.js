"use strict";
// CCG-18K: model-local shared suffix cache and exact generic scalar-prefix integration.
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
    met.prefixCalls++;
    if(cache.prefixBackend)return cache.prefixBackend(t,lower,upper,x,a,memo(cache.prefix,margKey),wantTrace);
    return prefixBank18e(m,t,lower,upper,x,a,memo(cache.prefix,margKey),met,wantTrace);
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


function compile18j(m,t,L,U,met){
  const blocks=[],at=new Map();
  for(let u=t;u<m.T;){
    const op=u>0&&u%m.P===0;let v=u+1;
    while(v<m.T&&!(v>0&&v%m.P===0))v++;
    const E=[],sum=[0];let cap=Infinity,qMin=-Infinity,possible=true;
    for(let j=u;j<v;j++){
      const i=j-t;cap=Math.min(U[i],cap+m.J);E.push(cap);sum.push(sum.at(-1)+cap);
      qMin=Math.max(qMin,L[i]-m.J*(j-u+1));if(cap<L[i])possible=false;
      met.blockCompileCycles++;
    }
    const b={u,v,n:v-u,op,E,sum,qMin,possible,lEnd:L[v-t-1],areaMemo:new Map()};
    at.set(u,blocks.length);blocks.push(b);met.blockCompiled++;u=v;
  }
  return {blocks,at};
}
function holdingShape18j(m,b,q,p,met){
  // Exact sum of the capped earliest cumulative path from q to p.
  const key=q+"|"+p;
  if(b.areaMemo.has(key))return b.areaMemo.get(key);
  met.blockAreaMisses++;
  function first(pred,n){let lo=0,hi=n;while(lo<hi){const k=(lo+hi)>>1;met.blockBinarySteps++;if(pred(k))hi=k;else lo=k+1;}return lo;}
  const h=first(k=>Math.min(q+m.J*(k+1),b.E[k])>=p,b.n);
  const r=first(k=>q+m.J*(k+1)>b.E[k],h);
  const sum=r*q+m.J*r*(r+1)/2+b.sum[h]-b.sum[r]+(b.n-h)*p;
  const correction=b.n*p-sum;
  if(correction<0)throw Error("negative holding correction");
  b.areaMemo.set(key,correction);return correction;
}
function blockBank18j(m,t,L,U,x,a,memo,met,wantTrace=false,fast=true,wantWord=false){
  // A cache is scoped to one model, time origin, envelope and solver mode.
  const N=L.at(-1)??0,I=Infinity;
  if(!memo.has("compiled"))memo.set("compiled",compile18j(m,t,L,U,met));
  const {blocks}=memo.get("compiled");
  const key=(k,q,x,a)=>"f|"+[k,q,x,a].join(",");
  function dp(k,q,x,a){
    if(k===blocks.length)return {cost:q===N?0:I,choice:null};
    const id=key(k,q,x,a);if(memo.has(id))return memo.get(id);
    met.blockStates++;
    const b=blocks[k];let best={cost:I,choice:null};
    if(b.possible&&q>=b.qMin){
      for(const on of b.op?[0,1]:[null]){
        const age=on===null?a:on?Math.min(m.W,a+1):0;
        const batch=on&&age===m.W?m.B:0,raw=x+batch,y=Math.min(m.H,raw);
        const price=(on?m.O+(a===0?m.S:0):0)+m.V*(raw-y);
        const lo=Math.max(q,b.lEnd),hi=Math.min(N,q+y,q+m.J*b.n,b.E.at(-1));
        for(let p=lo;p<=hi;p++){
          met.blockDemandChoices++;
          const d=p-q,correction=holdingShape18j(m,b,q,p,met),rMax=y-d;
          const fixed=price+m.M*correction;
          function record(r,cost){if(cost<best.cost)best={cost,choice:{on,discard:y-d-r,p,r,age}};}
          if(!b.op){
            met.blockTransitions++;record(rMax,fixed+m.M*b.n*rMax+dp(k+1,p,rMax,age).cost);
          }else if(!fast){
            for(let r=0;r<=rMax;r++){
              met.blockTransitions++;record(r,fixed+m.D*(rMax-r)+m.M*b.n*r+dp(k+1,p,r,age).cost);
            }
          }else{
            // Prefix minima indexed by retained end stock, independent of
            // the incoming cumulative q, initial stock and activation action.
            const pk="p|"+[k,p,age].join(",");
            if(!memo.has(pk))memo.set(pk,[]);
            const arr=memo.get(pk);
            for(let r=arr.length;r<=rMax;r++){
              met.blockStockMinSteps++;
              const c=dp(k+1,p,r,age).cost+(m.M*b.n-m.D)*r;
              const prev=arr.at(-1);
              arr.push(!prev||c<prev.cost?{cost:c,r}:prev);
            }
            met.blockTransitions++;
            const opt=arr[rMax];record(opt.r,fixed+m.D*rMax+opt.cost);
          }
        }
      }
    }
    memo.set(id,best);return best;
  }
  let q=0,r=x,age=a,cost=dp(0,q,r,age).cost,trace=null,word=null;
  if((wantTrace||wantWord)&&cost<I){
    trace=[];word=[];
    for(let k=0;k<blocks.length;k++){
      const b=blocks[k],v=memo.get(key(k,q,r,age)).choice;
      if(!v)throw Error("missing block choice");
      for(let u=b.u;u<b.v;u++){
        const Q=Math.min(v.p,q+m.J,U[u-t]);
        trace.push(Q-q);word.push(u===b.u&&b.op?[v.on,v.discard]:null);q=Q;met.traceSteps++;
      }
      if(q!==v.p)throw Error("terminal cumulative mismatch");
      r=v.r;age=v.age;
    }
    if(q!==N)throw Error("terminal total mismatch");
  }
  return {cost,trace,word};
}
function blockWork18j(){
  return {blockCompileCycles:0,blockCompiled:0,blockStates:0,blockDemandChoices:0,blockTransitions:0,blockStockMinSteps:0,blockAreaMisses:0,blockBinarySteps:0,traceSteps:0,relaxStates:0,relaxTransitions:0,queueTransitions:0};
}
function replay18j(m,t,L,U,x,a,res){
  if(!Number.isFinite(res.cost)||!res.trace||!res.word||res.trace.length!==L.length||res.word.length!==L.length)throw Error("bad witness");
  let q=0,c=0;
  for(let i=0;i<L.length;i++){
    const u=t+i,act=res.word[i];
    if(u>0&&u%m.P===0){
      if(!act||![0,1].includes(act[0]))throw Error("invalid activation");
      const [on,discard]=act;
      if(on){c+=m.O+(a===0?m.S:0);a=Math.min(m.W,a+1);if(a===m.W)x+=m.B;}
      else a=0;
      if(x>m.H){c+=m.V*(x-m.H);x=m.H;}
      if(!Number.isInteger(discard)||discard<0||discard>x)throw Error("invalid discard");
      x-=discard;c+=m.D*discard;
    }else if(act!==null)throw Error("invalid action phase");
    const d=res.trace[i];
    if(!Number.isInteger(d)||d<0||d>m.J||d>x)throw Error("invalid withdrawal");
    q+=d;x-=d;c+=m.M*x;
    if(q<L[i]||q>U[i])throw Error("invalid prefix");
  }
  if(q!==(L.at(-1)??0)||c!==res.cost)throw Error("wrong replay cost "+[c,res.cost]);
  return c;
}

function sharedPrefix18k(m,met){
  const shapes=new Map(),suffixes=new Map(),roots=new Map(),I=Infinity,end={id:0};
  let nextShape=1,nextSuffix=1;
  function shape(op,L,U){
    const key=JSON.stringify([op,L,U]);
    if(shapes.has(key)){met.sharedShapeHits++;return shapes.get(key);}
    let cap=I,qMin=-I,possible=true;const E=[],sum=[0];
    for(let i=0;i<L.length;i++){
      cap=Math.min(U[i],cap+m.J);E.push(cap);sum.push(sum.at(-1)+cap);
      qMin=Math.max(qMin,L[i]-m.J*(i+1));if(cap<L[i])possible=false;
      met.blockCompileCycles++;
    }
    const b={id:nextShape++,op,L,U,n:L.length,E,sum,qMin,possible,lEnd:L.at(-1),areaMemo:new Map()};
    shapes.set(key,b);met.blockCompiled++;met.sharedShapes++;return b;
  }
  function intern(b,tail){
    const key=b.id+"|"+tail.id;
    if(suffixes.has(key)){met.sharedSuffixHits++;return suffixes.get(key);}
    const node={id:nextSuffix++,b,tail,F:new Map(),Z:new Map()};
    suffixes.set(key,node);met.sharedSuffixes++;return node;
  }
  function root(t,L,U){
    const key=JSON.stringify([t,L,U]);
    if(roots.has(key)){met.sharedRootHits++;return roots.get(key);}
    const N=L.at(-1)??0,parts=[];
    if(L.length!==m.T-t||L.length!==U.length||N!==(U.at(-1)??0))throw Error("invalid horizon or terminal count");
    for(let u=t;u<m.T;){
      const op=u>0&&u%m.P===0;let v=u+1;
      while(v<m.T&&!(v>0&&v%m.P===0))v++;
      parts.push(shape(op,L.slice(u-t,v-t).map(x=>x-N),U.slice(u-t,v-t).map(x=>x-N)));
      met.sharedInputCycles+=v-u;u=v;
    }
    let tail=end;for(let i=parts.length-1;i>=0;i--)tail=intern(parts[i],tail);
    const r={node:tail,N};roots.set(key,r);met.sharedRoots++;return r;
  }
  function dp(node,q,x,a){
    if(node===end)return {cost:q===0?0:I,choice:null};
    const key=[q,x,a].join(",");
    if(node.F.has(key)){met.sharedStateHits++;return node.F.get(key);}
    met.blockStates++;
    const b=node.b;let best={cost:I,choice:null};
    if(b.possible&&q>=b.qMin){
      for(const on of b.op?[0,1]:[null]){
        const age=on===null?a:on?Math.min(m.W,a+1):0;
        const batch=on&&age===m.W?m.B:0,raw=x+batch,y=Math.min(m.H,raw);
        const price=(on?m.O+(a===0?m.S:0):0)+m.V*(raw-y);
        const lo=Math.max(q,b.lEnd),hi=Math.min(0,q+y,q+m.J*b.n,b.E.at(-1));
        for(let p=lo;p<=hi;p++){
          met.blockDemandChoices++;
          const k=y-(p-q),correction=holdingShape18j(m,b,q,p,met),fixed=price+m.M*correction;
          function record(r,cost){if(cost<best.cost)best={cost,choice:{on,discard:k-r,p,r,age}};}
          if(!b.op){
            met.blockTransitions++;record(k,fixed+m.M*b.n*k+dp(node.tail,p,k,age).cost);
          }else{
            const zk=p+"|"+age;
            if(!node.Z.has(zk))node.Z.set(zk,[]);
            const arr=node.Z.get(zk);
            for(let r=arr.length;r<=k;r++){
              met.blockStockMinSteps++;
              const cost=dp(node.tail,p,r,age).cost+(m.M*b.n-m.D)*r;
              const prev=arr.at(-1);arr.push(!prev||cost<prev.cost?{cost,r}:prev);
            }
            met.blockTransitions++;const v=arr[k];record(v.r,fixed+m.D*k+v.cost);
          }
        }
      }
    }
    node.F.set(key,best);return best;
  }
  return function solve(t,L,U,x,a,wantTrace=false,wantWord=false){
    met.sharedCalls++;const {node,N}=root(t,L,U),before=met.blockStates,result=dp(node,-N,x,a);
    if(met.blockStates===before)met.sharedZeroMissCalls++;
    let trace=null,word=null;
    if((wantTrace||wantWord)&&result.cost<I){
      trace=[];word=[];let q=-N,r=x,age=a;
      for(let ptr=node;ptr!==end;ptr=ptr.tail){
        const v=ptr.F.get([q,r,age].join(",")).choice,b=ptr.b;
        for(let i=0;i<b.n;i++){
          const Q=Math.min(v.p,q+m.J,b.U[i]);trace.push(Q-q);word.push(i===0&&b.op?[v.on,v.discard]:null);q=Q;met.traceSteps++;
        }
        if(q!==v.p)throw Error("shared terminal mismatch");r=v.r;age=v.age;
      }
      if(q!==0||trace.length!==L.length)throw Error("shared witness length/total");
    }
    return {cost:result.cost,trace,word};
  };
}
function sharedWork18k(){return {...blockWork18j(),sharedCalls:0,sharedShapes:0,sharedShapeHits:0,sharedSuffixes:0,sharedSuffixHits:0,sharedRoots:0,sharedRootHits:0,sharedInputCycles:0,sharedStateHits:0,sharedZeroMissCalls:0};}
function suffixProbe18k(){
  const profiles=[
    {T:9,P:2,H:2,B:1,J:1,W:1,O:2,S:3,M:1,V:2,D:1},
    {T:9,P:3,H:3,B:2,J:2,W:2,O:1,S:4,M:2,V:1,D:3},
    {T:9,P:4,H:2,B:3,J:1,W:2,O:0,S:0,M:3,V:4,D:5}
  ];
  const work={cycle:sharedWork18k(),local:sharedWork18k(),shared:sharedWork18k()},count={queries:0,comparisons:0,feasible:0,infeasible:0,replays:0,reverseComparisons:0};
  let seed=192631;
  function draw(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
  for(const m of profiles){
    const requests=[];
    for(let sample=0;sample<32;sample++){
      const windows=Array.from({length:sample%7},()=>{const e=draw(m.T),l=e+draw(m.T-e);return [e,l];});
      for(let t=0;t<=m.T;t++){
        const w=windows.filter(z=>z[1]>=t).map(([e,l])=>[Math.max(e,t),l]);
        const L=Array.from({length:m.T-t},(_,i)=>w.filter(z=>z[1]<=t+i).length),U=Array.from({length:m.T-t},(_,i)=>w.filter(z=>z[0]<=t+i).length);
        for(const [x,a] of [[0,0],[m.H,m.W],[1,m.W-1]])requests.push({t,L,U,x,a});
      }
    }
    const solve=sharedPrefix18k(m,work.shared),expected=[];
    for(const {t,L,U,x,a} of requests){
      const c=prefixBank18e(m,t,L,U,x,a,new Map(),work.cycle,false),d=blockBank18j(m,t,L,U,x,a,new Map(),work.local,false,true),s=solve(t,L,U,x,a,true,true);
      if(c.cost!==d.cost||c.cost!==s.cost)throw Error("cross-origin suffix mismatch");
      count.queries++;count.comparisons+=2;expected.push(c.cost);
      if(c.cost<Infinity){count.feasible++;replay18j(m,t,L,U,x,a,s);count.replays++;}else count.infeasible++;
    }
    const reverse=sharedPrefix18k(m,sharedWork18k());
    for(let i=requests.length-1;i>=0;i--){const {t,L,U,x,a}=requests[i];if(reverse(t,L,U,x,a).cost!==expected[i])throw Error("reverse order mismatch");count.reverseComparisons++;}
  }
  return {count,work};
}
function suite18k(){
  const I=Infinity,assert=(v,s)=>{if(!v)throw Error(s);};
  const count={families:0,bankCases:0,feasible:0,infeasible:0,bankComparisons:0,witnessReplays:0,oracleNodes:0,oracleHistories:0,intervalChecks:0,intervalFeasible:0,intervalInfeasible:0,strictHoldingWitnesses:0,sharedComparisons:0};
  const work={cycle:blockWork18j(),direct:blockWork18j(),suffix:blockWork18j(),interval:blockWork18j(),shared:sharedWork18k()};
  // Enumerate all nondecreasing envelopes of length 1..4 with values 0..3.
  // Compare fixed-terminal, fixed-retained-stock shape against exhaustive
  // service sequences, without assuming earliest service is optimal.
  let shapeWitness=null;
  for(let len=1;len<=4;len++){
    function gen(L,U){
      if(L.length<len){
        for(let l=L.at(-1)??0;l<=3;l++)for(let u=Math.max(l,U.at(-1)??0);u<=3;u++)gen(L.concat(l),U.concat(u));
        return;
      }
      for(const J of [0,1,2,3]){
        const m={T:len,P:len+1,J,H:3},b=compile18j(m,0,L,U,work.interval).blocks[0];
        for(let q=0;q<=U[0];q++)for(let p=q;p<=Math.min(q+3,U.at(-1));p++){
          let best=I,worst=-I;
          function rec(i,Q,correction){
            if(i===len){if(Q===p){best=Math.min(best,correction);worst=Math.max(worst,correction);}return;}
            for(let d=0;d<=Math.min(J,p-Q);d++){
              const r=Q+d;if(r>=L[i]&&r<=U[i])rec(i+1,r,correction+p-r);
            }
          }rec(0,q,0);
          const valid=b.possible&&q>=b.qMin&&p>=b.lEnd&&p<=q+J*len&&p<=b.E.at(-1);
          const r=valid?holdingShape18j(m,b,q,p,work.interval):I;
          assert(r===best,"fixed endpoint shape mismatch "+JSON.stringify({L,U,J,q,p,r,best}));
          count.intervalChecks++;
          if(valid){count.intervalFeasible++;if(worst>best){count.strictHoldingWitnesses++;if(!shapeWitness)shapeWitness={L:L.slice(),U:U.slice(),J,q,p,minimum:best,maximum:worst};}}
          else count.intervalInfeasible++;
        }
      }
    }gen([],[]);
  }
  const profiles=[
    {P:2,B:1,H:2,J:2,W:1,O:2,S:3,M:1,V:2,D:1},
    {P:1,B:2,H:2,J:2,W:2,O:1,S:4,M:2,V:1,D:3},
    {P:3,B:1,H:1,J:1,W:1,O:1,S:0,M:1,V:0,D:0},
    {P:2,B:3,H:2,J:2,W:2,O:0,S:0,M:3,V:4,D:5},
    {P:1,B:2,H:3,J:1,W:3,O:5,S:7,M:0,V:4,D:2}
  ],types=[],traces=Array.from({length:5},()=>[]);
  for(let e=0;e<4;e++)for(let l=e;l<4;l++)types.push([e,l]);
  function genTrace(q,rem){if(q.length===4){traces[q.reduce((a,b)=>a+b,0)].push(q);return;}for(let d=0;d<=rem;d++)genTrace(q.concat(d),rem-d);}genTrace([],4);
  const configs=[];
  for(const p of profiles)for(const t of [0,1,3])for(const i of [0,1,2])configs.push({m:{...p,T:t+4},t,x:i===0?0:i===1?p.H:Math.min(1,p.H),a:i===0?0:i===1?p.W:Math.max(0,p.W-1),cache:new Map()});
  for(const c of configs)c.shared=sharedPrefix18k(c.m,work.shared);
  // Full fixed-trace history oracle enumerates activation and discard words.
  function fixed(c,q){
    const {m,t,x,a,cache}=c,key=q.join(",");if(cache.has(key))return cache.get(key);
    let best=I;
    function rec(i,x,a,cost){
      count.oracleNodes++;
      if(i===q.length){count.oracleHistories++;best=Math.min(best,cost);return;}
      const u=t+i,d=q[i];if(d>m.J)return;
      if(!(u>0&&u%m.P===0)){if(x>=d)rec(i+1,x-d,a,cost+m.M*(x-d));return;}
      for(const on of [0,1]){
        const age=on?Math.min(m.W,a+1):0,raw=x+(on&&age===m.W?m.B:0),y=Math.min(m.H,raw);
        for(let disc=0;disc<=y-d;disc++){
          const r=y-disc-d;
          rec(i+1,r,age,cost+m.O*on+(on&&a===0?m.S:0)+m.V*(raw-y)+m.D*disc+m.M*r);
        }
      }
    }rec(0,x,a,0);cache.set(key,best);return best;
  }
  let nontrivial=null;
  function fixture(w){
    count.families++;
    const N=w.length,L=Array.from({length:4},(_,i)=>w.filter(j=>j[1]<=i).length),U=Array.from({length:4},(_,i)=>w.filter(j=>j[0]<=i).length);
    const words=traces[N].filter(q=>{let s=0;return q.every((d,i)=>{s+=d;return s>=L[i]&&s<=U[i];});});
    for(const c of configs){
      const {m,t,x,a}=c;
      let best=I;for(const q of words)best=Math.min(best,fixed(c,q));
      const cyc=prefixBank18e(m,t,L,U,x,a,new Map(),work.cycle,true);
      const direct=blockBank18j(m,t,L,U,x,a,new Map(),work.direct,true,false,true);
      const suffix=blockBank18j(m,t,L,U,x,a,new Map(),work.suffix,true,true,true);
      const shared=c.shared(t,L,U,x,a,true,true);
      assert([cyc,direct,suffix,shared].every(r=>r.cost===best),"bank optimum mismatch "+JSON.stringify({w,m,t,x,a,best,cyc,direct,suffix}));
      count.bankCases++;count.bankComparisons+=4;count.sharedComparisons++;
      if(best===I)count.infeasible++;
      else{
        count.feasible++;
        for(const r of [direct,suffix,shared]){assert(replay18j(m,t,L,U,x,a,r)===best,"replay");count.witnessReplays++;}
        if(!nontrivial&&suffix.word.some(a=>a&&a[1]>0)&&suffix.trace.some(d=>d>0))nontrivial={windows:w.map(([e,l])=>[e+t,l+t]),m,t,x,a,L,U,cost:best,witness:suffix};
      }
    }
  }
  function multisets(w,lo){fixture(w);if(w.length===4)return;for(let i=lo;i<types.length;i++)multisets(w.concat([types[i]]),i);}
  multisets([],0);
  return {count,work,configs:configs.length,shapeWitness,nontrivial};
}

function integrated18k(timed){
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
  const modes=["eager_cycle","eager_local","eager_shared","lazy_cycle","lazy_local","lazy_shared","lazy_prefix_shared"];
  const times=Object.fromEntries(modes.map(k=>[k,0]));
  const metrics=Object.fromEntries(modes.map(mode=>[mode,{...newWork18e(),...sharedWork18k(),expanded:0,generated:0,accepted:0,exactDuplicate:0,
    lowerPruned:0,impossibleBound:0,dominanceRemoved:0,dominanceRejected:0,dominanceChecks:0,reopened:0,
    peakOpen:0,heuristicCalls:0,windowBuilds:0,relaxStates:0,relaxTransitions:0,queueTransitions:0,firstIncumbentExpansionSum:0,incumbentCases:0,
    levelRequests:[0,0,0,0,0],levelMisses:[0,0,0,0,0],resourceCalls:0,resourceForward:0,resourceBackward:0,resourceInfeasible:0,resourcePositiveHolding:0,resourcePositiveExcess:0,resourcePriceStronger:0,pops:0,refinementSteps:0,refinementRaises:0,refinementInfinity:0,
    refinementRequeues:0,refinementPruned:0,unrefinedAtStop:0,unrefinedDiscarded:0,heapPushes:0,stalePops:0,terminalLive:0}]));
  function bounder(m,g,mode,met){
    const windowCache=new Map(),boundCache=new Map(),cache={prefix:new Map(),edf:new Map(),classes:new Map()};
    if(mode.endsWith("_shared")){
      const solve=sharedPrefix18k(m,met);
      cache.prefixBackend=(t,L,U,x,a,_memo,want)=>solve(t,L,U,x,a,want);
    }else if(mode.endsWith("_local")){
      cache.prefixBackend=(t,L,U,x,a,memo,want)=>blockBank18j(m,t,L,U,x,a,memo,met,want,true);
    }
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
    const n=m.d.length,levels=mode.startsWith("eager")?[4]:mode==="lazy_prefix_shared"?[3,4]:[1,4];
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
    for(const mode of modes){const start=timed?Date.now():0;result[mode]=search(m,g,mode,exact);if(timed)times[mode]+=Date.now()-start;}

    const strong=result.eager_cycle.initialBound,prefix=result.lazy_prefix_shared.initialBound,resource=result.lazy_cycle.initialBound;
    for(const [ref,names] of [["eager_cycle",["eager_local","eager_shared"]],["lazy_cycle",["lazy_local","lazy_shared"]]]){
      for(const name of names){
        const r=result[name],b=result[ref];
        assert(r.initialBound===b.initialBound&&r.expanded===b.expanded&&r.pops===b.pops&&JSON.stringify(r.snapshots)===JSON.stringify(b.snapshots),"backend search differs "+name);
      }
    }
    assert(resource<=prefix&&prefix<=strong&&strong<=exact,"initial bound order");
    assert((resource===INF)===(prefix===INF),"resource feasibility");
    if(resource===prefix)checks.resourceInitialEqualsPrefix++;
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
  return {status:"CCG18K_GENERIC_SHARED_SUFFIX_SEARCH_PASS",scope:"generic deterministic synthetic task calendars only",checks,families,metrics,...(timed?{times}:{}),
    envelopeGap:{windows:ew,trace:witnessEnvelope,assignable:false},selected,
    limitations:["All refinements are generic independent-window bounds; precedence and occupancy correlations remain relaxed.","Expansion and frontier counts are not runtime benchmarks.","No full-size inherited schedule, hardware, coherent simulation, or Lean proof."]};
}
function run18k(){return {status:'CCG18K_GENERIC_SHARED_SUFFIX_PASS',bank:suite18k(),suffix:suffixProbe18k(),integrated:integrated18k()};}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(process.argv.includes('--timing')?integrated18k(true).times:run18k(),null,2));
