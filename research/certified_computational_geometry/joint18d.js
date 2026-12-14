"use strict";
// CCG-18D: generic interval assignment and calendar relaxation. Integrated search adapted from pinned CCG-18C.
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
function windowSuite(){
  "use strict";
  const assert=(v,s)=>{if(!v)throw Error(s);},I=Infinity;
  const H=4,types=[];for(let e=0;e<H;e++)for(let l=e;l<H;l++)types.push([e,l]);
  const allTraces=Array.from({length:5},()=>[]);
  function traces(q){
    if(q.length===H){const n=q.reduce((a,b)=>a+b,0);if(n<=4)allTraces[n].push(q.slice());return;}
    for(let d=0;d<=2;d++)traces(q.concat(d));
  }traces([]);
  function match(w,q){
    const left=q.slice();
    function rec(i){
      if(i===w.length)return left.every(x=>x===0);
      for(let t=w[i][0];t<=w[i][1];t++)if(left[t]){
        left[t]--;const yes=rec(i+1);left[t]++;if(yes)return true;
      }return false;
    }return rec(0);
  }
  function hall(w,q){
    if(q.reduce((a,b)=>a+b,0)!==w.length)return false;
    for(let a=0;a<q.length;a++)for(let b=a;b<q.length;b++)
      if(q.slice(a,b+1).reduce((a,b)=>a+b,0)<w.filter(([e,l])=>a<=e&&l<=b).length)return false;
    return true;
  }
  function edf(w,q){
    const remaining=w.map(([e,l],i)=>({e,l,i}));
    for(let t=0;t<q.length;t++){
      if(remaining.some(j=>j.l<t))return false;
      const ready=remaining.filter(j=>j.e<=t).sort((a,b)=>a.l-b.l||a.i-b.i);
      if(ready.length<q[t])return false;
      for(let j=0;j<q[t];j++)remaining.splice(remaining.indexOf(ready[j]),1);
      if(remaining.some(j=>j.l<=t))return false;
    }
    return remaining.length===0;
  }
  function prefix(w,q){
    let s=0;for(let t=0;t<q.length;t++){s+=q[t];if(s<w.filter(j=>j[1]<=t).length||s>w.filter(j=>j[0]<=t).length)return false;}return s===w.length;
  }
  // Independent exhaustive factory oracle for a fully fixed trace.
  const profiles=[
    {T:H,P:2,B:1,H:2,J:2,W:1,O:2,S:3,M:1,V:2,D:1},
    {T:H,P:1,B:2,H:2,J:2,W:2,O:1,S:4,M:2,V:1,D:3},
    {T:H,P:3,B:1,H:1,J:1,W:1,O:1,S:0,M:1,V:0,D:0}
  ];
  const configs=profiles.flatMap(m=>[{m,x:0,a:0},{m,x:m.H,a:m.W}]);
  const cache=configs.map(()=>new Map());
  let bankNodes=0;
  function fixed(m,q,u,x,a){
    bankNodes++;
    if(u===m.T)return 0;
    if(q[u]>m.J)return I;
    if(!(u>0&&u%m.P===0))return x<q[u]?I:m.M*(x-q[u])+fixed(m,q,u+1,x-q[u],a);
    let best=I;
    for(const on of [0,1]){
      const age=on?Math.min(m.W,a+1):0,raw=x+(on&&age===m.W?m.B:0),y=Math.min(m.H,raw);
      for(let d=0;d<=y-q[u];d++){
        const r=y-d-q[u],c=m.O*on+(on&&a===0?m.S:0)+m.V*(raw-y)+m.D*d+m.M*r;
        best=Math.min(best,c+fixed(m,q,u+1,r,age));
      }
    }return best;
  }
  const counts={windowMultisets:0,tracePairs:0,assignable:0,prefixFalsePositives:0,bankComparisons:0,bankFeasible:0,bankInfeasible:0,
    finiteStrictImprovements:0,extraInfeasible:0,equal:0};
  const met={relaxStates:0,relaxTransitions:0,queueTransitions:0};
  let strictWitness=null;
  function check(w){
    counts.windowMultisets++;
    const feasible=[],pfeasible=[];
    for(const q of allTraces[w.length]){
      counts.tracePairs++;
      const b=match(w,q),h=hall(w,q),g=edf(w,q),p=prefix(w,q);
      assert(b===h&&h===g&&(!b||p),"assignment disagreement "+JSON.stringify({w,q,b,h,g,p}));
      if(b){counts.assignable++;feasible.push(q);}
      if(p)pfeasible.push(q);
      if(p&&!b)counts.prefixFalsePositives++;
    }
    configs.forEach(({m,x,a},i)=>{
      function val(q){
        const k=q.join(",");if(!cache[i].has(k))cache[i].set(k,fixed(m,q,0,x,a));return cache[i].get(k);
      }
      let exact=I,pref=I;
      for(const q of feasible)exact=Math.min(exact,val(q));
      for(const q of pfeasible)pref=Math.min(pref,val(q));
      const b=edfBank(m,0,w,x,a,new Map(),met);
      counts.bankComparisons++;
      assert(b===exact&&pref<=b,"bank DP disagreement "+JSON.stringify({w,m,x,a,exact,pref,b}));
      if(b===I)counts.bankInfeasible++;else counts.bankFeasible++;
      if(b===pref)counts.equal++;
      else if(b===I)counts.extraInfeasible++;
      else {counts.finiteStrictImprovements++;if(!strictWitness)strictWitness={w:w.map(z=>z.slice()),m,x,a,prefix:pref,exact:b};}
    });
  }
  function multisets(w,lo){
    check(w);if(w.length===4)return;
    for(let j=lo;j<types.length;j++)multisets(w.concat([types[j]]),j);
  }multisets([],0);
  const badWindows=[[1,3],[2,2]],badTrace=[0,1,0,1];
  assert(prefix(badWindows,badTrace)&&!hall(badWindows,badTrace)&&!edf(badWindows,badTrace)&&!match(badWindows,badTrace),"gap witness");
  const cw=[[1,4],[2,3]],qA=[0,1,0,0,1],qB=[0,0,1,0,1];
  assert(prefix(cw,qA)&&prefix(cw,qB)&&!edf(cw,qA)&&edf(cw,qB)&&!match(cw,qA)&&match(cw,qB),"history witness");
  return {counts,edfWork:met,bankOracleNodes:bankNodes,strictWitness,
    gap:{windows:badWindows,trace:badTrace,prefix:true,assignable:false},
    history:{windows:cw,traceA:qA,traceB:qB,commonPrefixTotalAt2:1,commonFuture:[0,1],assignableA:false,assignableB:true}};
}
function integrated18d(){
  "use strict";
  const INF=Infinity, assert=(v,s)=>{if(!v)throw Error(s);};
  const op=(m,t)=>t>0&&t%m.P===0,done=q=>q<=-2;
  const sum=a=>a.reduce((x,y)=>x+y,0);
  const encode=v=>Number.isFinite(v)?v:"infeasible";
  const checks={fixtures:0,feasible:0,infeasible:0,absoluteSchedules:0,legalSchedules:0,bankOracleNodes:0,oracleTraces:0,
    initialBoundChecks:0,initialEnvelopeTight:0,initialEnvelopeStrict:0,initialEnvelopeInfeasible:0,
    initialEnvelopeStronger:0,edfStronger:0,edfExtraInfeasible:0,edfFiniteStronger:0,edfTight:0,certificates:0,finiteIncumbents:0,witnessReplays:0,heuristicOrderChecks:0};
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
  const modes=["envelope","edf"];
  const metrics=Object.fromEntries(modes.map(mode=>[mode,{expanded:0,generated:0,accepted:0,exactDuplicate:0,
    lowerPruned:0,impossibleBound:0,dominanceRemoved:0,dominanceRejected:0,dominanceChecks:0,reopened:0,
    peakOpen:0,heuristicCalls:0,windowBuilds:0,relaxStates:0,relaxTransitions:0,queueTransitions:0,firstIncumbentExpansionSum:0,incumbentCases:0}]));
  function bounder(m,g,mode,met){
    const windowCache=new Map(),boundCache=new Map(),relaxCache=new Map();
    function cheap(v,w){
      const batches=Math.ceil(Math.max(0,w.remaining-v.x)/m.B);
      const active=batches?batches+Math.max(0,m.W-1-v.a):0;
      let opportunities=0;
      for(let u=v.t;u<m.T;u++)if(op(m,u))opportunities++;
      if(active>opportunities)return INF;
      return m.lambda*w.area+m.O*active+(active&&v.a===0?m.S:0);
    }
    // Exact finite bank DP with anonymous withdrawals subject to cumulative
    // window envelopes. Memo shared among states with the same envelopes.
    function relaxed(v,w){
      const shape=v.t+"|"+w.lower.join(",")+"|"+w.upper.join(",");
      let memo=relaxCache.get(shape);
      if(!memo){memo=new Map();relaxCache.set(shape,memo);}
      function dp(u,q,x,a){
        if(u===m.T)return q===w.remaining?0:INF;
        const key=[u,q,x,a].join(",");
        if(memo.has(key))return memo.get(key);
        met.relaxStates++;
        let best=INF;
        const idx=u-v.t,lo=Math.max(0,w.lower[idx]-q),hi=Math.min(m.J,w.upper[idx]-q,w.remaining-q);
        function take(stock,age,c){
          for(let d=lo;d<=Math.min(hi,stock);d++){
            met.relaxTransitions++;
            best=Math.min(best,c+m.M*(stock-d)+dp(u+1,q+d,stock-d,age));
          }
        }
        if(!op(m,u))take(x,a,0);
        else for(const on of [0,1]){
          const age=on?Math.min(m.W,a+1):0,raw=x+(on&&age===m.W?m.B:0),y=Math.min(raw,m.H);
          const c=m.O*on+(on&&a===0?m.S:0)+m.V*(raw-y);
          for(let kept=0;kept<=y;kept++)take(kept,age,c+m.D*(y-kept));
        }
        memo.set(key,best);return best;
      }
      return dp(v.t,0,v.x,v.a)+m.lambda*w.area;
    }
    function assigned(v,w){
      const pairs=v.z.flatMap((q,i)=>q===-1&&m.magic[i]?[[w.e[i],w.l[i]]]:[]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
      const shape=v.t+"|"+JSON.stringify(pairs);
      let memo=relaxCache.get(shape);
      if(!memo){memo=new Map();relaxCache.set(shape,memo);}
      return edfBank(m,v.t,pairs,v.x,v.a,memo,met)+m.lambda*w.area;
    }
    return function h(v){
      met.heuristicCalls++;
      if(mode==="uniform")return 0;
      const zkey=v.t+"|"+v.z.join(","),key=zkey+"|"+v.x+"|"+v.a;
      if(boundCache.has(key))return boundCache.get(key);
      if(!windowCache.has(zkey)){met.windowBuilds++;windowCache.set(zkey,windows(m,g,v));}
      const w=windowCache.get(zkey);
      let b=w?cheap(v,w):INF;
      if(w&&mode!=="geometry_count"){
        const q=mode==="edf"?assigned(v,w):relaxed(v,w);
        assert(q>=b,"envelope weaker than counting bound");checks.heuristicOrderChecks++;
        b=q;
      }
      boundCache.set(key,b);return b;
    };
  }
  class Heap{
    constructor(){this.a=[];}
    less(a,b){return a.f!==b.f?a.f<b.f:a.t!==b.t?a.t>b.t:a.id<b.id;}
    push(v){let i=this.a.length;this.a.push(v);while(i){let p=(i-1)>>1;if(!this.less(v,this.a[p]))break;this.a[i]=this.a[p];i=p;}this.a[i]=v;}
    pop(){const a=this.a,r=a[0],x=a.pop();if(a.length){let i=0;while(2*i+1<a.length){let j=2*i+1;if(j+1<a.length&&this.less(a[j+1],a[j]))j++;if(!this.less(a[j],x))break;a[i]=a[j];i=j;}a[i]=x;}return r;}
    top(){while(this.a.length&&!this.a[0].live)this.pop();return this.a[0];}
  }
  function search(m,g,mode,exact){
    const met=metrics[mode],h=bounder(m,g,mode,met),heap=new Heap(),live=new Map(),groups=new Map(),closed=new Map();
    const dom=mode==="envelope_dominance",n=m.d.length;
    let U=INF,incumbent=null,id=0,expanded=0;
    const key=v=>v.t+"|"+v.z.join(",")+"|"+v.x+"|"+v.a;
    const group=v=>v.t+"|"+v.z.map(x=>x===-1?0:1).join("");
    function remove(v){
      v.live=false;live.delete(v.key);
      if(dom){const set=groups.get(v.group);set.delete(v);if(!set.size)groups.delete(v.group);}
    }
    function dominates(a,b){
      met.dominanceChecks++;
      if(a.x<b.x||a.a<b.a||a.z.some((v,i)=>v!==-1&&v>b.z[i]))return false;
      let extra=(a.x-b.x)*g.k[a.t],j=0;
      for(let u=a.t;u<m.T;u++)if(op(m,u)){
        j++;if(b.a+j>=m.W)break;if(a.a+j>=m.W)extra+=m.B*g.k[u];
      }
      return a.c+extra<=b.c;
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
      const b=h(v);
      if(b===INF){met.impossibleBound++;return;}
      v.f=v.c+b;
      if(v.f>=U){met.lowerPruned++;return;}
      if(dom){
        v.group=group(v);
        const peers=groups.get(v.group)||new Set();
        for(const p of peers)if(dominates(p,v)){met.dominanceRejected++;return;}
        for(const p of [...peers])if(dominates(v,p)){remove(p);met.dominanceRemoved++;}
      }
      if(old&&old.live)remove(old);
      if(closed.has(v.key))met.reopened++;
      v.id=id++;v.live=true;live.set(v.key,v);
      if(dom){if(!groups.has(v.group))groups.set(v.group,new Set());groups.get(v.group).add(v);}
      heap.push(v);met.accepted++;met.peakOpen=Math.max(met.peakOpen,live.size);
    }
    const initial={t:0,z:Array(n).fill(-1),x:0,a:0,c:0,s:Array(n).fill(-1),p:[]};
    const initialBound=h(initial);
    insert(initial);
    const snapshots=[];
    function snapshot(){
      const top=heap.top(),lower=Math.min(U,top?top.f:INF);
      assert(lower<=exact&&exact<=U,"invalid global interval "+JSON.stringify({mode,lower,exact,U,m}));
      if(U<INF)checks.finiteIncumbents++;
      checks.certificates++;
      snapshots.push({expanded,lower:encode(lower),upper:U===INF?"no_incumbent":U});
      return lower;
    }
    snapshot();
    while(heap.top()&&heap.top().f<U){
      const v=heap.pop();remove(v);closed.set(v.key,v.c);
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
      if([1,4,16,64,256].includes(expanded))snapshot();
    }
    const lower=snapshot();
    assert(lower===U&&U===exact,"unclosed optimum");
    return {cost:U,initialBound,expanded,snapshots,witness:incumbent&&{s:incumbent.s,p:incumbent.p,c:incumbent.c}};
  }
  const profiles=[
    {P:2,B:2,H:2,J:1,W:1,O:2,S:3,M:1,V:2,D:1,lambda:1},
    {P:1,B:1,H:2,J:2,W:2,O:1,S:4,M:2,V:1,D:3,lambda:2}
  ],pairs=[[0,1],[0,2],[1,2]];
  const selected=[];
  const families={threeTask:0,fourTask:0,fiveTask:0,designed:0};
  function fixture(m,tag,keep){
    const g=geometry(m),exact=oracle(m);checks.fixtures++;families[tag]++;
    if(exact===INF)checks.infeasible++;else checks.feasible++;
    const result={};
    for(const mode of modes)result[mode]=search(m,g,mode,exact);

    const e=result.envelope.initialBound,b=result.edf.initialBound;
    assert(e<=b&&b<=exact,"initial bound order");
    checks.initialBoundChecks++;
    if(e===INF)checks.initialEnvelopeInfeasible++;
    else if(e===exact)checks.initialEnvelopeTight++;
    else checks.initialEnvelopeStrict++;
    if(b>e){checks.edfStronger++;if(b===INF)checks.edfExtraInfeasible++;else checks.edfFiniteStronger++;}
    if(b===exact&&b<INF)checks.edfTight++;
    if(keep)selected.push({tag,m,exact:encode(exact),results:Object.fromEntries(modes.map(mode=>{
      const r=result[mode];return [mode,{initialBound:encode(r.initialBound),expanded:r.expanded,snapshots:r.snapshots,witness:r.witness}];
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
  // Two independently constructed full-calendar cases with the same broad
  // window and an interior singleton. One has a positive cost gap.
  fixture({T:5,cap:2,d:[1,2],release:[2,3],magic:[1,1],edges:[],intervals:[[0,0,1],[1,1,1]],
      P:2,B:1,H:1,J:1,W:1,O:1,S:0,M:1,V:0,D:0,lambda:1},"designed",true);
  // Two tasks both forced into the interior cycle: port limit violates Hall
  // although cumulative bounds allow demand on either adjacent cycle.
  fixture({T:5,cap:3,d:[1,2,2,1],release:[2,3,3,2],magic:[1,1,1,1],edges:[],intervals:[],
      P:1,B:2,H:4,J:1,W:1,O:1,S:0,M:0,V:0,D:0,lambda:0},"designed",true);
  // Explicit limitation of prefix-count envelopes: demand at cycles 1 and 3
  // satisfies cumulative windows but cannot cover the task fixed at cycle 2.
  const ew=[[1,3],[2,2]],q=[1,0,1];let cumulative=0;
  const witnessEnvelope=q.map((d,i)=>{const u=i+1;cumulative+=d;return {u,q:d,cumulative,lower:ew.filter(w=>w[1]<=u).length,upper:ew.filter(w=>w[0]<=u).length};});
  assert(witnessEnvelope.every(r=>r.lower<=r.cumulative&&r.cumulative<=r.upper)&&q[1]===0,"window gap witness");
  return {status:"CCG18D_GENERIC_EDF_SEARCH_PASS",scope:"generic deterministic synthetic task calendars only",checks,families,metrics,
    envelopeGap:{windows:ew,trace:witnessEnvelope,assignable:false},selected,
    limitations:["EDF closes the independent-window assignment gap; precedence and occupancy correlations remain relaxed.","Expansion and frontier counts are not runtime benchmarks.","No full-size inherited schedule, hardware, coherent simulation, or Lean proof."]};
}
function run18d(){return {status:'CCG18D_GENERIC_HALL_EDF_PASS',windows:windowSuite(),integrated:integrated18d()};}
if (typeof module !== 'undefined' && require.main === module) console.log(JSON.stringify(run18d(),null,2));
