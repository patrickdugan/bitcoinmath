"use strict";
// CCG-18J: generic full inventory block operators.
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
function suite18j(){
  const I=Infinity,assert=(v,s)=>{if(!v)throw Error(s);};
  const count={families:0,bankCases:0,feasible:0,infeasible:0,bankComparisons:0,witnessReplays:0,oracleNodes:0,oracleHistories:0,intervalChecks:0,intervalFeasible:0,intervalInfeasible:0,strictHoldingWitnesses:0};
  const work={cycle:blockWork18j(),direct:blockWork18j(),suffix:blockWork18j(),interval:blockWork18j()};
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
      assert([cyc,direct,suffix].every(r=>r.cost===best),"bank optimum mismatch "+JSON.stringify({w,m,t,x,a,best,cyc,direct,suffix}));
      count.bankCases++;count.bankComparisons+=3;
      if(best===I)count.infeasible++;
      else{
        count.feasible++;
        for(const r of [direct,suffix]){assert(replay18j(m,t,L,U,x,a,r)===best,"replay");count.witnessReplays++;}
        if(!nontrivial&&suffix.word.some(a=>a&&a[1]>0)&&suffix.trace.some(d=>d>0))nontrivial={windows:w.map(([e,l])=>[e+t,l+t]),m,t,x,a,L,U,cost:best,witness:suffix};
      }
    }
  }
  function multisets(w,lo){fixture(w);if(w.length===4)return;for(let i=lo;i<types.length;i++)multisets(w.concat([types[i]]),i);}
  multisets([],0);
  return {count,work,configs:configs.length,shapeWitness,nontrivial};
}
function scaling18j(){
  const cases=scalingFixtures18i(),rows=[];
  for(const P of [1,4,16,64]){
    const work={cycle:blockWork18j(),direct:blockWork18j(),suffix:blockWork18j()};
    let total=0;
    for(const {m,t,L,U,x,a} of cases.filter(c=>c.P===P)){
      const c=prefixBank18e(m,t,L,U,x,a,new Map(),work.cycle,false).cost;
      const d=blockBank18j(m,t,L,U,x,a,new Map(),work.direct,false,false).cost;
      const s=blockBank18j(m,t,L,U,x,a,new Map(),work.suffix,false,true).cost;
      if(!Number.isFinite(c)||c!==d||d!==s)throw Error("scaling optimum mismatch");total+=c;
    }
    rows.push({P,fixtures:8,checksum:total,work});
  }
  return {fixtures:cases.length,comparisons:cases.length*3,rows};
}
function benchmark18j(repetitions=5,batches=8){
  const cases=scalingFixtures18i(),rows=[];
  const funcs={
    cycle:({m,t,L,U,x,a})=>prefixBank18e(m,t,L,U,x,a,new Map(),blockWork18j(),false).cost,
    direct:({m,t,L,U,x,a})=>blockBank18j(m,t,L,U,x,a,new Map(),blockWork18j(),false,false).cost,
    suffix:({m,t,L,U,x,a})=>blockBank18j(m,t,L,U,x,a,new Map(),blockWork18j(),false,true).cost
  };
  for(const P of [1,4,16,64]){
    const group=cases.filter(c=>c.P===P);
    const run=fn=>group.reduce((s,z)=>s+fn(z),0),ref=run(funcs.cycle);
    for(const fn of Object.values(funcs))if(run(fn)!==ref)throw Error("warmup mismatch");
    const samples=Object.fromEntries(Object.keys(funcs).map(k=>[k,[]]));
    for(let j=0;j<repetitions;j++)for(const k of j%2===0?Object.keys(funcs):Object.keys(funcs).reverse()){
      const start=Date.now();let sum=0;for(let i=0;i<batches;i++)sum+=run(funcs[k]);
      samples[k].push(Date.now()-start);if(sum!==ref*batches)throw Error("benchmark mismatch");
    }
    rows.push({P,fixtures:group.length,checksum:ref,samples,median:Object.fromEntries(Object.entries(samples).map(([k,s])=>[k,s.slice().sort((a,b)=>a-b)[Math.floor(s.length/2)]]))});
  }
  return {timer:"V8 Date.now milliseconds, host-dependent; each sample contains batches times eight solves; one warmup, alternating order; no witnesses",repetitions,batches,rows};
}
function run18j(){return {status:'CCG18J_GENERIC_FULL_BANK_BLOCK_PASS',bank:suite18j(),scaling:scaling18j()};}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(process.argv.includes('--benchmark')?benchmark18j():run18j(),null,2));
