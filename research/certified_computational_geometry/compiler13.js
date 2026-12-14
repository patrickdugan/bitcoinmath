"use strict";
// CCG-13: dependency-aware log selection, parity inverse, coherent fanout and legal schedule reordering.
function CCG13(B,D,E,J){
  const ck=(x,m)=>{if(!x)throw Error(m)};
  const {alloc,geometry,materialize,stage,adj,rtof,and4,copyAnd,run,distance}=E.helpers;
  const arity={X:1,H:1,Z:1,S:1,SD:1,T:1,TD:1,M:1,ML:1,XC:1,XL:1,ZC:1,CX:2,CZ:2,CZC:2,CZL:2};
  const bits=n=>1n<<BigInt(n),has=(x,i)=>Boolean(x&bits(i));
  function recorded(c,a,b,t){return [["CX",b,a],...and4(c,a,t),["CX",t,b],["CX",b,a]]}
  function undo(c,a,b,t,m,parity){
    if(parity)return [["CX",b,a],["CX",t,b],["H",t],["ML",t,m],["CZL",c,a,m],["XL",t,m],["CX",b,a]];
    return [["CX",b,a],["CX",t,b],["CX",b,a],["H",t],["ML",t,m],["CZL",c,a,m],["CZL",c,b,m],["XL",t,m]];
  }
  function oldSwap(c,a,b){return c===true?[["CX",a,b],["CX",b,a],["CX",a,b]]:[["CX",b,a],...rtof(c,a,b),["CX",b,a]]}
  // Public dependency score: retain the last swap touching either word
  // or (optionally) the original shared mask control.
  function dependency(ops,shared){
    const prev=[],last=new Map(),after=ops.map(()=>[]),front=new Int32Array(ops.length),back=new Int32Array(ops.length);
    for(let i=0;i<ops.length;i++){
      const o=ops[i],keys=["w"+o.a,"w"+o.b];
      if(shared&&typeof o.c==="number")keys.push("c"+o.c);
      const p=[...new Set(keys.filter(k=>last.has(k)).map(k=>last.get(k)))];
      prev.push(p);front[i]=1+Math.max(0,...p.map(j=>front[j]));
      for(const j of p)after[j].push(i);
      for(const k of keys)last.set(k,i);
    }
    for(let i=ops.length-1;i>=0;i--)back[i]=1+Math.max(0,...after[i].map(j=>back[j]));
    const depth=Math.max(0,...front);
    return {depth,slack:ops.map((_,i)=>depth-(front[i]+back[i]-1)),front:[...front],back:[...back]};
  }
  function select(ops,k,policy,shared){
    const vars=ops.map((o,i)=>[o,i]).filter(([o])=>typeof o.c==="number").map(x=>x[1]);
    ck(k>=0&&k<=vars.length,"selection size");
    const dag=dependency(ops,shared);
    let order=[...vars];
    if(policy==="suffix")order.reverse();
    else if(policy==="spread"){
      // Evenly spaced midpoints of disjoint equal-rank bins.
      order=Array.from({length:k},(_,i)=>vars[Math.floor((2*i+1)*vars.length/(2*k))]);
    }else if(policy==="slack"||policy==="critical"){
      order.sort((a,b)=>(policy==="slack"?dag.slack[b]-dag.slack[a]:dag.slack[a]-dag.slack[b])||dag.back[a]-dag.back[b]||a-b);
    }else ck(policy==="prefix","record policy");
    const ids=order.slice(0,k),chosen=new Set(ids);
    ck(chosen.size===k&&ids.every(i=>typeof ops[i].c==="number"),"selection collision");
    return{chosen,dag,ids};
  }
  // Each original control retains its value; coherent copies are only
  // used for control and are uncomputed after all route corrections.
  function fanout(A,ops,lanes,budget,fanMax){
    const freq=new Map();for(const o of ops)if(typeof o.c==="number")freq.set(o.c,(freq.get(o.c)||0)+lanes);
    const entries=[...freq].map(([c,n])=>({c,n,copies:1}));
    let used=0;
    while(used<budget){
      const eligible=entries.filter(x=>x.copies<Math.min(x.n,fanMax));
      if(!eligible.length)break;
      eligible.sort((a,b)=>b.n*a.copies-a.n*b.copies||a.c-b.c);
      eligible[0].copies++;used++;
    }
    const bank=A.a("routeFanout",used),map=new Map(),f=[];
    let j=0;
    for(const o of entries){
      const x=[o.c,...bank.slice(j,j+o.copies-1)];j+=o.copies-1;map.set(o.c,x);
      for(let i=1;i<x.length;i++){const h=2**Math.floor(Math.log2(i));f.push(["CX",x[i-h],x[i]])}
    }
    ck(j===used,"fanout allocation");
    return {map,f,u:adj(f),used,controls:entries.length};
  }
  function compile(r,N,w,spec){
    const {lanes=r,recordCap=0,policy="prefix",parity=true,fanBudget=0,fanMax=1,kind="prefix"}=spec;
    ck(Number.isInteger(lanes)&&lanes>=1&&lanes<=r&&[recordCap,fanBudget,fanMax].every(Number.isInteger)&&recordCap>=0&&fanBudget>=0&&fanMax>=1,"spec");
    const old=E.compile(r,N,w,true,kind),l=old.codeLen,metrics=[];
    function build(party){
      const A=alloc(),data=A.a(party==="A"?"p":"q",r*N),F=party==="B"?A.a("F",N):null,Z=A.a("code",l),flags=F??Z.slice(0,N);
      const G=geometry(N,w,party==="B"),pad=A.a("dataPad",r*(G.P-N)),words=[...data,...pad];
      const Q=materialize(A,flags,[...G.ops.map(x=>x.c),...G.active],true);
      const ops=G.ops.map(o=>({a:o.a,b:o.b,c:Q.addr(o.c)})).filter(o=>o.c!==false),nvar=ops.filter(o=>typeof o.c==="number").length;
      const k=Math.min(nvar,Math.floor(recordCap/lanes));
      const sel=select(ops,k,policy,fanBudget===0),arena=A.a("toggleLog",k*lanes),fan=fanout(A,ops,lanes,fanBudget,fanMax);
      const g=[];let mid=Q.nextMid,recordedBits=0,otherBits=0,constantBits=0;
      if(F)for(let i=0;i<N;i++)g.push(["CX",F[i],Z[i]]);
      g.push(...Q.f,...fan.f);
      for(let start=0;start<r;start+=lanes){
        const size=Math.min(lanes,r-start),actions=[],uses=new Map();let ix=0;
        for(let i=0;i<ops.length;i++){
          const o=ops[i];
          for(let j=0;j<size;j++){
            const a=words[o.a*r+start+j],b=words[o.b*r+start+j];
            let c=o.c;
            if(typeof c==="number"){
              const u=uses.get(c)||0,x=fan.map.get(c);uses.set(c,u+1);c=x[u%x.length];
            }
            if(sel.chosen.has(i)){
              const t=arena[ix++];ck(t!==undefined,"log cap");g.push(...recorded(c,a,b,t));actions.push({c,a,b,t});recordedBits++;
            }else{
              const f=oldSwap(c,a,b);g.push(...f);actions.push({f});if(c===true)constantBits++;else otherBits++;
            }
          }
        }
        ck(ix===size*k,"toggle count");
        for(let j=0;j<w;j++)for(let lane=start;lane<start+size;lane++){
          const a=words[j*r+lane],z=Z[N+j*r+lane];
          if(F)copyAnd(g,Q.addr(G.active[j]),a,z);else g.push(["CZ",a,z]);
        }
        for(let j=actions.length-1;j>=0;j--){
          const o=actions[j];g.push(...(o.f?adj(o.f):undo(o.c,o.a,o.b,o.t,mid++,parity)));
        }
      }
      g.push(...fan.u,...Q.u);
      if(!F)g.push(...Z.map(x=>["H",x]),...Z.map((x,i)=>["M",x,i]));
      ck(recordedBits===r*k&&recordedBits+otherBits===r*nvar&&arena.length<=recordCap&&fan.used<=fanBudget,"scratch accounting");
      metrics.push({party,variableSwaps:nvar,recordedWords:k,recordedBits,otherBits,constantBits,logSlots:arena.length,fanSlots:fan.used,dagDepth:sel.dag.depth,recordedIndices:sel.ids,recordedSlack:sel.ids.reduce((a,i)=>a+sel.dag.slack[i],0)});
      return stage(A,F?"B_encode":"A_phase_erase",party,g);
    }
    return {...old,stages:[build("B"),build("A"),old.stages[2]],spec:{lanes,recordCap,policy,parity,fanBudget,fanMax,kind},metrics};
  }
  // Reorder a stage by a legal dependency DAG. Every shared-wire order
  // and measurement-to-classical-read edge is preserved. A heap chooses
  // the longest weighted remaining path; no magic budget is assumed
  // in this priority heuristic. Actual costs are scheduled by CCG-11.
  function reorderStage(s,contract){
    const g=s.gates,n=g.length,deg=new Uint8Array(n),succ=Array.from({length:n},()=>[]),last=new Int32Array(s.width).fill(-1),local=new Map(),tail=new Float64Array(n);
    for(let i=0;i<n;i++){
      const x=g[i],a=arity[x[0]],pred=new Set();
      ck(a,"arity");
      for(let j=1;j<=a;j++){const z=x[j];if(last[z]>=0)pred.add(last[z]);last[z]=i}
      if(x[0]==="ML"){ck(!local.has(x[2]),"duplicate classical id");local.set(x[2],i)}
      if(x[0]==="CZL"||x[0]==="XL"){const k=local.get(x[a+1]);ck(k!==undefined,"missing local producer");pred.add(k)}
      deg[i]=pred.size;for(const j of pred)succ[j].push(i);
    }
    const tCycle=contract.tCycle??1,cCycle=contract.cCycle??1,mCycle=contract.mCycle??1,feedback=contract.feedback??0;
    for(let i=n-1;i>=0;i--){
      const op=g[i][0],dur=op==="T"||op==="TD"?tCycle:op==="M"||op==="ML"?mCycle:op==="XC"?cCycle+feedback:cCycle;
      let next=0;
      for(const j of succ[i]){
        const c=g[j],a=arity[c[0]],extra=op==="ML"&&(c[0]==="CZL"||c[0]==="XL")&&g[i][2]===c[a+1]?feedback:0;
        next=Math.max(next,tail[j]+extra);
      }
      tail[i]=dur+next;
    }
    const heap=[],better=(a,b)=>tail[a]>tail[b]||tail[a]===tail[b]&&a<b;
    function push(v){let i=heap.length;heap.push(v);while(i){const j=(i-1)>>1;if(!better(v,heap[j]))break;heap[i]=heap[j];i=j}heap[i]=v}
    function pop(){const v=heap[0],x=heap.pop();if(heap.length){let i=0;for(;;){let j=i*2+1;if(j>=heap.length)break;if(j+1<heap.length&&better(heap[j+1],heap[j]))j++;if(!better(heap[j],x))break;heap[i]=heap[j];i=j}heap[i]=x}return v}
    for(let i=0;i<n;i++)if(!deg[i])push(i);
    const order=[],index=new Int32Array(n);
    while(heap.length){const i=pop();index[i]=order.length;order.push(i);for(const j of succ[i])if(--deg[j]===0)push(j)}
    ck(order.length===n,"dependency cycle");
    for(let i=0;i<n;i++)for(const j of succ[i])ck(index[i]<index[j],"order violation");
    return {...s,gates:order.map(i=>g[i])};
  }
  function reorder(P,c){return {...P,stages:P.stages.map(s=>reorderStage(s,c)),schedule:"critical-tail"}}
  const c4={factory:4,tCycle:1,cCycle:1,mCycle:5,feedback:3};
  const c16={...c4,factory:16};
  const unit={factory:1000000,tCycle:1,cCycle:1,mCycle:1,feedback:0};
  function bestSchedule(P,c){
    const a=E.costs(P,c),Q=reorder(P,c),b=E.costs(Q,c);
    ck(a.liveT===b.liveT&&a.liveTotal===b.liveTotal&&a.peakAlice===b.peakAlice&&a.peakBob===b.peakBob,"scheduler accounting");
    return b.liveDepth<a.liveDepth?{P:Q,cost:b,order:"critical-tail",originalDepth:a.liveDepth}:{P,cost:a,order:"original",originalDepth:a.liveDepth};
  }
  function gadgets(){
    let cases=0,error=0,measurement=0;
    const s=new Map([[0n,[.5,0]],[1n,[0,.5]],[6n,[-.5,0]],[23n,[0,-.5]]]);
    const perm=x=>has(x,0)&&has(x,1)!==has(x,2)?x^6n:x;
    const target=new Map();
    for(const [x,v] of s){const y=perm(x),sign=has(y,0)&&has(y,1)?-1:1;target.set(x|(has(y,2)?32n:0n),[v[0]*sign,v[1]*sign])}
    for(const parity of [false,true])for(const m of [0,1,2]){
      const st={local:0,measureErr:0},gs=[...recorded(0,1,2,3),["CZ",0,1],["CX",2,5],...undo(0,1,2,3,0,parity)];
      const out=run(s,gs,0n,m,st);error=Math.max(error,distance(out,target));measurement=Math.max(measurement,st.measureErr);cases++;
    }
    ck(error<1e-12&&measurement<1e-12,"parity inverse");
    return{cases,error,measurement};
  }
  function full(r,N,w,spec,pattern,fallback=false,priority=false){
    const P=compile(r,N,w,spec),Q=priority?reorder(P,c4):P;
    return {...E.fullTest(r,N,w,true,spec.kind??"prefix",pattern,fallback,Q),spec:P.spec,priority};
  }
  function runTests(group="all"){
    ck(["all","small","large"].includes(group),"test group");
    const gadget=gadgets(),channels=[];
    const fixtures=group==="small"?[[1,2,1],[1,3,1],[2,2,1]]:group==="large"?[[2,3,2],[2,4,2]]:[[1,2,1],[1,3,1],[2,2,1],[2,3,2],[2,4,2]];
    for(const [r,N,w] of fixtures){
      const S=geometry(N,w,true).ops.length,k=Math.floor(S/2)*r;
      const specs=[
        {lanes:r,recordCap:k,policy:"prefix",parity:false,fanBudget:0},
        {lanes:r,recordCap:k,policy:"suffix",parity:true,fanBudget:0},
        {lanes:r,recordCap:k,policy:"spread",parity:true,fanBudget:r*N,fanMax:r},
        {lanes:r,recordCap:k,policy:"slack",parity:true,fanBudget:r*N,fanMax:r,kind:"stream"},
        {lanes:1,recordCap:9999,policy:"critical",parity:true,fanBudget:4,fanMax:2},
      ];
      for(const s of specs)for(const priority of [false,true])for(const pattern of [0,1,2])channels.push(full(r,N,w,s,pattern,false,priority));
    }
    if(group!=="small")for(const priority of [false,true])channels.push(full(2,3,2,{lanes:2,recordCap:999,policy:"slack",fanBudget:4,fanMax:2},2,true,priority));
    return {status:"CCG13_TESTS_PASS",group,gadget,channels,counts:{channels:channels.length,localOutcomes:channels.reduce((a,x)=>a+x.local,0)}};
  }
  const configs=[[8,8,6],[8,16,13],[16,16,13],[8,32,24],[16,32,24],[8,64,42]];
  function runSize(r,N,w,part="all"){
      ck(["all","refs","plain","fan","other"].includes(part),"resource group");
      const rows=[];
      const S=geometry(N,w,true).ops.length,cap=Math.floor(S/2)*r;
      const direct=E.direct(r,N),dir4=bestSchedule(direct,c4),dir16=bestSchedule(direct,c16);
      const baseline=E.compile(r,N,w,true,"prefix"),baselineT=E.costs(baseline,unit).liveT;
      const baseStream=E.compile(r,N,w,true,"stream"),streamT=E.costs(baseStream,unit).liveT;
      const refs=[
        ["ccg11-prefix",baseline],
        ["ccg11-stream",baseStream],
        ["ccg12-half",J.compile(r,N,w,r,cap,"prefix",true)],
        ["ccg12-full",J.compile(r,N,w,r,S*r,"prefix",true)]
      ];
      const specs=[];
      for(const policy of ["prefix","suffix","spread","slack","critical"])specs.push({label:"half-"+policy,lanes:r,recordCap:cap,policy,parity:true,fanBudget:0});
      specs.push({label:"half-prefix-split",lanes:r,recordCap:cap,policy:"prefix",parity:false,fanBudget:0});
      for(const policy of ["prefix","slack","critical"])specs.push({label:"fan-half-"+policy,lanes:r,recordCap:cap,policy,parity:true,fanBudget:r*N,fanMax:4});
      specs.push({label:"fan-full",lanes:r,recordCap:S*r,policy:"prefix",parity:true,fanBudget:r*N,fanMax:4});
      specs.push({label:"fan-quarter",lanes:r,recordCap:Math.floor(S/4)*r,policy:"slack",parity:true,fanBudget:r*N,fanMax:4});
      specs.push({label:"fan-no-record",lanes:r,recordCap:0,policy:"prefix",parity:true,fanBudget:r*N,fanMax:4});
      specs.push({label:"stream-half",lanes:r,recordCap:cap,policy:"slack",parity:true,fanBudget:r*N,fanMax:4,kind:"stream"});
      specs.push({label:"stream-quarter",lanes:r,recordCap:Math.floor(S/4)*r,policy:"slack",parity:true,fanBudget:r*N,fanMax:4,kind:"stream"});
      // Keep the old lane-group trade-off visible.
      specs.push({label:"fan-lane4-full-stream",lanes:Math.min(4,r),recordCap:S*Math.min(4,r),policy:"prefix",parity:true,fanBudget:r*N,fanMax:4,kind:"stream"});
      function visit(label,P){
        const kind=P.spec?.kind??P.correctionKind??"prefix",baseT=kind==="stream"?streamT:baselineT;
        const records=P.metrics?.reduce((a,x)=>a+(x.recordedBits??x.recordedBitSwaps),0)??0;
        const z=E.costs(P,unit);
        ck(z.liveT===baseT-4*records,"T identity "+label);
        const resources=[];
        for(const [name,contract,ds] of [["four",c4,dir4],["sixteen",c16,dir16]]){
          const p=bestSchedule(P,contract),d=ds.cost,intervals=E.frontier(p.P,ds.P,p.cost,d,2,contract);
          const a=p.cost;
          resources.push({contract:name,order:p.order,originalDepth:p.originalDepth,depth:a.liveDepth,T:a.liveT,total:a.liveTotal,measurements:a.localMeasurements,A:a.peakAlice,B:a.peakBob,slots:a.liveSlotCycles,directDepth:d.liveDepth,directOriginalDepth:ds.originalDepth,intervals});
        }
        rows.push({r,N,w,packet:P.codeLen,label,spec:P.spec??null,metrics:P.metrics??null,records,resources});
      }
      if(part==="all"||part==="refs")for(const [label,P] of refs)visit(label,P);
      for(const spec of specs){
        const bucket=spec.label.startsWith("half-")?"plain":spec.label.startsWith("fan-")&&!spec.label.includes("stream")?"fan":"other";
        if(part==="all"||part===bucket)visit(spec.label,compile(r,N,w,spec));
      }
      const selected=part==="all"?selectRows(rows):[];
      return{status:"CCG13_RESOURCE_PASS",r,N,w,part,rows,selected,counts:{resourceRows:rows.length,intervals:rows.flatMap(x=>x.resources).flatMap(x=>x.intervals).length,widthSelections:selected.length}};
  }
  function selectRows(group){
      ck(group.length===19,"complete registered group");
      const {r,N,w}=group[0],selected=[],maxWidth=x=>Math.max(x.A,x.B);
      const old=group.find(x=>x.label==="ccg12-half"),oldFull=group.find(x=>x.label==="ccg12-full"),oldPrefix=group.find(x=>x.label==="ccg11-prefix"),oldStream=group.find(x=>x.label==="ccg11-stream");
      const capList=[...new Set([maxWidth(oldStream.resources[0]),maxWidth(oldPrefix.resources[0]),maxWidth(old.resources[0]),maxWidth(oldFull.resources[0])])].sort((a,b)=>a-b);
      for(const c of ["four","sixteen"])for(const limit of capList){
        const rr=x=>x.resources.find(z=>z.contract===c);
        const pool=group.filter(x=>maxWidth(rr(x))<=limit);
        if(!pool.length)continue;
        pool.sort((a,b)=>rr(a).depth-rr(b).depth||rr(a).T-rr(b).T||a.label.localeCompare(b.label));
        const x=pool[0],a=rr(x);
        const byContract=group.filter(x=>maxWidth(rr(x))<=limit&&x.label.startsWith("ccg"));
        const oldBest=Math.min(...byContract.map(x=>rr(x).originalDepth));
        const oldRescheduled=Math.min(...byContract.map(x=>rr(x).depth));
        selected.push({r,N,w,contract:c,limit,label:x.label,depth:a.depth,T:a.T,A:a.A,B:a.B,order:a.order,interval:a.intervals[0]?.interval??null,oldBest,oldRescheduled,pool:pool.length});
      }
      return selected;
  }
  function runAll(){
    const {gadget,channels}=runTests(),rows=[],selected=[];
    for(const args of configs){const x=runSize(...args);rows.push(...x.rows);selected.push(...x.selected)}
    return{status:"CCG13_DAG_ROUTE_PASS",gadget,channels,rows,selected,counts:{channels:channels.length,localOutcomes:channels.reduce((a,x)=>a+x.local,0),resourceRows:rows.length,intervals:rows.flatMap(x=>x.resources).flatMap(x=>x.intervals).length,widthSelections:selected.length}};
  }
  function emit(r,N,w,spec,priority=true){const P=compile(r,N,w,spec);return priority?reorder(P,c4):P}
  return{runAll,runTests,runSize,selectRows,compile,emit,gadgets,full,bestSchedule,dependency,select};
}
const B=require("./compiler08.js")(),C=require("./compiler09.js")(B),D=require("./compiler10.js")(B,C),E=require("./compiler11.js")(B,D),J=require("./compiler12.js")(B,D,E),api=CCG13(B,D,E,J);
if(require.main===module){const a=process.argv.slice(2),v=a[0]==="--emit"?api.emit(...a.slice(1,4).map(Number),JSON.parse(a[4]),a[5]!=="original"):a[0]==="--tests"?api.runTests(a[1]||"all"):a[0]==="--size"?api.runSize(...a.slice(1,4).map(Number),a[4]||"all"):api.runAll();console.log(JSON.stringify(v,(_,x)=>typeof x==="bigint"?String(x):x,2));}
module.exports=CCG13;
