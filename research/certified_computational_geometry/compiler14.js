"use strict";
// CCG-14: finite periodic magic inventory and interval-colored clean scratch.
function CCG14(B,D,E,J,K){
  const ck=(x,m)=>{if(!x)throw Error(m)};
  const safe=x=>{ck(Number.isSafeInteger(x)&&x>=0,"unsafe count");return x};
  const arity={X:1,H:1,Z:1,S:1,SD:1,T:1,TD:1,M:1,ML:1,XC:1,XL:1,ZC:1,CX:2,CZ:2,CZC:2,CZL:2};
  const magic=g=>g[0]==="T"||g[0]==="TD",measure=g=>g[0]==="M"||g[0]==="ML",sum=a=>a.reduce((s,x)=>s+x,0);
  const timing={t:1,c:1,m:5,feedback:3};
  const profiles=[
    {name:"stream4",batch:4,period:1,capacity:4,ports:4},
    {name:"batch4-small",batch:16,period:4,capacity:16,ports:16},
    {name:"batch4-buffered",batch:16,period:4,capacity:64,ports:16},
    {name:"batch16-buffered",batch:64,period:4,capacity:128,ports:64}
  ];
  function heap(better){
    const a=[];
    return{get length(){return a.length},peek:()=>a[0],push(x){let i=a.length;a.push(x);while(i){const j=(i-1)>>1;if(!better(x,a[j]))break;a[i]=a[j];i=j}a[i]=x},pop(){ck(a.length>0,"empty heap");const v=a[0],x=a.pop();if(a.length){let i=0;for(;;){let j=2*i+1;if(j>=a.length)break;if(j+1<a.length&&better(a[j+1],a[j]))j++;if(!better(a[j],x))break;a[i]=a[j];i=j}a[i]=x}return v}};
  }
  // Empty bank at zero. At every positive multiple of period, deposit
  // batch tokens up to capacity, discard overflow, then allow injection.
  function bank(p){
    const {period,batch,capacity,ports}=p;
    ck([period,batch,capacity,ports].every(x=>Number.isSafeInteger(x)&&x>=1),"bank contract");
    let t=0,stock=0,area=0,produced=0,spilled=0,used=0,peak=0;
    const issues=[];
    const next=()=> (Math.floor(t/period)+1)*period;
    function advance(v){
      safe(v);ck(v>=t,"bank time reversal");if(v===t)return;
      const f=next();
      if(v<f)area+=stock*(v-t);
      else{
        const n=1+Math.floor((v-f)/period);
        area+=stock*(f-t);
        const m=Math.min(n-1,Math.floor((capacity-stock)/batch));
        area+=period*(m*stock+batch*m*(m+1)/2+(n-1-m)*capacity);
        const old=stock,supply=n*batch;stock=Math.min(capacity,stock+supply);
        produced+=supply;spilled+=old+supply-stock;peak=Math.max(peak,stock);
        area+=stock*(v-(f+(n-1)*period));
      }
      t=v;[area,produced,spilled,stock].forEach(safe);
    }
    function take(n){
      safe(n);ck(n<=stock&&n<=ports,"unavailable magic");
      if(!n)return;
      ck(!issues.length||issues.at(-1)[0]<t,"duplicate issue cycle");
      stock-=n;used+=n;issues.push([t,n]);
    }
    return{advance,take,next,get stock(){return stock},finish(){ck(produced===spilled+used+stock,"magic conservation");return{end:t,stock,area,produced,spilled,used,peak,issues}}};
  }
  // Independent cycle-wise audit.
  function auditBank(p,x){
    let stock=0,area=0,produced=0,spilled=0,used=0,peak=0,j=0;
    for(let t=0;t<=x.end;t++){
      if(t&&t%p.period===0){produced+=p.batch;spilled+=Math.max(0,stock+p.batch-p.capacity);stock=Math.min(p.capacity,stock+p.batch);peak=Math.max(peak,stock)}
      if(j<x.issues.length&&x.issues[j][0]===t){const n=x.issues[j++][1];ck(n>0&&n<=stock&&n<=p.ports,"audit issue");stock-=n;used+=n}
      if(t<x.end)area+=stock;
    }
    ck(j===x.issues.length,"issue index");for(const [k,v] of Object.entries({stock,area,produced,spilled,used,peak}))ck(x[k]===v,"bank audit "+k);
    return true;
  }
  function bankStats(p,b,capture=false){const x=b.finish();auditBank(p,x);const {issues,...rest}=x;return{...rest,issueCycles:issues.length,maxIssue:issues.reduce((m,x)=>Math.max(m,x[1]),0),audited:true,...(capture?{issues}:{})}}
  function graph(s,c=timing){
    const g=s.gates,n=g.length,pred=[],succ=Array.from({length:n},()=>[]),first=new Int32Array(s.width).fill(-1),last=new Int32Array(s.width).fill(-1),dur=new Int32Array(n),tail=new Float64Array(n),local=new Map(),raw=new Map();
    const persist=new Set(Object.entries(s.registers).filter(([k])=>["p","q","F","code"].includes(k)).flatMap(x=>x[1]));
    ck(sum(Object.values(s.registers).map(a=>a.length))===s.width,"width");
    for(let i=0;i<n;i++){
      const x=g[i],op=x[0],a=arity[op],p=new Map();ck(a,"gate "+op);
      const ids=x.slice(1,1+a);ck(ids.every(x=>Number.isInteger(x)&&x>=0&&x<s.width)&&new Set(ids).size===a,"address");
      for(const j of ids){if(last[j]>=0)p.set(last[j],0);else first[j]=i;last[j]=i}
      if(op==="ML"){ck(!local.has(x[2]),"local id");local.set(x[2],i)}
      if(op==="M"&&x.length>2){ck(!raw.has(x[2]),"measurement id");raw.set(x[2],i)}
      if(["XL","CZL","XC"].includes(op)){const source=(op==="XC"?raw:local).get(x[a+1]);ck(source!==undefined,"feedback source");p.set(source,Math.max(p.get(source)||0,c.feedback))}
      dur[i]=magic(x)?c.t:measure(x)?c.m:c.c;
      pred.push([...p]);for(const [j,lag] of p)succ[j].push([i,lag]);
    }
    let critical=0;
    for(let i=n-1;i>=0;i--){let v=0;for(const [j,l] of succ[i])v=Math.max(v,tail[j]+l);tail[i]=dur[i]+v;critical=Math.max(critical,tail[i])}
    return{s,g,n,pred,succ,first,last,dur,tail,critical,persist,T:g.filter(magic).length,M:g.filter(measure).length};
  }
  // Chronological list scheduler. Unlike a retroactive ASAP allocator,
  // a future gate cannot reserve or consume a state before it exists.
  function schedule(G,b,p,start,policy){
    const {g,n,pred,succ,dur,tail}=G;
    ck(["fifo","critical"].includes(policy),"priority");
    const order=(i,j)=>policy==="fifo"?i<j:tail[i]>tail[j]||tail[i]===tail[j]&&i<j;
    const waiting=heap((a,b)=>a.t<b.t||a.t===b.t&&a.i<b.i),m=heap(order),c=heap(order);
    const indeg=Int32Array.from(pred,x=>x.length),available=new Float64Array(n).fill(start),ts=new Float64Array(n).fill(-1),te=new Float64Array(n).fill(-1);
    for(let i=0;i<n;i++)if(!indeg[i])waiting.push({i,t:start});
    b.advance(start);const stock0=b.stock;
    let t=start,end=start,done=0,used=0;
    function fire(i){
      ck(ts[i]<0&&available[i]<=t,"readiness");ts[i]=t;te[i]=t+dur[i];end=Math.max(end,te[i]);done++;
      for(const [j,l] of succ[i]){available[j]=Math.max(available[j],te[i]+l);if(--indeg[j]===0)waiting.push({i:j,t:available[j]})}
    }
    while(done<n){
      b.advance(t);
      while(waiting.length&&waiting.peek().t<=t){const {i}=waiting.pop();(magic(g[i])?m:c).push(i)}
      while(c.length)fire(c.pop());
      const take=Math.min(p.ports,b.stock,m.length);for(let k=0;k<take;k++)fire(m.pop());b.take(take);used+=take;
      if(done===n)break;
      let next=waiting.length?waiting.peek().t:Infinity;
      if(m.length)next=Math.min(next,b.stock>0?t+1:b.next());
      ck(Number.isFinite(next)&&next>t,"schedule deadlock");t=next;
    }
    b.advance(end);ck(used===G.T,"stage T count");
    for(let i=0;i<n;i++){ck(ts[i]>=start&&te[i]-ts[i]===dur[i],"gate duration");for(const [j,l] of pred[i])ck(ts[i]>=te[j]+l,"dependency audit")}
    const span=end-start,need=Math.max(0,G.T-stock0);
    const production=need?((Math.floor(start/p.period)+Math.ceil(need/p.batch))*p.period-start+1):0;
    const lower=Math.max(G.critical,Math.ceil(G.T/p.ports),production);
    ck(span>=lower,"lower bound");
    return{start,end,span,ts,te,stock0,critical:G.critical,lower,edges:sum(pred.map(x=>x.length))};
  }
  // Half-open intervals on certified clean scratch only. Persistent
  // input/output/packet wires remain reserved throughout each stage.
  function lifetimes(G,S,emit=false){
    const {s,g,persist,first,last}=G,map=new Int32Array(s.width).fill(-1),reg={};let core=0;
    for(const [k,xs] of Object.entries(s.registers))if(["p","q","F","code"].includes(k))reg[k]=xs.map(x=>(map[x]=core++));
    const intervals=[];
    for(let x=0;x<s.width;x++)if(!persist.has(x)&&first[x]>=0)intervals.push({x,lo:S.ts[first[x]],hi:S.te[last[x]]});
    intervals.sort((a,b)=>a.lo-b.lo||a.hi-b.hi||a.x-b.x);
    const active=heap((a,b)=>a.end<b.end||a.end===b.end&&a.color<b.color),free=heap((a,b)=>a<b),events=new Map();
    let colors=0,area=0,peak=0;
    for(const x of intervals){
      while(active.length&&active.peek().end<=x.lo)free.push(active.pop().color);
      const color=free.length?free.pop():colors++;map[x.x]=core+color;active.push({end:x.hi,color});peak=Math.max(peak,active.length);area+=x.hi-x.lo;
      events.set(x.lo,(events.get(x.lo)||0)+1);events.set(x.hi,(events.get(x.hi)||0)-1);
    }
    let overlap=0,checkPeak=0,checkArea=0,prev=S.start;
    for(const [t,d] of [...events].sort((a,b)=>a[0]-b[0])){checkArea+=overlap*(t-prev);overlap+=d;ck(overlap>=0,"overlap");checkPeak=Math.max(checkPeak,overlap);prev=t}
    ck(overlap===0&&checkArea===area&&colors===peak&&peak===checkPeak,"interval coloring");
    const width=core+colors;ck(width<=s.width&&area<=colors*S.span,"scratch area");
    const sorted=Array.from({length:g.length},(_,i)=>i).sort((a,b)=>S.ts[a]-S.ts[b]||a-b),ready=new Float64Array(width).fill(S.start),remapped=[];
    for(const i of sorted){
      const a=arity[g[i][0]],ids=g[i].slice(1,a+1).map(x=>map[x]);
      ck(new Set(ids).size===a&&ids.every(x=>x>=0&&ready[x]<=S.ts[i]),"reuse collision");
      for(const x of ids)ready[x]=S.te[i];
      if(emit)remapped.push([g[i][0],...ids,...g[i].slice(a+1)]);
    }
    reg.arena14=Array.from({length:colors},(_,i)=>core+i);
    const L={persistent:core,scratchUsed:intervals.length,scratchPeak:colors,originalWidth:s.width,width,scratchArea:area,slotArea:core*S.span+area,reservedArea:width*S.span,originalArea:s.width*S.span};
    if(emit)L.stage={...s,width,registers:reg,gates:remapped};
    return L;
  }
  const model=P=>({P,live:P.stages.map(x=>graph(x)),attempt:graph(P.prep.attempt),reset:P.prep.reset?graph(P.prep.reset):null});
  function prep(M,p,policy,cap=2,capture=false){
    const b=bank(p),k=M.P.prep.deterministic?1:cap;let t=0,T=0,meas=0,total=0,area=0,peak=0;const rows=[];
    for(let i=0;i<k;i++)for(const [kind,G] of [["attempt",M.attempt],["reset",M.P.prep.deterministic?null:M.reset]]){
      if(!G)continue;
      const S=schedule(G,b,p,t,policy);t=S.end;T+=G.T;meas+=G.M;total+=G.n;area+=(G.s.width+p.capacity)*S.span;peak=Math.max(peak,G.s.width+p.capacity);
      rows.push({kind,span:S.span,T:G.T,total:G.n,width:G.s.width,lower:S.lower});
    }
    const z=bankStats(p,b,capture);ck(z.used===T,"prep magic");return{worst:t,T,meas,total,area,peak,bank:z,rows};
  }
  function live(M,p,qPer,policy,emit=false,capture=false){
    const {P}=M,{r,N,codeLen:l}=P,base=(2*r+1)*N,banks={A:bank(p),B:bank(p)},rows=[],mapped=[];
    // Offline prepared mask is SWAPped into the blank output. Both
    // live banks start empty, independently of the offline bank.
    let t=3,area=(base+N)*3,reserved=area,allocated=area,T=0,meas=0,total=3*N,peakA=r*N+p.capacity,peakB=(r+2)*N+p.capacity,oldA=peakA,oldB=peakB,localDepth=3,linkCycles=0,lower=3,edges=0;
    const advance=v=>{for(const b of Object.values(banks))b.advance(v)};
    advance(t);
    for(let i=0;i<M.live.length;i++){
      const G=M.live[i],s=G.s,other=s.party==="A"?(r+1)*N:r*N,S=schedule(G,banks[s.party],p,t,policy),L=lifetimes(G,S,emit);
      t=S.end;advance(t);localDepth+=S.span;lower+=S.lower;edges+=S.edges;
      area+=L.slotArea+other*S.span;reserved+=(L.width+other)*S.span;allocated+=(s.width+other)*S.span;T+=G.T;meas+=G.M;total+=G.n;
      if(s.party==="A"){peakA=Math.max(peakA,L.width+p.capacity);oldA=Math.max(oldA,s.width+p.capacity)}else{peakB=Math.max(peakB,L.width+p.capacity);oldB=Math.max(oldB,s.width+p.capacity)}
      const {stage:remap,...rest}=L;if(emit)mapped.push(remap);
      rows.push({name:s.name,party:s.party,start:S.start,end:S.end,depth:S.span,critical:S.critical,lower:S.lower,initialStock:S.stock0,T:G.T,total:G.n,measurements:G.M,...rest});
      if(i<2){const dt=l?100+l*(i===0?qPer:1):0,a=(base+(i===0?l:0))*dt;t+=dt;linkCycles+=dt;area+=a;reserved+=a;allocated+=a;advance(t)}
    }
    const A=bankStats(p,banks.A,capture),B0=bankStats(p,banks.B,capture);ck(A.used+B0.used===T,"live magic");
    const bankReserved=2*p.capacity*t,bankOccupied=A.area+B0.area;ck(t===localDepth+linkCycles&&area<=reserved&&reserved<=allocated&&bankOccupied<=bankReserved,"live area");
    const z={cycles:t,localDepth,linkCycles,lower,edges,T,meas,total,peakAlice:peakA,peakBob:peakB,oldPeakAlice:oldA,oldPeakBob:oldB,activeArea:area+bankOccupied,reservedArea:reserved+bankReserved,allocatedArea:allocated+bankReserved,lifetimeArea:area+bankReserved,bankReserved,bankOccupied,banks:{A,B:B0},stages:rows};
    if(emit)z.mapped=mapped;return z;
  }
  const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
  function rational(n,d){const g=gcd(n,d);return{num:String(n/g),den:String(d/g),decimal:Number(n/g)/Number(d/g)}}
  function assess(M,p,policy,qPer,emit=false,capture=false){
    const pre=prep(M,p,policy,2,capture),L=live(M,p,qPer,policy,emit,capture),P=M.P,f=D.retry(P,2).fidelity,n=BigInt(f.num),d=BigInt(f.den),U=10000000000n,T=pre.T+L.T,meas=pre.meas+L.meas,total=pre.total+L.total;
    // Same stipulated CCG-10 error rates. Use reserved (not just
    // occupied) bank slots and full colored scratch width per stage.
    const area=pre.area+L.reservedArea+1000*P.N;
    const err=10n*BigInt(total-T-meas)+100n*BigInt(T+meas)+1001n*BigInt(P.codeLen)+BigInt(area),numerator=n*U-d*err,denominator=d*U;
    return{policy,packet:P.codeLen,qPer,ideal:f,prep:pre,live:L,peak:Math.max(pre.peak,L.peakAlice,L.peakBob),errorUnits:String(err),fidelityFloor:rational(numerator<0n?0n:numerator,denominator),targetPassed:100n*numerator>=99n*denominator};
  }
  function bankTests(){
    let cases=0,colorCases=0;
    for(const period of [1,2,3])for(const batch of [1,2,4])for(const capacity of [1,3,5])for(const ports of [1,3])for(let pat=0;pat<64;pat++){
      const p={period,batch,capacity,ports},b=bank(p);let stock=0;
      for(let t=1;t<=6;t++){if(t%period===0)stock=Math.min(capacity,stock+batch);const n=(pat>>(t-1)&1)?Math.min(stock,ports):0;if(n){b.advance(t);b.take(n);stock-=n}}
      b.advance(9);auditBank(p,b.finish());cases++;
    }
    for(let a=0;a<3;a++)for(let b=a+1;b<=4;b++)for(let c=0;c<3;c++)for(let d=c+1;d<=4;d++){
      const s={name:"fixture",party:"B",width:3,registers:{q:[0],temp:[1,2]},gates:[["X",1],["X",1],["X",2],["X",2]]},G=graph(s),S={start:0,end:6,span:6,ts:[a,b,c,d],te:[a+1,b+1,c+1,d+1]};
      const L=lifetimes(G,S,true),peak=Math.max(...Array.from({length:6},(_,i)=>Number(a<=i&&i<b+1)+Number(c<=i&&i<d+1)));
      ck(L.scratchPeak===peak,"independent interval peak");colorCases++;
    }
    return{cases,colorCases};
  }
  function runTests(group="all",chunk=null,caseIndex=null){
    ck(["all","small","large"].includes(group),"test group");
    ck(chunk===null||group==="large"&&Number.isInteger(chunk)&&chunk>=0&&chunk<3,"test chunk");
    ck(caseIndex===null||group==="large"&&chunk===null&&Number.isInteger(caseIndex)&&caseIndex>=0&&caseIndex<9,"test case");
    const banks=bankTests(),channels=[];
    let index=0;
    const include=()=>{const i=index++;return caseIndex!==null?i===caseIndex:chunk===null||Math.floor(i/3)===chunk;};
    const fixtures=group==="small"?[[1,2,1],[1,3,1],[2,2,1]]:group==="large"?[[2,3,2]]:[[1,2,1],[1,3,1],[2,2,1],[2,3,2]];
    for(const [r,N,w] of fixtures){
      const P0=E.compile(r,N,w,true,"prefix"),P1=K.compile(r,N,w,{lanes:r,recordCap:r*Math.floor(E.helpers.geometry(N,w,true).ops.length/2),policy:"suffix",fanBudget:4,fanMax:2,kind:"stream"});
      for(const [kind,P] of [["prefix",P0],["stream",P1]])for(const policy of ["fifo","critical"])for(const pattern of [0,1]){
        if(!include())continue;
        const p={name:"test",batch:3,period:2,capacity:4,ports:2},L=live(model(P),p,2,policy,true),a=E.fullTest(r,N,w,true,kind,pattern,false,{...P,stages:L.mapped});
        channels.push({...a,policy,originalWidth:Math.max(L.oldPeakAlice,L.oldPeakBob),reusedWidth:Math.max(L.peakAlice,L.peakBob),bankAudited:true});
      }
    }
    if(group!=="small"&&include()){
      const P=K.compile(2,3,2,{lanes:1,recordCap:2,policy:"slack",fanBudget:2,fanMax:2,kind:"stream"}),L=live(model(P),profiles[1],2,"critical",true);
      channels.push({...E.fullTest(2,3,2,true,"stream",2,true,{...P,stages:L.mapped}),policy:"critical",originalWidth:Math.max(L.oldPeakAlice,L.oldPeakBob),reusedWidth:Math.max(L.peakAlice,L.peakBob),bankAudited:true});
    }
    ck(channels.every(x=>x.garbage===0&&Math.abs(x.fidelity-x.expected)<1e-9),"remapped channel");
    return{status:"CCG14_TESTS_PASS",group,...(chunk===null?{}:{chunk}),...(caseIndex===null?{}:{caseIndex}),banks,channels,counts:{channels:channels.length,localOutcomes:sum(channels.map(x=>x.local)),bankChecks:banks.cases,intervalChecks:banks.colorCases}};
  }
  // Independent reuse witness. Two separately clean AND ancillas
  // have disjoint lifetimes; the shared control enforces the required
  // order. Both carry coherent data and are erased with local feedback.
  function reuseTests(){
    const {and4,run,distance}=E.helpers;
    const g=[],s={name:"reuse_fixture",party:"B",width:7,registers:{q:[0,1,2,3,4],temp:[5,6]},gates:g};
    function step(a,b,t,m,z){
      g.push(...and4(a,b,t),["CZ",t,z],["H",t],["ML",t,m],["CZL",a,b,m],["XL",t,m]);
    }
    // Add an explicit shared-control barrier from reset of the first
    // scratch to the second gadget. Two CXs cancel but keep the
    // first interval live until the second control has been touched.
    // Instead use a clean unitary transfer of the zero scratch:
    // the second temporary AND follows on q[0] after its first
    // phase correction; the final reset may overlap its prefix.
    step(0,1,5,0,2);g.push(["CX",5,0],["CX",5,0]);
    step(0,3,6,1,4);
    const p={name:"reuse",batch:4,period:1,capacity:4,ports:4},G=graph(s),b=bank(p),S=schedule(G,b,p,0,"critical"),L=lifetimes(G,S,true);
    bankStats(p,b);
    // Also construct an explicitly serialized legal schedule in which
    // these two intervals do not overlap. The scheduler may overlap
    // their H/T prefixes, so the second schedule is a positive reuse
    // control independent of the resource heuristic.
    const ts=[],te=[];let end=0;
    for(let i=0;i<G.n;i++){
      let t=end;for(const [j,l] of G.pred[i])t=Math.max(t,te[j]+l);
      ts.push(t);te.push(t+G.dur[i]);end=te[i];
    }
    const M=lifetimes(G,{start:0,end,span:end,ts,te},true);
    ck(M.width===6&&M.scratchPeak===1,"strict reuse witness");
    const initial=new Map([[0n,[.5,0]],[7n,[0,.5]],[25n,[-.5,0]],[31n,[0,-.5]]]),expected=new Map();
    for(const [x,v] of initial){const a=Number(x&1n),b=Number(x>>1n&1n),c=Number(x>>2n&1n),d=Number(x>>3n&1n),e=Number(x>>4n&1n),sign=(a*b*c+a*d*e)%2?-1:1;expected.set(x,[sign*v[0],sign*v[1]])}
    let cases=0,maxError=0;
    for(const X of [L,M])for(const pattern of [0,1,2]){
      const stats={local:0,measureErr:0},out=run(initial,X.stage.gates,0n,pattern,stats),error=distance(out,expected);
      ck(error<1e-12&&stats.measureErr<1e-12,"reused scratch channel");maxError=Math.max(maxError,error);cases++;
    }
    return{status:"CCG14_REUSE_WITNESS_PASS",cases,maxError,originalWidth:s.width,greedyWidth:L.width,serializedWidth:M.width,serializedDepth:end,greedyDepth:S.span,serializedScratchPeak:M.scratchPeak};
  }
  function registry(r,N,w){
    const S=E.helpers.geometry(N,w,true).ops.length,half=Math.floor(S/2)*r;
    return [
      ["direct",E.direct(r,N)],["prefix11",E.compile(r,N,w,true,"prefix")],["stream11",E.compile(r,N,w,true,"stream")],["half12",J.compile(r,N,w,r,half,"prefix",true)],
      ["suffix13",K.compile(r,N,w,{lanes:r,recordCap:half,policy:"suffix",kind:"prefix"})],
      ["fan-quarter13",K.compile(r,N,w,{lanes:r,recordCap:Math.floor(S/4)*r,policy:"slack",fanBudget:r*N,fanMax:4,kind:"prefix"})],
      ["fan-full13",K.compile(r,N,w,{lanes:r,recordCap:S*r,policy:"prefix",fanBudget:r*N,fanMax:4,kind:"prefix"})]
    ];
  }
  const configs=[[8,16,13,700],[8,32,24,300],[16,32,24,80],[8,64,42,100]];
  function runSize(r,N,w,qPer,profile="all"){
    const ps=profiles.filter(x=>profile==="all"||profile===x.name);ck(ps.length,"profile");
    const programs=registry(r,N,w),rows=[],selected=[],staticPeak=P=>Math.max(...P.stages.map(s=>s.width)),limits=[...new Set([staticPeak(programs[2][1]),staticPeak(programs[1][1]),staticPeak(programs[3][1])])].sort((a,b)=>a-b);
    for(const [label,P] of programs){const M=model(P);for(const p of ps)for(const policy of ["fifo","critical"])rows.push({r,N,w,label,profile:p.name,...assess(M,p,policy,qPer)})}
    const sort=(a,b)=>a.live.cycles-b.live.cycles||a.live.reservedArea-b.live.reservedArea||a.live.T-b.live.T||a.peak-b.peak||a.label.localeCompare(b.label)||a.policy.localeCompare(b.policy);
    const small=x=>x?{label:x.label,policy:x.policy,cycles:x.live.cycles,localDepth:x.live.localDepth,peak:x.peak,T:x.live.T,fidelity:x.fidelityFloor.decimal,slots:x.live.reservedArea,oldPeak:Math.max(x.live.oldPeakAlice,x.live.oldPeakBob)}:null;
    for(const p of ps){
      const group=rows.filter(x=>x.profile===p.name),direct=group.filter(x=>x.label==="direct").sort(sort)[0];
      for(const limit of [...limits,null]){
        const pool=group.filter(x=>x.label!=="direct"&&(limit===null||x.peak<=limit)),earlier=pool.filter(x=>["prefix11","stream11","half12"].includes(x.label)).sort(sort)[0],best=pool.sort(sort)[0];
        const qualified=pool.filter(x=>x.targetPassed&&direct.targetPassed&&x.live.cycles<direct.live.cycles&&(limit===null||direct.peak<=limit)).sort(sort)[0];
        selected.push({profile:p.name,limit,direct:small(direct),earlier:small(earlier),best:small(best),qualified:small(qualified),pool:pool.length});
      }
    }
    return{status:"CCG14_RESOURCE_PASS",r,N,w,qPer,profile,profiles:ps,limits,rows,selected,counts:{resourceRows:rows.length,bankAudits:rows.length*3,stageAudits:sum(rows.map(x=>x.prep.rows.length+x.live.stages.length)),selections:selected.length}};
  }
  function runAll(){return{status:"CCG14_PASS",tests:runTests(),sizes:configs.map(x=>runSize(...x))}}
  function emit(r,N,w,profile="batch4-buffered"){
    const p=profiles.find(x=>x.name===profile);ck(p,"profile");
    const P=K.compile(r,N,w,{lanes:r,recordCap:r*Math.floor(E.helpers.geometry(N,w,true).ops.length/2),policy:"suffix",fanBudget:r*N,fanMax:4,kind:"stream"}),z=assess(model(P),p,"critical",2,true),{mapped,...L}=z.live;
    return{profile:p,program:{...P,stages:mapped},receipt:{...z,live:L}};
  }
  function trace(r,N,w,qPer,label,profile,policy){
    const p=profiles.find(x=>x.name===profile),P=registry(r,N,w).find(x=>x[0]===label);
    ck(p&&P,"trace registry");
    return{r,N,w,label,profile:p,...assess(model(P[1]),p,policy,qPer,false,true)};
  }
  return{runAll,runTests,runSize,emit,bankTests,reuseTests,trace,helpers:{graph,bank,bankStats,schedule,lifetimes,registry,profiles,heap}};
}
const B=require("./compiler08.js")(),C=require("./compiler09.js")(B),D=require("./compiler10.js")(B,C),E=require("./compiler11.js")(B,D),J=require("./compiler12.js")(B,D,E),K=require("./compiler13.js")(B,D,E,J),api=CCG14(B,D,E,J,K);
if(require.main===module){const a=process.argv.slice(2),v=a[0]==="--tests"?api.runTests(a[1]||"all",a[2]===undefined?null:Number(a[2])):a[0]==="--trace"?api.trace(...a.slice(1,5).map(Number),...a.slice(5,8)):a[0]==="--case"?api.runTests("large",null,Number(a[1])):a[0]==="--reuse"?api.reuseTests():a[0]==="--size"?api.runSize(...a.slice(1,5).map(Number),a[5]||"all"):a[0]==="--emit"?api.emit(...a.slice(1,4).map(Number),a[4]||"batch4-buffered"):api.runAll();console.log(JSON.stringify(v,(_,x)=>typeof x==="bigint"?String(x):x,2));}
module.exports=CCG14;
