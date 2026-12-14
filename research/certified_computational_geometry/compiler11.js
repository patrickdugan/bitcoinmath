"use strict";
// CCG-11: stable recursive compaction and measurement-assisted cleanup.
function CCG11(B,D){
  const ck=(x,m)=>{if(!x)throw Error(m)};
  const pow=n=>1n<<BigInt(n),bit=i=>1n<<BigInt(i),has=(x,i)=>Boolean(x&bit(i)),one=(x,i)=>Number(x>>BigInt(i)&1n);
  const wt=x=>{let n=0;while(x){n++;x&=x-1n}return n};
  const log=x=>x<=1?0:Math.ceil(Math.log2(x));
  const arity={X:1,H:1,Z:1,S:1,SD:1,T:1,TD:1,M:1,ML:1,XC:1,XL:1,ZC:1,CX:2,CZ:2,CZC:2,CZL:2};
  const alloc=()=>{let n=0;const reg={};return{reg,a(k,m){ck(!Object.hasOwn(reg,k),"register");return reg[k]=Array.from({length:m},()=>n++)},width:()=>n}};
  const adj=gs=>[...gs].reverse().map(g=>g[0]==="T"?["TD",g[1]]:g[0]==="TD"?["T",g[1]]:g[0]==="S"?["SD",g[1]]:g[0]==="SD"?["S",g[1]]:g);
  const rtof=(a,b,t)=>[["H",t],["T",t],["CX",b,t],["TD",t],["CX",a,t],["T",t],["CX",b,t],["TD",t],["H",t]];
  const and4=(a,b,t)=>[...rtof(a,b,t),["SD",t]];
  function stage(A,name,party,gates){return{name,party,width:A.width(),registers:A.reg,gates}}
  // A pure Boolean DAG. Constants are booleans; nonconstant nodes are objects.
  function logic(N){
    const inputs=Array.from({length:N},(_,i)=>({op:"in",i}));
    const neg=a=>typeof a==="boolean"?!a:a.op==="not"?a.a:{op:"not",a};
    const xor=(a,b)=>a===b?false:a===false?b:b===false?a:a===true?neg(b):b===true?neg(a):{op:"xor",a,b};
    const and=(a,b)=>a===false||b===false?false:a===true?b:b===true||a===b?a:{op:"and",a,b};
    function add(a,b){
      ck(a.length===b.length,"count width");
      const z=[];let c=false;
      for(let i=0;i<a.length;i++){const x=xor(a[i],b[i]);z.push(xor(x,c));c=xor(and(a[i],b[i]),and(x,c))}
      z.push(c);return z;
    }
    function le(count,m){
      ck(count.length===log(m)+1&&m===2**log(m),"power of two threshold");
      let row=[neg(count.at(-1))];
      for(let j=count.length-2;j>=0;j--){const next=[];for(const a of row){const b=and(a,count[j]);next.push(xor(a,b),b)}row=next}
      let s=false;return row.map(x=>s=xor(s,x));
    }
    return{inputs,neg,xor,and,add,le};
  }
  // Stable active-word compaction. Count every subtree, rotate only its
  // right half by the left active count, then exchange aligned tail words.
  function geometry(N,w,needActive){
    const L=logic(N),P=2**log(N),ops=[];
    function tree(i,m){
      if(m===1)return[L.inputs[i]??false];
      const h=m/2,a=tree(i,h),b=tree(i+h,h);
      for(let k=0;k<log(h);k++){
        const d=2**k;
        for(let v=0;v<d;v++)for(let j=v+d;j<h;j+=d)ops.push({a:i+h+v,b:i+h+j,c:a[k]});
      }
      const flags=L.le(a,h);
      for(let j=0;j<h;j++)ops.push({a:i+j,b:i+h+j,c:flags[j]});
      return L.add(a,b);
    }
    const count=tree(0,P),active=needActive?L.le(count,P).slice(0,w).map(L.neg):[];
    return{P,L,ops:ops.filter(x=>x.c!==false),active};
  }
  // Prefix one-hot selected-index flags for direct phase correction. A
  // truncated state can become all-zero on invalid masks; valid masks
  // contain at most w ones and use precisely the specified payload slots.
  function prefix(N,w){
    const L=logic(N),edges=[];
    let c=[true];
    for(let i=0;i<N;i++){
      const e=c.map(a=>L.and(a,L.inputs[i]));
      for(let j=0;j<e.length;j++)if(e[j]!==false)edges.push({i,j,c:e[j]});
      const t=[];for(let j=0;j<Math.min(i+2,w);j++)t.push(L.xor(L.xor(c[j]??false,e[j]??false),e[j-1]??false));
      c=t;
    }
    return{L,edges};
  }
  function topology(roots){
    const order=[],seen=new Set();
    function visit(v){if(typeof v==="boolean"||v.op==="in"||seen.has(v))return;visit(v.a);if(v.b!==undefined)visit(v.b);seen.add(v);order.push(v)}
    roots.forEach(visit);return order;
  }
  function materialize(A,flags,roots,measured,arena=null,start=0){
    const order=topology(roots);
    const wires=arena?arena.slice(0,order.length):A.a("logic",order.length);
    ck(wires.length===order.length,"insufficient reusable logic arena");
    const mapping=new Map(order.map((v,i)=>[v,wires[i]]));
    const addr=v=>typeof v==="boolean"?v:v.op==="in"?flags[v.i]:mapping.get(v);
    const f=[],u=[];let mid=start,andCount=0;
    for(const v of order){
      const a=addr(v.a),t=addr(v),b=v.b===undefined?null:addr(v.b);
      ck(Number.isInteger(a)&&Number.isInteger(t),"simplified DAG");
      let g;
      if(v.op==="not")g=[["X",t],["CX",a,t]];
      else if(v.op==="xor"){ck(Number.isInteger(b)&&a!==b,"xor");g=[["CX",a,t],["CX",b,t]]}
      else{ck(v.op==="and"&&Number.isInteger(b)&&a!==b,"and");g=and4(a,b,t);andCount++}
      f.push(...g);
      if(measured&&v.op==="and"){const k=mid++;u.push([["H",t],["ML",t,k],["CZL",a,b,k],["XL",t,k]])}
      else u.push(adj(g));
    }
    return{addr,f,u:u.reverse().flat(),andCount,nodes:order.length,measurements:mid-start,nextMid:mid};
  }
  function route(data,r,G,Q){
    const g=[];
    for(const op of G.ops){
      const c=Q.addr(op.c);
      if(c===false)continue;
      for(let j=0;j<r;j++){
        const a=data[op.a*r+j],b=data[op.b*r+j];
        if(c===true)g.push(["CX",a,b],["CX",b,a],["CX",a,b]);
        else g.push(["CX",b,a],...rtof(c,a,b),["CX",b,a]);
      }
    }
    return g;
  }
  function copyAnd(g,c,q,z){if(c===true)g.push(["CX",q,z]);else if(c!==false)g.push(...and4(c,q,z))}
  function correction(g,c,q,m){if(c===true)g.push(["ZC",q,m]);else if(c!==false)g.push(["CZC",c,q,m])}
  // Bounded-width direct phase correction. Keep a reversible binary
  // prefix count, decode only the row's possible payload indices, clear
  // the shared decoder arena, then advance the count. No q data routing.
  function streamCorrection(c,r,N,w,measured){
    const k=Math.max(1,log(w+1)),counter=c.A.a("prefixCounter",k),carry=c.A.a("prefixCarry",k-1);
    const plans=[];
    for(let i=0;i<N;i++){
      const L=logic(k+1);let row=[L.inputs[0]];
      for(let j=k-1;j>=0;j--){
        const b=2**j>i?false:L.inputs[j+1],next=[];
        for(const a of row){const hi=L.and(a,b);next.push(L.xor(a,hi),hi)}
        row=next;
      }
      plans.push(row.slice(0,Math.min(i+1,w)));
    }
    const arena=c.A.a("logic",Math.max(...plans.map(p=>topology(p).length))),g=[];
    let mid=0,ands=0;
    function bump(f,subtract){
      if(subtract)for(const b of counter)g.push(["X",b]);
      for(let j=1;j<k;j++)g.push(...and4(j===1?f:carry[j-2],counter[j-1],carry[j-1]));
      ands+=k-1;
      // Carry j is erased while its two inputs still have their old
      // values. High-to-low update order is essential.
      for(let j=k-1;j>=1;j--){
        const a=j===1?f:carry[j-2],b=counter[j-1],t=carry[j-1];
        g.push(["CX",t,counter[j]]);
        if(measured){const id=mid++;g.push(["H",t],["ML",t,id],["CZL",a,b,id],["XL",t,id])}
        else g.push(...adj(and4(a,b,t)));
      }
      g.push(["CX",f,counter[0]]);
      if(subtract)for(const b of counter)g.push(["X",b]);
    }
    for(let i=0;i<N;i++){
      const Q=materialize(c.A,[c.F[i],...counter],plans[i],measured,arena,mid);
      mid=Q.nextMid;ands+=Q.andCount;g.push(...Q.f);
      for(let j=0;j<plans[i].length;j++)for(let b=0;b<r;b++)correction(g,Q.addr(plans[i][j]),c.data[i*r+b],N+j*r+b);
      g.push(...Q.u);
      if(i<N-1)bump(c.F[i],false);
    }
    for(let i=N-2;i>=0;i--)bump(c.F[i],true);
    return{g,nodes:arena.length+counter.length+carry.length,andCount:ands,measurements:mid,arena:arena.length,counter:k};
  }
  function compile(r,N,w,measured=true,correctionKind="prefix"){
    ck(N>=1&&r>=1&&w>=1&&w<=N,"positive packet caps only");
    const M=B.model(r,N,w),l=N+r*w,prep=D.emit(r,N,w,false,true).prep;
    function layout(party,code,withPad){
      const A=alloc(),data=A.a(party==="A"?"p":"q",r*N),F=party==="B"?A.a("F",N):null,Z=code?A.a("code",l):[];
      const flags=party==="A"?Z.slice(0,N):F;
      const P=2**log(N),padding=withPad?A.a("dataPad",r*(P-N)):[];
      return{A,data:[...data,...padding],F,flags,Z};
    }
    const tx=layout("B",true,true),G=geometry(N,w,true);
    const Q=materialize(tx.A,tx.flags,[...G.ops.map(x=>x.c),...G.active],measured),R=route(tx.data,r,G,Q),payload=[];
    for(let j=0;j<w;j++)for(let k=0;k<r;k++)copyAnd(payload,Q.addr(G.active[j]),tx.data[j*r+k],tx.Z[N+j*r+k]);
    const enc=stage(tx.A,"B_encode","B",[...tx.F.map((x,i)=>["CX",x,tx.Z[i]]),...Q.f,...R,...payload,...adj(R),...Q.u]);
    const a=layout("A",true,true),GA=geometry(N,w,false),QA=materialize(a.A,a.flags,GA.ops.map(x=>x.c),measured),RA=route(a.data,r,GA,QA);
    const phase=Array.from({length:r*w},(_,i)=>["CZ",a.data[i],a.Z[N+i]]);
    const alice=stage(a.A,"A_phase_erase","A",[...QA.f,...RA,...phase,...adj(RA),...QA.u,...a.Z.map(x=>["H",x]),...a.Z.map((x,i)=>["M",x,i])]);
    const c=layout("B",false,correctionKind==="route"),mask=c.F.map((x,i)=>["ZC",x,i]);
    let corr,QC,swapsC=0;
    if(correctionKind==="prefix"){
      const PC=prefix(N,w);QC=materialize(c.A,c.flags,PC.edges.map(x=>x.c),measured);
      const diag=[];for(const e of PC.edges)for(let k=0;k<r;k++)correction(diag,QC.addr(e.c),c.data[e.i*r+k],N+e.j*r+k);
      corr=stage(c.A,"B_correct","B",[...mask,...QC.f,...diag,...QC.u,...c.F.map(x=>["H",x])]);
    }else if(correctionKind==="stream"){
      QC=streamCorrection(c,r,N,w,measured);
      corr=stage(c.A,"B_correct","B",[...mask,...QC.g,...c.F.map(x=>["H",x])]);
    }else{
      ck(correctionKind==="route","correction kind");
      const GC=geometry(N,w,true);QC=materialize(c.A,c.flags,[...GC.ops.map(x=>x.c),...GC.active],measured);
      const RC=route(c.data,r,GC,QC),diag=[];swapsC=GC.ops.length;
      for(let j=0;j<w;j++)for(let k=0;k<r;k++)correction(diag,QC.addr(GC.active[j]),c.data[j*r+k],N+j*r+k);
      corr=stage(c.A,"B_correct","B",[...mask,...QC.f,...RC,...diag,...adj(RC),...QC.u,...c.F.map(x=>["H",x])]);
    }
    return{r,N,w,measured,correctionKind,codeLen:l,g:String(M.cumulative(N,w)),den:String(pow(N)),prep,stages:[enc,alice,corr],logic:[Q,QA,QC].map(x=>({nodes:x.nodes,ands:x.andCount,measurements:x.measurements})),wordSwaps:[G.ops.length,GA.ops.length,swapsC]};
  }
  // Fair exact control: use the same exact 4T clean-target AND for the
  // direct frequency packet instead of CCG-10's 7T dirty-target CCX.
  function direct(r,N){
    const P=D.direct(r,N),s=P.stages[0],g=[],{q,F,code}=s.registers;
    for(let i=0;i<q.length;i++)g.push(...and4(q[i],F[Math.floor(i/r)],code[i]));
    return {...P,stages:[{...s,gates:g},...P.stages.slice(1)]};
  }
  // ASAP scheduling with local classical dependencies and shared magic
  // supply. Union-find skips already saturated magic issue slots.
  function count(s,contract={}){
    if(!s)return{total:0,T:0,depth:0,width:0,slotCycles:0,gates:{},localMeasurements:0};
    const ready=new Float64Array(s.width),classReady=new Map(),Tslots=new Map(),parent=new Map(),gs={};
    const factory=contract.factory??Infinity,tCycle=contract.tCycle??1,cCycle=contract.cCycle??1,mCycle=contract.mCycle??1,feedback=contract.feedback??0;
    ck((factory===Infinity||Number.isInteger(factory)&&factory>=1)&&[tCycle,cCycle,mCycle].every(x=>Number.isInteger(x)&&x>=1)&&Number.isInteger(feedback)&&feedback>=0,"schedule contract");
    function free(t){let x=t;const chain=[];while(parent.has(x)){chain.push(x);x=parent.get(x)}for(const y of chain)parent.set(y,x);return x}
    let finish=0,T=0,total=0,localMeasurements=0;
    for(const g of s.gates){
      const op=g[0],a=arity[op],ids=g.slice(1,a+1);
      ck(a&&ids.every(x=>Number.isInteger(x)&&0<=x&&x<s.width)&&new Set(ids).size===ids.length,"gate addressing");
      let t=Math.max(0,...ids.map(x=>ready[x]));
      if(op==="XL"||op==="CZL"){const m=g[a+1];ck(classReady.has(m),"feedback before measurement");t=Math.max(t,classReady.get(m))}
      const magic=op==="T"||op==="TD";
      if(magic){t=free(t);const k=(Tslots.get(t)||0)+1;Tslots.set(t,k);if(k>=factory)parent.set(t,free(t+1));T++}
      const duration=magic?tCycle:op==="M"||op==="ML"?mCycle:op==="XC"?cCycle+feedback:cCycle;
      for(const x of ids)ready[x]=t+duration;
      if(op==="ML"){ck(!classReady.has(g[2]),"duplicate local outcome");classReady.set(g[2],t+duration+feedback);localMeasurements++}
      finish=Math.max(finish,t+duration);gs[op]=(gs[op]||0)+1;total++;
    }
    let maxT=0;for(const n of Tslots.values())maxT=Math.max(n,maxT);
    return{total,T,depth:finish,width:s.width,slotCycles:s.width*finish,gates:gs,localMeasurements,Tlayers:Tslots.size,maxT};
  }
  function costs(P,contract={}){
    const a=count(P.prep.attempt,contract),z=count(P.prep.reset,contract),s=P.stages.map(x=>({party:x.party,name:x.name,...count(x,contract)}));
    return{a,z,s,liveDepth:s.reduce((a,b)=>a+b.depth,0),liveT:s.reduce((a,b)=>a+b.T,0),liveTotal:s.reduce((a,b)=>a+b.total,0),localMeasurements:s.reduce((a,b)=>a+b.localMeasurements,0),peakAlice:Math.max(...s.filter(x=>x.party==="A").map(x=>x.width)),peakBob:Math.max(...s.filter(x=>x.party==="B").map(x=>x.width)),liveSlotCycles:s.reduce((a,b)=>a+(b.width+(b.party==="A"?(P.r+1)*P.N:P.r*P.N))*b.depth,0)};
  }
  // The two algebraic properties are checked independently of the
  // gate-level statevector simulator, exhaustively on small masks.
  function evalNode(v,F,memo){if(typeof v==="boolean")return Number(v);if(v.op==="in")return one(F,v.i);if(memo.has(v))return memo.get(v);const a=evalNode(v.a,F,memo),b=v.b===undefined?0:evalNode(v.b,F,memo),z=v.op==="not"?a^1:v.op==="xor"?a^b:a&b;memo.set(v,z);return z}
  let seed=0x11cc4b01;function rng(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0}
  function random(n){let x=0n;for(let i=0;i<n;i+=32)x|=BigInt(rng())<<BigInt(i);return x&(pow(n)-1n)}
  function geometryTests(){
    let exhaustive=0,seeded=0,prefixChecks=0;
    for(let N=1;N<=10;N++)for(let w=1;w<=N;w++){
      const G=geometry(N,w,true),P=prefix(N,w);
      for(let F=0n;F<pow(N);F++){
        if(wt(F)>w)continue;visit(G,P,F,N,w);exhaustive++;
      }
    }
    for(const N of [13,16,17,32,64])for(const w of [1,Math.ceil(N/2),N-1,N]){
      const G=geometry(N,w,true),P=prefix(N,w);
      for(let i=0;i<32;i++){let F=random(N);while(wt(F)>w)F&=F-1n;visit(G,P,F,N,w);seeded++}
    }
    function visit(G,P,F,N,w){
      const m=new Map(),ids=Array.from({length:G.P},(_,i)=>i),active=Array.from({length:N},(_,i)=>i).filter(i=>one(F,i));
      for(const x of G.ops)if(evalNode(x.c,F,m))[ids[x.a],ids[x.b]]=[ids[x.b],ids[x.a]];
      ck(ids.slice(0,active.length).every((v,i)=>v===active[i]),"unstable active compaction");
      ck(G.active.every((v,i)=>evalNode(v,F,m)===Number(i<active.length)),"root active flags");
      const p=new Map(),edges=P.edges.filter(x=>evalNode(x.c,F,p));
      ck(edges.length===active.length&&edges.every((e,j)=>e.i===active[j]&&e.j===j),"prefix index");
      prefixChecks++;
    }
    return{exhaustive,seeded,prefixChecks};
  }
  // Complex sparse simulation. Local temporary-AND measurement branches
  // are tested at fixed outcomes, normalized only after checking probability
  // exactly 1/2 to tolerance. All remote packet outcomes are enumerated.
  const scale=(z,a,b=0)=>[z[0]*a-z[1]*b,z[0]*b+z[1]*a];
  const norm=s=>[...s.values()].reduce((a,[x,y])=>a+x*x+y*y,0);
  function gate(s,g,remote=0n,local=new Map()){
    const [op,x,y,z]=g,ns=new Map();
    const put=(k,v)=>{const a=ns.get(k)||[0,0];ns.set(k,[a[0]+v[0],a[1]+v[1]])};
    for(const [k,v] of s){
      if(op==="H"){put(k,scale(v,has(k,x)?-Math.SQRT1_2:Math.SQRT1_2));put(k^bit(x),scale(v,Math.SQRT1_2))}
      else if(op==="X"||op==="XL"&&local.get(y))put(k^bit(x),v);
      else if(op==="CX")put(has(k,x)?k^bit(y):k,v);
      else if(op==="T"||op==="TD")put(k,has(k,x)?scale(v,Math.SQRT1_2,op==="T"?Math.SQRT1_2:-Math.SQRT1_2):v);
      else if(op==="S"||op==="SD")put(k,has(k,x)?scale(v,0,op==="S"?1:-1):v);
      else if(["Z","ZC","CZ","CZC","CZL"].includes(op)){
        const neg=has(k,x)&&(op==="Z"||op==="ZC"&&one(remote,y)||op==="CZ"&&has(k,y)||op==="CZC"&&has(k,y)&&one(remote,z)||op==="CZL"&&has(k,y)&&local.get(z));
        put(k,neg?scale(v,-1):v);
      }else if(op==="XL")put(k,v);else throw Error("sim "+op);
    }
    for(const [k,v] of ns)if(Math.hypot(...v)<1e-14)ns.delete(k);
    return ns;
  }
  function distance(a,b){let d=0;for(const k of new Set([...a.keys(),...b.keys()])){const x=a.get(k)||[0,0],y=b.get(k)||[0,0];d=Math.max(d,Math.hypot(x[0]-y[0],x[1]-y[1]))}return d}
  function run(s,gs,remote,pattern,stats){
    const local=new Map();
    for(const g of gs){
      if(g[0]==="M")continue;
      if(g[0]==="ML"){
        const m=pattern===0?0:pattern===1?1:g[2]%2;
        const before=norm(s),p=new Map([...s].filter(([k])=>one(k,g[1])===m));const after=norm(p);
        stats.local++;stats.measureErr=Math.max(stats.measureErr,Math.abs(after-before/2));
        ck(Math.abs(after-before/2)<1e-10,"local outcome leaked");
        s=new Map([...p].map(([k,v])=>[k,scale(v,Math.SQRT2)]));local.set(g[2],m);
      }else s=gate(s,g,remote,local);
    }
    return s;
  }
  function gadgetTests(){
    let cases=0,maxError=0,measureErr=0;
    // arbitrary complex controls with an external reference bit. Basis
    // tests check the clean-target phase, not just its permutation.
    const a=new Map([[0n,[.5,0]],[1n,[0,.5]],[10n,[-.5,0]],[11n,[0,-.5]]]);
    for(let j=0n;j<4n;j++){
      const s=run(new Map([[j,[1,0]]]),and4(0,1,2),0n,0,{local:0,measureErr:0}),k=j===3n?7n:j;
      maxError=Math.max(maxError,distance(s,new Map([[k,[1,0]]])));cases++;
    }
    for(const pattern of [0,1,2]){
      const stats={local:0,measureErr:0},s=run(a,[...and4(0,1,2),["H",2],["ML",2,0],["CZL",0,1,0],["XL",2,0]],0n,pattern,stats);
      maxError=Math.max(maxError,distance(s,a));measureErr=Math.max(measureErr,stats.measureErr);cases++;
    }
    ck(maxError<1e-12&&measureErr<1e-12,"AND gadget");
    return{cases,maxError,measureErr};
  }
  function fullTest(r,N,w,measured,kind,pattern,fallback=false,override=null){
    const P=override??compile(r,N,w,measured,kind),l=P.codeLen,A=alloc(),p=A.a("p",r*N),q=A.a("q",r*N),F=A.a("F",N),code=A.a("code",l),ref=A.a("ref",2);
    const place=(v,ids)=>ids.reduce((s,x,i)=>s+(one(v,i)?bit(x):0n),0n);
    const extract=(v,ids)=>ids.reduce((s,x,i)=>s+(has(v,x)?bit(i):0n),0n);
    const cm=code.reduce((a,x)=>a|bit(x),0n),keep=[...p,...q,...F,...ref].reduce((a,x)=>a|bit(x),0n);
    const max=pow(r*N)-1n,terms=[[0n,0n,0n,[.5,0]],[max,max,0n,[0,-.5]],[1n,max,1n,[-.5,0]],[max,1n,2n,[0,.5]]],initial=new Map(),target=new Map();
    for(const [u,v,z,a] of terms){
      const k=place(u,p)|place(v,q)|place(z,ref);initial.set(k,a);let out=0n;
      for(let i=0;i<N;i++)if(wt((u&v)>>BigInt(r*i)&(pow(r)-1n))%2)out|=bit(i);
      target.set(k|place(out,F),a);
    }
    const stats={local:0,measureErr:0};
    function mapStage(s){
      const m=[];
      for(const [name,ids] of Object.entries(s.registers)){const x=A.reg[name]??A.a(s.name+"_"+name,ids.length);ck(x.length===ids.length,"shared width");ids.forEach((v,i)=>m[v]=x[i])}
      return s.gates.map(g=>[g[0],...g.slice(1,arity[g[0]]+1).map(x=>m[x]),...g.slice(arity[g[0]]+1)]);
    }
    // Independent ideal Fourier projection: CCG-10's identical preparation
    // was already tested. Here test the new live circuit on its exact input.
    const s0=new Map(),accepted=Array.from({length:2**N},(_,i)=>BigInt(i)).filter(x=>wt(x)<=w),masks=fallback?[0n]:accepted;
    for(const [k,v] of initial)for(const f of masks)s0.set(k|place(f,F),scale(v,1/Math.sqrt(masks.length)));
    let s=run(s0,mapStage(P.stages[0]),0n,pattern,stats);
    s=run(s,mapStage(P.stages[1]),0n,pattern,stats);
    const branches=new Map();
    for(const [k,v] of s){const m=extract(k,code),b=branches.get(m)||new Map();b.set(k&~cm,v);branches.set(m,b)}
    const cg=mapStage(P.stages[2]);
    let mass=0,garbage=0,fidelity=0,branchError=0;
    for(const [m,b] of branches){const z=run(b,cg,m,pattern,stats),n=norm(z);mass+=n;branchError=Math.max(branchError,Math.abs(n-2**(-l)));
      let re=0,im=0;for(const [k,v] of z){if(k&~keep)garbage+=v[0]**2+v[1]**2;const a=target.get(k);if(a){re+=v[0]*a[0]+v[1]*a[1];im+=v[1]*a[0]-v[0]*a[1]}}
      fidelity+=re*re+im*im;
    }
    const expected=masks.length/2**N;
    ck(branches.size===2**l&&Math.abs(mass-1)<1e-9&&garbage<1e-10&&branchError<1e-9&&Math.abs(fidelity-expected)<1e-9,"full channel");
    return{r,N,w,measured,kind,pattern,fallback,branches:branches.size,fidelity,expected,mass,garbage,branchError,...stats};
  }
  // Exact rational interval under the CCG-10 stipulated network model.
  const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
  const frac=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);ck(b>0n,"den");const g=gcd(a,b);return{a:a/g,b:b/g}};
  const add=(x,y)=>frac(x.a*y.b+y.a*x.b,x.b*y.b),sub=(x,y)=>frac(x.a*y.b-y.a*x.b,x.b*y.b),mul=(x,y)=>frac(x.a*y.a,x.b*y.b),floor=x=>x.a>=0n?x.a/x.b:-((-x.a+x.b-1n)/x.b);
  const parse=x=>frac(x.num,x.den),format=x=>({num:String(x.a),den:String(x.b),decimal:Number(x.a)/Number(x.b)});
  function frontier(P,Q,p,d,K,contract){
    const r=P.r,N=P.N,base=(2*r+1)*N,U=10000000000n;
    const model=(P,z,K)=>{
      const rt=D.retry(P,K),ideal=parse(rt.fidelity),cap=P.prep.deterministic?1:K,rcap=P.prep.deterministic?0:K,l=P.codeLen;
      const expect=add(mul(parse(rt.attempts),frac(z.a.depth)),mul(parse(rt.resets),frac(z.z.depth)));
      const worst=cap*z.a.depth+rcap*z.z.depth,q0=l?100:0,c0=l?100+l:0;
      const slot0=z.liveSlotCycles+(base+l)*q0+base*c0;
      const slot=slot0+(2*r*N+z.a.width)*cap*z.a.depth+(2*r*N+z.z.width)*rcap*z.z.depth;
      const slotOff=slot0+cap*z.a.slotCycles+rcap*z.z.slotCycles+(base+N)*3+N*1000;
      const instructions=z.liveTotal+cap*z.a.total+rcap*z.z.total,T=z.liveT+cap*z.a.T+rcap*z.z.T;
      const measure=x=>(x.gates.M||0)+(x.gates.ML||0);
      const M=z.s.reduce((a,x)=>a+measure(x),0)+cap*measure(z.a)+rcap*measure(z.z);
      const err=(s,ins)=>10n*BigInt(ins-T-M)+100n*BigInt(T+M)+1001n*BigInt(l)+BigInt(s);
      return{l,ideal,exp:add(frac(z.liveDepth+q0+c0),expect),worst:frac(z.liveDepth+q0+c0+worst),off:frac(z.liveDepth+q0+c0+3),err:err(slot,instructions),errOff:err(slotOff,instructions+3*N),slope:BigInt((base+l)*l)};
    };
    const A=model(P,p,K),B0=model(Q,d,1),saved=A.l<B0.l?B0.l-A.l:0;
    if(!saved)return[];
    const target=frac(99,100),out=[];
    for(const [mode,field,err] of [["onlineExpected","exp","err"],["onlineWorst","worst","err"],["offlineLive","off","errOff"]]){
      const delta=sub(A[field],B0[field]),cut=mul(delta,frac(1,saved)),lo0=floor(cut)+1n,lo=lo0>1n?lo0:1n;
      const top=M=>floor(mul(sub(mul(sub(M.ideal,target),frac(U)),frac(M[err])),frac(1,M.slope)));
      const hiA=top(A),hiB=top(B0),hi=hiA<hiB?hiA:hiB;
      const good=(M,q)=>sub(sub(M.ideal,target),frac(M[err]+M.slope*q,U)).a>=0n;
      for(const [M,h] of [[A,hiA],[B0,hiB]])if(h>=0n)ck(good(M,h)&&!good(M,h+1n),"error endpoint");
      const faster=q=>sub(mul(frac(saved),frac(q)),delta).a>0n;
      ck(faster(lo)&&(lo===1n||!faster(lo-1n)),"latency endpoint");
      out.push({mode,threshold:format(cut),minQ:String(lo),maxPacketQ:String(hiA),maxDirectQ:String(hiB),interval:lo<=hi?[String(lo),String(hi)]:null});
    }
    return out;
  }
  function runAll(){
    const gadgets=gadgetTests(),geometry=geometryTests(),channels=[];
    for(const [r,N,w] of [[1,2,1],[1,3,1],[2,2,1],[2,3,2]])for(const kind of ["prefix","route","stream"])for(const measured of [false,true])for(const pattern of measured?[0,1,2]:[0])channels.push(fullTest(r,N,w,measured,kind,pattern));
    for(const [r,N,w] of [[1,2,1],[2,3,2]])for(const kind of ["prefix","stream"])channels.push(fullTest(r,N,w,true,kind,2,true));
    const comparisons=[],network=[];
    for(const [r,N,w] of [[8,8,6],[8,16,13],[16,16,13],[16,32,24],[8,32,24],[8,64,42]]){
      const P=compile(r,N,w,true,"prefix"),streamP=compile(r,N,w,true,"stream"),routeP=compile(r,N,w,true,"route"),unitaryP=compile(r,N,w,false,"prefix"),Q=direct(r,N),old=D.compile(r,N,w,false,true);
      const c={factory:1000000,tCycle:1,cCycle:1,mCycle:1,feedback:0};
      comparisons.push({r,N,w,packet:P.codeLen,logic:P.logic,wordSwaps:P.wordSwaps,measured:costs(P,c),stream:costs(streamP,c),streamLogic:streamP.logic,routeCorrection:costs(routeP,c),unitary:costs(unitaryP,c),old:D.costs(old,c),direct:costs(Q,c)});
      for(const factory of [1,4,16,1000000]){
        const contract={factory,tCycle:1,cCycle:1,mCycle:5,feedback:3};
        const d=costs(Q,contract);
        // Matched comparison: the original CCG-10 packet is scheduled
        // under the same cap, against the same strengthened direct control.
        for(const [kind,candidate] of [["prefix",P],["stream",streamP],["bitonic10",old]]){
          const p=costs(candidate,contract),z=frontier(candidate,Q,p,d,2,contract);
          network.push({r,N,w,factory,kind,packet:candidate.codeLen,saved:r*N-candidate.codeLen,ideal:D.retry(candidate,2).fidelity,packetLive:p.liveDepth,directLive:d.liveDepth,packetT:p.liveT,directT:d.liveT,intervals:z});
        }
      }
    }
    return{status:"CCG11_COMPACTION_PASS",gadgets,geometry,channels,comparisons,network};
  }
  function emit(r,N,w,kind="prefix"){return compile(r,N,w,true,kind)}
  return{runAll,emit,compile,direct,costs,geometryTests,gadgetTests,fullTest,frontier,helpers:{alloc,logic,geometry,topology,materialize,stage,adj,rtof,and4,copyAnd,correction,run,distance}};
}
const B=require("./compiler08.js")(),C=require("./compiler09.js")(B),D=require("./compiler10.js")(B,C),api=CCG11(B,D);
if(require.main===module){const a=process.argv.slice(2),v=a[0]==="--emit"?api.emit(...a.slice(1,4).map(Number),a[4]||"prefix"):api.runAll();console.log(JSON.stringify(v,(_,x)=>typeof x==="bigint"?String(x):x,2));}
module.exports=CCG11;
