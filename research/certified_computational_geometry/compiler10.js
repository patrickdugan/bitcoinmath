"use strict";
// CCG-10: exact Clifford+T mask preparation, fused correction, and charged link scheduling.
function CCG10(B,C){
  const check=(x,m)=>{if(!x)throw Error(m)};
  const pow=n=>1n<<BigInt(n),one=(x,i)=>Number(x>>BigInt(i)&1n),width=x=>x<=1n?0:(x-1n).toString(2).length;
  const arity={X:1,H:1,Z:1,T:1,TD:1,M:1,XC:1,ZC:1,CX:2,CZ:2,CZC:2,CCX:3};
  const alloc=()=>{let n=0;const reg={};return{reg,a(name,k){check(!Object.hasOwn(reg,name)&&k>=0,"register");const x=Array.from({length:k},(_,i)=>n+i);n+=k;reg[name]=x;return x},width:()=>n}};
  function inverse(gs){return [...gs].reverse().map(g=>g[0]==="T"?["TD",g[1]]:g[0]==="TD"?["T",g[1]]:g)}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b)}
  function list(s){const g=[];for(const f of s.steps)f(x=>g.push(x));return g}
  function toffoli(a,b,t,relative=false){
    if(relative)return [["H",t],["T",t],["CX",b,t],["TD",t],["CX",a,t],["T",t],["CX",b,t],["TD",t],["H",t]];
    return [["H",t],["CX",b,t],["TD",t],["CX",a,t],["T",t],["CX",b,t],["TD",t],["CX",a,t],["T",t],["T",b],["CX",a,b],["T",a],["TD",b],["CX",a,b],["H",t]];
  }
  function expand(gs,relative=false){const z=[];for(const g of gs){if(g[0]==="CCX")z.push(...toffoli(g[1],g[2],g[3],relative));else {check(arity[g[0]],"non-discrete gate "+g[0]);z.push(g)}}return z}
  function exactRoute(forward,middle,relative){const a=expand(forward,relative);return [...a,...expand(middle),...inverse(a)]}
  function node(A,name,party,gates){return{name,party,width:A.width(),registers:A.reg,gates}}
  function stageOf(s,gates){return{name:s.name,party:s.party,width:s.A.width(),registers:s.A.reg,gates}}
  function remapWithout(s,gates,name){
    const reg={},drop=new Set(s.A.reg[name]),m=new Map();let n=0;
    for(const [k,ids] of Object.entries(s.A.reg)){if(k===name)continue;reg[k]=ids.map(i=>{check(!drop.has(i),"register overlap");m.set(i,n);return n++})}
    return{name:s.name,party:s.party,width:n,registers:reg,gates:gates.map(g=>[g[0],...g.slice(1,arity[g[0]]+1).map(x=>{check(m.has(x),"dropped live wire");return m.get(x)}),...g.slice(arity[g[0]]+1)])};
  }
  function splitEncode(s,N,r,w){
    const gs=list(s),reg=s.A.reg,code=reg.code,mask=gs.slice(0,N),payload=[],forward=[];
    check(mask.every((g,i)=>same(g,["CX",reg.F[i],code[i]])),"mask header");
    let pos=N;
    while(pos<gs.length&&!code.includes(gs[pos].at(-1)))forward.push(gs[pos++]);
    for(let i=0;i<r*w;i++){const g=gs[pos++];check(g&&g[0]==="CCX"&&g[3]===code[N+i],"payload");payload.push(g)}
    check(same(gs.slice(pos),[...forward].reverse()),"encoder route inverse");
    return{mask,forward,payload};
  }
  function splitAlice(s,r,w){
    const gs=list(s);let pos=gs.findIndex(g=>g[0]==="CZ");check(pos>=0,"Alice phase start");
    const forward=gs.slice(0,pos),phase=gs.slice(pos,pos+r*w);check(phase.every(g=>g[0]==="CZ"),"Alice phase");
    pos+=r*w;
    check(same(gs.slice(pos,pos+forward.length),[...forward].reverse()),"Alice inverse");
    const tail=gs.slice(pos+forward.length);check(tail.every(g=>["H","M"].includes(g[0])),"Alice tail");
    return{forward,phase,tail};
  }
  function countPrep(N,w,relative=true){
    const A=alloc(),F=A.a("F",N),accept=A.a("accept",1)[0];
    const H=F.map(x=>["H",x]);
    if(w===0||w===N)return{attempt:node(A,"prepare","B",w?H:[]),reset:node(A,"reset","B",[]),deterministic:true};
    const g=[],emit=x=>g.push(x);let serial=0;
    // Compute and uncompute the carry bank in each out-of-place tree adder.
    function sumNode(a,b){
      const n=a.n+b.n,l=width(BigInt(n+1)),s=A.a("sum"+serial,l),c=A.a("carry"+serial,l-1);serial++;
      const carry=[];
      for(let i=0;i<l-1;i++){
        const bits=[a.x[i],b.x[i],c[i-1]].filter(v=>v!==undefined);
        for(let j=0;j<bits.length;j++)for(let k=j+1;k<bits.length;k++)carry.push(["CCX",bits[j],bits[k],c[i]]);
      }
      g.push(...carry);
      for(let i=0;i<l;i++)for(const x of [a.x[i],b.x[i],c[i-1]])if(x!==undefined)emit(["CX",x,s[i]]);
      g.push(...[...carry].reverse());
      return{n,x:s};
    }
    let roots=F.map(x=>({n:1,x:[x]}));
    while(roots.length>1){const next=[];for(let i=0;i<roots.length;i+=2)next.push(i+1<roots.length?sumNode(roots[i],roots[i+1]):roots[i]);roots=next}
    const R=roots[0].x,n=R.length,C0=pow(n)-BigInt(w+1),c=A.a("compareCarry",n);
    const cmp=[];
    for(let i=0;i<n;i++){
      const b=one(C0,i);
      if(b)cmp.push(["CX",R[i],c[i]]);
      if(i){if(b)cmp.push(["CX",c[i-1],c[i]]);cmp.push(["CCX",R[i],c[i-1],c[i]])}
    }
    // Compute tree nodes using exact adders. Relative-phase substitutions
    // in internal carry compute/uncompute pairs would require pairing their
    // adjoints too. Instead use exact CCX in tree and compare, or replace
    // the entire tree+compare prefix by a monomial relative-phase version.
    // Its total adjoint cancels every phase regardless of internal phases.
    const compute=expand([...g,...cmp],relative);
    const measure=[...H,...compute,["X",accept],["CX",c[n-1],accept],...inverse(compute),["M",accept,0],["XC",accept,0]];
    const reset=[...F.map((x,i)=>["M",x,i]),...F.map((x,i)=>["XC",x,i])];
    const attempt=node(A,"prepare_attempt","B",measure);
    // Only F is retained by the reset stage; released tree slots remain
    // reserved for simplicity, an explicit conservative allocation.
    return{attempt,reset:node(A,"prepare_failure_reset","B",reset),deterministic:false,boolean:{A,g:[...g,...cmp,["X",accept],["CX",c[n-1],accept],...[...g,...cmp].reverse()]},nodes:serial};
  }
  function compile(r,N,w,fan=false,relative=true){
    const M=B.model(r,N,w),S=C.make(M,fan,true),[_,tx,act,corr]=S.stages,ell=S.codeLen;
    const prep=countPrep(N,w,relative);
    if(!w){
      return{r,N,w,fan,relative,codeLen:0,g:M.cumulative(N,w).toString(),den:pow(N).toString(),prep,stages:[stageOf(tx,expand(list(tx))),stageOf(act,expand(list(act))),stageOf(corr,expand(list(corr)))]};
    }
    const E=splitEncode(tx,N,r,w),D=splitAlice(act,r,w);
    const enc=stageOf(tx,[...E.mask,...exactRoute(E.forward,E.payload,relative)]);
    const alice=stageOf(act,[...exactRoute(D.forward,D.phase,relative),...D.tail]);
    // CCG-09 correction regenerated the entire packet and reversed it.
    // Fuse correction into the sorted data: m_mask dot F plus phase on
    // selected q words, without ever allocating the regenerated packet.
    const F=tx.A.reg.F;
    const diag=E.payload.map((g,i)=>["CZC",g[1],g[2],N+i]);
    const corrected=[...F.map((x,i)=>["ZC",x,i]),...exactRoute(E.forward,diag,relative),...F.map(x=>["H",x])];
    const fused=remapWithout({...tx,name:"B_correct"},corrected,"code");
    return{r,N,w,fan,relative,codeLen:ell,g:M.cumulative(N,w).toString(),den:pow(N).toString(),prep,stages:[enc,alice,fused]};
  }
  function direct(r,N){
    const M=B.model(r,N,N),s=B.direct(M),A=alloc(),F=A.a("F",N);
    return{r,N,w:N,codeLen:r*N,g:pow(N).toString(),den:pow(N).toString(),prep:{attempt:node(A,"prepare","B",F.map(x=>["H",x])),reset:null,deterministic:true},stages:s.slice(1).map(x=>stageOf(x,expand(list(x))))};
  }
  function count(s,contract={}){
    if(!s)return{total:0,T:0,depth:0,Tlayers:0,maxT:0,width:0,slotCycles:0,gates:{}};
    const ready=new Float64Array(s.width),Tslots=new Map(),gs={};
    const factory=contract.factory??Infinity,tCycle=contract.tCycle??1,cCycle=contract.cCycle??1,mCycle=contract.mCycle??1,feedback=contract.feedback??0;
    check((factory===Infinity||Number.isInteger(factory)&&factory>=1)&&[tCycle,cCycle,mCycle].every(x=>Number.isInteger(x)&&x>=1)&&Number.isInteger(feedback)&&feedback>=0,"invalid schedule contract");
    let finish=0,T=0,total=0;
    // Every instruction occupies each touched wire for its duration.
    // T starts consume one supplied magic state per factory per cycle.
    // States are assumed available at the chosen issue slots (no warmup).
    for(const g of s.gates){
      const op=g[0],a=arity[op],ids=g.slice(1,a+1);
      check(a&&ids.every(x=>Number.isInteger(x)&&0<=x&&x<s.width)&&new Set(ids).size===a,"gate addresses");
      let t=Math.max(0,...ids.map(x=>ready[x]));
      const magic=op==="T"||op==="TD";
      if(magic){while((Tslots.get(t)||0)>=factory)t++;Tslots.set(t,(Tslots.get(t)||0)+1);T++}
      const d=magic?tCycle:op==="M"?mCycle:op==="XC"?cCycle+feedback:cCycle;
      for(const x of ids)ready[x]=t+d;
      finish=Math.max(finish,t+d);gs[op]=(gs[op]||0)+1;total++;
    }
    let maxT=0;for(const x of Tslots.values())maxT=Math.max(maxT,x);
    return{total,T,depth:finish,Tlayers:Tslots.size,maxT,width:s.width,slotCycles:s.width*finish,gates:gs};
  }
  function costs(P,contract={}){
    const a=count(P.prep.attempt,contract),z=count(P.prep.reset,contract),s=P.stages.map(x=>({name:x.name,party:x.party,...count(x,contract)}));
    return{a,z,s,liveDepth:s.reduce((x,y)=>x+y.depth,0),liveT:s.reduce((x,y)=>x+y.T,0),liveTotal:s.reduce((x,y)=>x+y.total,0),peakAlice:Math.max(...s.filter(x=>x.party==="A").map(x=>x.width)),peakBob:Math.max(a.width,...s.filter(x=>x.party==="B").map(x=>x.width)),liveSlotCycles:s.reduce((x,y)=>x+(y.width+(y.party==="A"?(P.r+1)*P.N:P.r*P.N))*y.depth,0)};
  }
  const reduce=(a,b)=>{const gcd=(x,y)=>y===0n?x:gcd(y,x%y);const g=gcd(a,b);return{num:String(a/g),den:String(b/g),decimal:Number(a/g)/Number(b/g)}};
  function retry(P,K){
    check(Number.isInteger(K)&&K>=1,"positive retry cap");
    const a=BigInt(P.g),d=BigInt(P.den);
    if(P.prep.deterministic)return{K,fidelity:reduce(a,d),fail:reduce(0n,1n),attempts:reduce(1n,1n),resets:reduce(0n,1n)};
    const f=d-a,den=d**BigInt(K),fail=f**BigInt(K),ok=den-fail;
    // If no preparation was accepted, reset F to |0^N> and use the
    // same fixed packet, which is zero. The fallback fidelity is 1/d.
    // Since the herald is independent of the inputs, the mixture is exact.
    const fidelity=reduce(ok*a+fail,d*den);
    let attemptsNum=0n,resetNum=0n;
    for(let i=0;i<K;i++){attemptsNum+=f**BigInt(i)*d**BigInt(K-i);resetNum+=f**BigInt(i+1)*d**BigInt(K-i-1)}
    return{K,fidelity,fail:reduce(fail,den),attempts:reduce(attemptsNum,den),resets:reduce(resetNum,den)};
  }
  function resource(r,N,w,K,contract){
    const P=compile(r,N,w,false,true),exact=direct(r,N),z=costs(P,contract),b=costs(exact,contract),rt=retry(P,K);
    const save=r*N-P.codeLen;
    const expectedPrepDepth=rt.attempts.decimal*z.a.depth+rt.resets.decimal*z.z.depth;
    const expectedT=z.liveT+rt.attempts.decimal*z.a.T+rt.resets.decimal*z.z.T;
    const expectedTotal=z.liveTotal+rt.attempts.decimal*z.a.total+rt.resets.decimal*z.z.total;
    const worstDepth=z.liveDepth+(P.prep.deterministic?z.a.depth:K*(z.a.depth+z.z.depth));
    // All times use declared logical cycles. Offline preparation and
    // the common 3-layer SWAP into the blank output cancel from the
    // latency difference; networkCharge accounts for that SWAP explicitly.
    const onlineDelta=z.liveDepth-b.liveDepth;
    const expectedDelta=onlineDelta+expectedPrepDepth-b.a.depth;
    const worstDelta=worstDepth-b.liveDepth-b.a.depth;
    return{r,N,w,K,packet:P.codeLen,saved:save,contract,retry:rt,packetResources:z,directResources:b,expectedPrepDepth,expectedT,expectedTotal,worstDepth,breakEven:save>0?{offline:onlineDelta/save,onlineExpected:expectedDelta/save,onlineWorst:worstDelta/save}:null};
  }
  // A concrete, conservative serialized-link contract. No physical
  // technology or error-rate estimate is implied by these parameters.
  function networkCharge(P,z,K,contract,link){
    const {r,N,codeLen:l}=P,rt=retry(P,K),base=(2*r+1)*N,c=contract.cCycle??1;
    const qtime=l?link.qStartup+l*link.qPer:0,ctime=l?link.cStartup+l*link.cPer:0;
    const a=rt.attempts.decimal,b=rt.resets.decimal,cap=P.prep.deterministic?1:K,rcap=P.prep.deterministic?0:K;
    const prepExpected=a*z.a.depth+b*z.z.depth,prepWorst=cap*z.a.depth+rcap*z.z.depth;
    // Reserve the entire packet while the serial quantum link transfers it.
    const linkSlots=(base+l)*qtime+base*ctime;
    // Offline preparation uses an independent bank of N Fourier qubits.
    // One 3-CX-layer parallel SWAP bank transfers it to the supplied blank output.
    const swapDepth=3*c,swapSlots=(base+N)*swapDepth;
    const worstLocalInstructions=z.liveTotal+cap*z.a.total+rcap*z.z.total;
    const worstT=z.liveT+cap*z.a.T+rcap*z.z.T;
    const measurementCount=(z.s.reduce((n,s)=>n+(s.gates.M||0),0)+cap*(z.a.gates.M||0)+rcap*(z.z.gates.M||0));
    const onlineSlots=z.liveSlotCycles+linkSlots+(2*r*N+z.a.width)*cap*z.a.depth+(2*r*N+z.z.width)*rcap*z.z.depth;
    const offlineSlots=z.liveSlotCycles+linkSlots+z.a.slotCycles*cap+z.z.slotCycles*rcap+swapSlots+N*link.bufferWait;
    const offlineInstructions=worstLocalInstructions+3*N;
    // An additive trace-distance error budget, if the supplied per-location
    // bounds and per-reserved-slot-cycle idle bounds really hold. Count
    // every non-T, non-measurement local instruction as a Clifford location.
    const bound=(ins,slots)=>Math.min(1,(ins-worstT-measurementCount)*link.pC+worstT*link.pT+measurementCount*link.pM+l*(link.pQ+link.pBit)+slots*link.pMem);
    return{packet:l,idealFidelity:rt.fidelity,prepExpected,prepWorst,linkCycles:qtime+ctime,onlineExpected:z.liveDepth+qtime+ctime+prepExpected,onlineWorst:z.liveDepth+qtime+ctime+prepWorst,offlineLive:z.liveDepth+qtime+ctime+swapDepth,onlineWorstSlots:onlineSlots,offlineWorstSlots:offlineSlots,onlinePeakBob:Math.max(z.peakBob,r*N+z.a.width),offlinePeakBob:Math.max(z.peakBob,(r+2)*N),peakAlice:z.peakAlice,worstT,worstLocalInstructions,measurementCount,onlineErrorBound:bound(worstLocalInstructions,onlineSlots),offlineErrorBound:bound(offlineInstructions,offlineSlots),onlineFidelityFloor:Math.max(0,rt.fidelity.decimal-bound(worstLocalInstructions,onlineSlots)),offlineFidelityFloor:Math.max(0,rt.fidelity.decimal-bound(offlineInstructions,offlineSlots))};
  }
  function networkScenarios(){
    const out=[],contract={name:"fourFactory",factory:4,tCycle:1,cCycle:1,mCycle:5,feedback:3};
    for(const [r,N,w] of [[8,16,13],[16,32,24],[8,64,42]]){
      const P=compile(r,N,w,false,true),D=direct(r,N),p=costs(P,contract),d=costs(D,contract);
      for(const qPer of [20,300,1000]){
        const link={qPer,cPer:1,qStartup:100,cStartup:100,bufferWait:1000,pC:1e-9,pT:1e-8,pM:1e-8,pQ:1e-7,pBit:1e-10,pMem:1e-10};
        const packet=networkCharge(P,p,2,contract,link),direct=networkCharge(D,d,1,contract,link);
        out.push({r,N,w,contract,link,packet,direct,onlineExpectedAdvantage:direct.onlineExpected-packet.onlineExpected,offlineLiveAdvantage:direct.offlineLive-packet.offlineLive});
      }
    }
    return out;
  }
  // Fully parallel local blocks, but a single shared factory budget
  // at each laboratory. Concatenate the corresponding disjoint gate
  // lists into a single schedule per stage; do not give every block
  // its own uncharged factory supply.
  function joinStages(stages,name,party){
    const reg={},gates=[];let n=0,moffset=0;
    for(let j=0;j<stages.length;j++){
      const s=stages[j],o=n;
      for(const [k,a] of Object.entries(s.registers))reg[j+"_"+k]=a.map(x=>x+o);
      // Measurement and classical correction indices are block-local.
      // Only the resource scheduler uses the joined IR.
      for(const g of s.gates){const k=arity[g[0]];gates.push([g[0],...g.slice(1,k+1).map(x=>x+o),...g.slice(k+1)])}
      n+=s.width;moffset++;
    }
    return{name,party,width:n,registers:reg,gates};
  }
  function batchScenarios(){
    const out=[];
    // CCG-09's equal-block r=16,N=128 communication-optimal plan
    // at target .99 (two w=23 and two w=24). Here increase retries
    // or w as needed and charge a *shared* factory cap.
    for(const factory of [1000000,4,1]){
      const contract={factory,tCycle:1,cCycle:1,mCycle:5,feedback:3};
      for(const ws of [[23,23,24,24],[24,24,24,24]]){
        const r=16,N=32,K=2,P=ws.map(w=>compile(r,N,w,false,true)),D=direct(r,N*ws.length);
        const stages=P[0].stages.map((s,i)=>joinStages(P.map(p=>p.stages[i]),s.name,s.party));
        const a=count(joinStages(P.map(p=>p.prep.attempt),"batch_prepare","B"),contract),reset=count(joinStages(P.map(p=>p.prep.reset),"batch_reset","B"),contract),c=stages.map(s=>count(s,contract));
        const dl=costs(D,contract);
        let fn=1n,fd=1n;
        for(const p of P){const f=retry(p,K).fidelity;fn*=BigInt(f.num);fd*=BigInt(f.den)}
        const fidelity=reduce(fn,fd),l=P.reduce((n,p)=>n+p.codeLen,0),saved=r*N*ws.length-l;
        // A synchronous K-round reservation, all accepted blocks idle in
        // subsequent rounds. Worst-case prep includes reset after each round.
        const prepWorst=K*(a.depth+reset.depth),live=c.reduce((n,x)=>n+x.depth,0),T=c.reduce((n,x)=>n+x.T,0);
        const directLive=dl.liveDepth,directPrep=dl.a.depth;
        out.push({r,N: N*ws.length,ws,K,contract,packet:l,saved,fidelity,targetPassed:fn*100n>=fd*99n,prepWorst,live,liveT:T,prepTWorst:K*(a.T+reset.T),directLive,directT:dl.liveT,peakAlice:c[1].width,peakBob:Math.max(a.width,...c.filter((_,i)=>i!==1).map(s=>s.width)),offlineBreakEven:(live-directLive)/saved,onlineWorstBreakEven:(live+prepWorst-directLive-directPrep)/saved});
      }
    }
    return out;
  }
  function endpointTests(){
    let cases=0;
    for(const N of [1,2,4])for(const w of [0,N])for(const K of [1,3]){
      const P=compile(2,N,w),q=retry(P,K);
      check(q.fail.num==="0"&&q.attempts.num==="1"&&q.attempts.den==="1"&&q.resets.num==="0","deterministic endpoint retry");
      check(Math.abs(q.fidelity.decimal-Number(P.g)/Number(P.den))<1e-15,"endpoint fidelity");
      cases++;
    }
    return cases;
  }
  function basis(a,gs){
    for(const [op,x,y,z] of gs){
      if(op==="X")a[x]^=1;else if(op==="CX")a[y]^=a[x];else if(op==="CCX")a[z]^=a[x]&a[y];else throw Error("basis op "+op);
    }
  }
  function wt(x){let t=0;while(x){t++;x&=x-1n}return t}
  function predicateTests(){
    let words=0,invalid=0;
    for(let N=2;N<=8;N++)for(let w=1;w<N;w++){
      const P=countPrep(N,w,true).boolean,{A,g}=P;
      for(let x=0n;x<pow(N);x++){
        const a=new Uint8Array(A.width());
        A.reg.F.forEach((j,i)=>a[j]=one(x,i));basis(a,g);
        check(A.reg.F.every((j,i)=>a[j]===one(x,i))&&a[A.reg.accept[0]]===Number(wt(x)<=w),"predicate value");
        for(const [name,ids] of Object.entries(A.reg))if(!["F","accept"].includes(name))check(ids.every(j=>a[j]===0),"predicate garbage");
        words++;if(wt(x)>w)invalid++;
      }
    }
    return{words,invalid};
  }
  // Small complex sparse statevector. Exact gate identities are proved
  // algebraically in the report; this simulator uses double precision.
  const bit=i=>1n<<BigInt(i),has=(x,i)=>Boolean(x&bit(i));
  const scale=(z,a,b=0)=>[z[0]*a-z[1]*b,z[0]*b+z[1]*a];
  function norm(s){let n=0;for(const [a,b] of s.values())n+=a*a+b*b;return n}
  function unitary(s,gs,classic=0n){
    for(const g of gs){
      const [op,x,y,z]=g,ns=new Map();
      const put=(k,v)=>{const a=ns.get(k)||[0,0];ns.set(k,[a[0]+v[0],a[1]+v[1]])};
      if(op==="M")throw Error("measure within unitary");
      for(const [k,v] of s){
        if(op==="H"){put(k,scale(v,has(k,x)?-Math.SQRT1_2:Math.SQRT1_2));put(k^bit(x),scale(v,Math.SQRT1_2))}
        else if(op==="X"||(op==="XC"&&one(classic,y)))put(k^bit(x),v);
        else if(op==="CX")put(has(k,x)?k^bit(y):k,v);
        else if(op==="CCX")put(has(k,x)&&has(k,y)?k^bit(z):k,v);
        else if(op==="T"||op==="TD")put(k,has(k,x)?scale(v,Math.SQRT1_2,op==="T"?Math.SQRT1_2:-Math.SQRT1_2):v);
        else if(op==="Z"||op==="ZC"||op==="CZ"||op==="CZC"){
          const neg=has(k,x)&&(op==="Z"||op==="ZC"&&one(classic,y)||op==="CZ"&&has(k,y)||op==="CZC"&&has(k,y)&&one(classic,z));
          put(k,neg?scale(v,-1):v);
        }else if(op==="XC")put(k,v);
        else throw Error("sim op "+op);
      }
      for(const [k,v] of ns)if(Math.hypot(...v)<1e-14)ns.delete(k);
      s=ns;
    }
    return s;
  }
  function gateTests(){
    let cases=0,max=0;
    for(const rel of [false,true]){
      const g=toffoli(0,1,2,rel);
      for(let i=0n;i<8n;i++){
        const s=unitary(new Map([[i,[1,0]]]),g),j=(i&3n)===3n?i^4n:i;
        check(s.size===1&&s.has(j),"Toffoli support");
        const a=s.get(j);max=Math.max(max,Math.abs(Math.hypot(...a)-1));if(!rel)check(Math.hypot(a[0]-1,a[1])<1e-12,"exact phase");
        const back=unitary(s,inverse(g));check(back.size===1&&back.has(i)&&Math.hypot(back.get(i)[0]-1,back.get(i)[1])<1e-12,"inverse");
        cases++;
      }
    }
    return{cases,max};
  }
  function projectionTests(){
    const tests=[];
    for(let N=2;N<=6;N++)for(let w=1;w<N;w++)for(const rel of [false,true]){
      const {attempt}=countPrep(N,w,rel),F=attempt.registers.F,A=attempt.registers.accept[0],end=attempt.gates.findIndex(g=>g[0]==="M");
      const s=unitary(new Map([[0n,[1,0]]]),attempt.gates.slice(0,end));
      let accept=0,reject=0,maxError=0;
      for(const [k,v] of s){
        const x=F.reduce((a,j,i)=>a+(has(k,j)?bit(i):0n),0n),p=has(k,A),mask=F.reduce((a,j)=>a|bit(j),bit(A));
        check((k&~mask)===0n&&p===(wt(x)<=w),"coherent predicate");
        maxError=Math.max(maxError,Math.hypot(v[0]-2**(-N/2),v[1]));
        if(p)accept+=v[0]**2+v[1]**2;else reject+=v[0]**2+v[1]**2;
      }
      const target=Number(B.model(1,N,w).cumulative(N,w))/2**N;
      check(s.size===2**N&&Math.abs(accept-target)<1e-10&&Math.abs(reject+accept-1)<1e-10&&maxError<1e-10,"projection amplitudes");
      tests.push({N,w,relative:rel,accept,reject,maxError});
    }
    return tests;
  }
  function fullTest(r,N,w,relative,fallback=false){
    const P=compile(r,N,w,false,relative),{codeLen:l}=P;
    const A=alloc(),p=A.a("p",r*N),q=A.a("q",r*N),F=A.a("F",N),code=A.a("code",l),ref=A.a("ref",2);
    const put=(v,ids)=>ids.reduce((a,j,i)=>a+(one(v,i)?bit(j):0n),0n);
    const pick=(x,ids)=>ids.reduce((a,j,i)=>a+(has(x,j)?bit(i):0n),0n);
    const cm=code.reduce((a,j)=>a|bit(j),0n),keep=[...p,...q,...F,...ref].reduce((a,j)=>a|bit(j),0n);
    const max=pow(r*N)-1n,terms=[[0n,0n,0n,.5],[max,max,0n,-.5],[1n,max,1n,.5],[max,1n,2n,.5]];
    const initial=new Map(),target=new Map();
    for(const [a,b,c,v] of terms){
      const k=put(a,p)|put(b,q)|put(c,ref);check(!initial.has(k),"duplicate input");
      initial.set(k,[v,0]);let out=0n;
      for(let i=0;i<N;i++)if(wt((a&b)>>BigInt(i*r)&(pow(r)-1n))%2)out|=bit(i);
      target.set(k|put(out,F),[v,0]);
    }
    function mapStage(s){
      const map=[];
      for(const [name,ids] of Object.entries(s.registers)){
        const js=A.reg[name]??A.a(s.name+"_"+name,ids.length);
        check(js.length===ids.length,"stage register mismatch");ids.forEach((x,i)=>map[x]=js[i]);
      }
      return s.gates.map(g=>[g[0],...g.slice(1,arity[g[0]]+1).map(x=>map[x]),...g.slice(arity[g[0]]+1)]);
    }
    const pa=mapStage(P.prep.attempt),meas=pa.findIndex(g=>g[0]==="M");
    let s=fallback?initial:unitary(initial,meas<0?pa:pa.slice(0,meas));
    if(meas>=0&&!fallback){
      const a=pa[meas][1],selected=new Map();
      for(const [k,v] of s)if(has(k,a))selected.set(k^bit(a),v);
      const n=norm(selected);check(Math.abs(n-Number(P.g)/Number(P.den))<1e-10,"joint prep success");
      s=new Map([...selected].map(([k,v])=>[k,scale(v,1/Math.sqrt(n))]));
    }
    const [eg,ag,cg]=P.stages.map(mapStage);
    s=unitary(s,eg);s=unitary(s,ag.filter(g=>g[0]!=="M"));
    const branches=new Map();
    for(const [k,v] of s){const m=pick(k,code),z=branches.get(m)||new Map();z.set(k&~cm,v);branches.set(m,z)}
    let fidelity=0,mass=0,garbage=0,branchError=0;
    for(const [m,a] of branches){
      const z=unitary(a,cg,m),n=norm(z);mass+=n;branchError=Math.max(branchError,Math.abs(n-2**(-l)));
      let re=0,im=0;
      for(const [k,v] of z){if(k&~keep)garbage+=v[0]**2+v[1]**2;const b=target.get(k);if(b){re+=v[0]*b[0]+v[1]*b[1];im+=v[1]*b[0]-v[0]*b[1]}}
      fidelity+=re*re+im*im;
    }
    check(branches.size===2**l&&Math.abs(fidelity-(fallback?1/Number(P.den):Number(P.g)/Number(P.den)))<1e-9&&Math.abs(mass-1)<1e-9&&garbage<1e-10&&branchError<1e-9,"discrete coherent channel");
    return{r,N,w,relative,fallback,branches:branches.size,fidelity,mass,garbage,branchError};
  }
  function runAll(){
    const gates=gateTests(),predicate=predicateTests(),projections=projectionTests();
    const channels=[];
    for(const [r,N,w] of [[1,2,1],[1,3,1],[2,2,1],[2,3,1]])for(const rel of [false,true])for(const fallback of [false,true])channels.push(fullTest(r,N,w,rel,fallback));
    const comparisons=[];
    for(const [r,N,w] of [[8,8,6],[8,16,13],[16,16,13],[16,32,24],[8,32,24],[8,64,42]]){
      const old=C.resource(r,N,w,false,true),P=compile(r,N,w,false,true),ex=compile(r,N,w,false,false);
      comparisons.push({r,N,w,packet:P.codeLen,oldLogical:old,relative:costs(P),exact:costs(ex),direct:costs(direct(r,N))});
    }
    const scenarios=[];
    const contracts=[{name:"unitUnlimited",factory:1000000,tCycle:1,cCycle:1,mCycle:1,feedback:0},{name:"fourFactory",factory:4,tCycle:1,cCycle:1,mCycle:5,feedback:3},{name:"oneFactory",factory:1,tCycle:1,cCycle:1,mCycle:5,feedback:3}];
    for(const contract of contracts)for(const [r,N,w] of [[8,16,13],[16,32,24],[8,64,42]])for(const K of [1,2,3])scenarios.push(resource(r,N,w,K,contract));
    return{status:"CCG10_DISCRETE_PASS",gates,predicate,projections,channels,endpointTests:endpointTests(),comparisons,scenarios,network:networkScenarios(),batches:batchScenarios()};
  }
  function emit(r,N,w,fan=false,relative=true){const P=compile(r,N,w,fan,relative);delete P.prep.boolean;return P}
  return{runAll,emit,compile,direct,costs,retry,resource,gateTests,predicateTests,projectionTests,fullTest};
}
const api=CCG10(require("./compiler08.js")(),require("./compiler09.js")(require("./compiler08.js")()));
if(require.main===module){const args=process.argv.slice(2);const result=args[0]==="--emit"?api.emit(...args.slice(1,4).map(Number),false,args[4]!=="exact"):api.runAll();console.log(JSON.stringify(result,(_,v)=>typeof v==="bigint"?String(v):v,2));}
module.exports=CCG10;
