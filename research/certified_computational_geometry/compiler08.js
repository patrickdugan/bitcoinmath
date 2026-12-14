"use strict";
// CCG-08: executable gate-level IR compiler and sparse real statevector test.
function CCG08(){
  const check=(c,m)=>{if(!c)throw Error(m)};
  const log=x=>x<=1n?0:(x-1n).toString(2).length;
  const pow=n=>1n<<BigInt(n);
  const one=(x,i)=>Number((x>>BigInt(i))&1n);
  const rev=(a,f)=>{for(let i=a.length-1;i>=0;i--)f(a[i])};
  const run=(steps,e,inv=false)=>{
    if(!inv){for(const s of steps)s(e);return}
    rev(steps,s=>{const a=[];s(g=>a.push(g));rev(a,g=>{check(!["RY","M","ZC","CZC"].includes(g[0]),"non-involutive inverse");e(g)})});
  };
  function reverseBlock(e,f){const a=[];f(g=>a.push(g));rev(a,e)}
  function mcx(e,c,v,t,work){
    check(c.length===v.length&&!c.includes(t),"MCX alias");
    for(let i=0;i<c.length;i++)if(!v[i])e(["X",c[i]]);
    if(!c.length)e(["X",t]);
    else if(c.length===1)e(["CX",c[0],t]);
    else if(c.length===2)e(["CCX",c[0],c[1],t]);
    else {
      check(work.length>=c.length-2,"MCX scratch");
      e(["CCX",c[0],c[1],work[0]]);
      for(let i=2;i<c.length-1;i++)e(["CCX",work[i-2],c[i],work[i-1]]);
      e(["CCX",work[c.length-3],c.at(-1),t]);
      for(let i=c.length-2;i>=2;i--)e(["CCX",work[i-2],c[i],work[i-1]]);
      e(["CCX",c[0],c[1],work[0]]);
    }
    for(let i=c.length-1;i>=0;i--)if(!v[i])e(["X",c[i]]);
  }
  const eq=(e,reg,v,extra,flag,work)=>mcx(e,[...reg,...extra.map(x=>x[0])],[...reg.map((_,i)=>one(BigInt(v),i)),...extra.map(x=>x[1])],flag,work);
  function nz(e,x,t,work){if(x.length){e(["X",t]);mcx(e,x,x.map(()=>0),t,work)}}
  function setConst(e,x,v){for(let i=0;i<x.length;i++)if(one(BigInt(v),i))e(["X",x[i]])}
  // Add public C modulo 2^width controlled by a single bit. Compute carries
  // on the old input, then update high-to-low and erase each carry before
  // modifying the lower input bit it depended on.
  function add(e,x,C,en,c){
    const n=x.length;if(!n)return;
    C=((C%pow(n))+pow(n))%pow(n);if(C===0n)return;
    check(c.length>=n-1,"adder scratch");
    function carry(i,f){
      const t=c[i],a=x[i],b=one(C,i);
      if(b)f(["CCX",a,en,t]);
      if(i){f(["CCX",a,c[i-1],t]);if(b)f(["CCX",en,c[i-1],t])}
    }
    for(let i=0;i<n-1;i++)carry(i,e);
    for(let i=n-1;i>=0;i--){
      if(one(C,i))e(["CX",en,x[i]]);
      if(i){e(["CX",c[i-1],x[i]]);reverseBlock(e,f=>carry(i-1,f))}
    }
  }
  // XOR unsigned comparison x >= C into t, with a clean carry bank.
  function ge(e,x,C,t,c){
    const n=x.length;if(C<=0n){e(["X",t]);return}if(C>=pow(n))return;
    const a=pow(n)-C;check(c.length>=n,"comparison scratch");
    function carry(i,f){
      const b=one(a,i),y=x[i],z=c[i];
      if(b)f(["CX",y,z]);
      if(i){if(b)f(["CX",c[i-1],z]);f(["CCX",y,c[i-1],z])}
    }
    for(let i=0;i<n;i++)carry(i,e);
    e(["CX",c[n-1],t]);
    for(let i=n-1;i>=0;i--)reverseBlock(e,f=>carry(i,f));
  }
  const alloc=()=>{let n=0;const reg={};return{reg,a(name,k){check(!Object.hasOwn(reg,name)&&k>=0,"bad register");const x=Array.from({length:k},(_,i)=>n+i);n+=k;reg[name]=x;return x},width:()=>n}};
  function model(r,N,w){
    check(Number.isInteger(r)&&r>=1&&r<=16&&N>=1&&0<=w&&w<=N,"parameters");
    const D=pow(r)-1n,C=Array.from({length:N+1},(_,i)=>Array(i+1).fill(0n));
    for(let i=0;i<=N;i++){C[i][0]=C[i][i]=1n;for(let j=1;j<i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j]}
    const count=(n,j)=>j<0||j>n?0n:C[n][j];
    const B=Array.from({length:N+1},(_,k)=>{let s=0n;return Array.from({length:w+1},(_,j)=>{s+=count(k,j)*D**BigInt(j);return s})});
    const ball=(k,j)=>j<0?0n:B[k][Math.min(w,j)];
    const cumulative=(t,j)=>{let a=0n;for(let i=0;i<=Math.min(t,j);i++)a+=count(t,i);return a};
    const L=ball(N,w),l=log(L),k=Math.max(1,log(BigInt(w+1))),u=Math.max(1,log(BigInt(N+1)));
    function zeroCount(i,b,j,prefix){
      const a=ball(N-i-1,j-1);
      return prefix?pow(b)*a:ball(N-i-1,j)+(pow(b)-1n)*a;
    }
    return{r,N,w,L,l,k,u,zeroCount,cumulative};
  }
  function prep(M){
    const {r,N,w,u,cumulative}=M,A=alloc(),q=A.a("q",r*N),F=A.a("F",N),active=A.a("active",N),t=A.a("remaining",u),j=A.a("used",u),flag=A.a("flag",1)[0],carry=A.a("carry",u),work=A.a("mc",Math.max(r,2*u+1));
    const init=[],updates=[],steps=[];
    for(let i=0;i<N;i++){const d=q.slice(i*r,(i+1)*r);init.push(e=>nz(e,d,active[i],work));init.push(e=>add(e,t,1n,active[i],carry))}
    steps.push(...init);
    for(let i=0;i<N;i++){
      steps.push(e=>{
        e(["X",active[i]]);e(["RY",active[i],F[i],1n,2n]);e(["X",active[i]]);
        for(let a=1;a<=N-i;a++)for(let b=0;b<=Math.min(w,i);b++){
          const den=cumulative(a,w-b),num=cumulative(a-1,w-b-1);
          if(num===0n)continue;
          eq(e,[...t,...j],BigInt(a)+(BigInt(b)<<BigInt(u)),[[active[i],1]],flag,work);
          e(["RY",flag,F[i],num,den]);
          eq(e,[...t,...j],BigInt(a)+(BigInt(b)<<BigInt(u)),[[active[i],1]],flag,work);
        }
      });
      const s=e=>{add(e,t,-1n,active[i],carry);e(["CCX",active[i],F[i],flag]);add(e,j,1n,flag,carry);e(["CCX",active[i],F[i],flag])};
      updates.push(s);steps.push(s);
    }
    steps.push(e=>run(updates,e,true),e=>run(init,e,true));
    return{name:"B_prepare",party:"B",A,steps};
  }
  function rankLayout(M,decode=false,lookup=false){
    const {r,N,l,k}=M,A=alloc();
    const x={A,data:A.a(decode?"p":"q",r*N)};
    if(!decode)x.F=A.a("F",N);
    x.code=A.a("code",l);x.freq=A.a("freq",r*N);
    if(decode)x.rem=A.a("rem",l);
    x.j=A.a("budget",k);x.prefix=A.a("prefix",1)[0];x.flag=A.a("flag",1)[0];
    if(decode)x.cmp=A.a("cmp",1)[0];
    x.carry=A.a("carry",Math.max(l,k));x.work=A.a("mc",Math.max(r,k+2));
    if(lookup){x.selected=A.a("selected",l+(decode?1:0));if(decode)x.masked=A.a("masked",l)}
    return x;
  }
  function budgetStep(x,d,delta,e){
    nz(e,d,x.flag,x.work);add(e,x.j,BigInt(delta),x.flag,x.carry);nz(e,d,x.flag,x.work);
  }
  function rankBody(M,x){
    const {r,N,w,zeroCount}=M,{j,prefix,flag,carry,work,code,freq}=x;
    const steps=[e=>setConst(e,j,w)],updates=[];
    for(let i=0;i<N;i++){
      const d=freq.slice(i*r,(i+1)*r);
      for(let b=r-1;b>=0;b--){
        const prev=d.slice(b+1);
        steps.push(e=>{
          nz(e,prev,prefix,work);
          for(let a=0;a<=w;a++)for(let p=0;p<=(prev.length?1:0);p++){
            const C=zeroCount(i,b,a,p);if(C===0n||C%pow(code.length)===0n)continue;
            const ext=[[prefix,p],[d[b],1]];
            eq(e,j,a,ext,flag,work);add(e,code,C,flag,carry);eq(e,j,a,ext,flag,work);
          }
          nz(e,prev,prefix,work);
        });
      }
      const s=e=>budgetStep(x,d,-1,e);updates.push(s);steps.push(s);
    }
    steps.push(e=>run(updates,e,true),e=>setConst(e,j,w));
    return steps;
  }
  function decodeBody(M,x){
    const {r,N,w,zeroCount}=M,{j,prefix,flag,cmp,carry,work,code,freq,rem}=x;
    const steps=[e=>{setConst(e,j,w);for(let i=0;i<code.length;i++)e(["CX",code[i],rem[i]])}];
    for(let i=0;i<N;i++){
      const d=freq.slice(i*r,(i+1)*r);
      for(let b=r-1;b>=0;b--){
        const prev=d.slice(b+1);
        steps.push(e=>{
          nz(e,prev,prefix,work);
          for(let a=0;a<=w;a++)for(let p=0;p<=(prev.length?1:0);p++){
            const C=zeroCount(i,b,a,p);if(C>=pow(rem.length))continue;
            const ext=[[prefix,p]];
            eq(e,j,a,ext,flag,work);ge(e,rem,C,cmp,carry);
            e(["CCX",flag,cmp,d[b]]);
            ge(e,rem,C,cmp,carry);eq(e,j,a,ext,flag,work);
          }
          for(let a=0;a<=w;a++)for(let p=0;p<=(prev.length?1:0);p++){
            const C=zeroCount(i,b,a,p);if(C===0n||C>=pow(rem.length))continue;
            const ext=[[prefix,p],[d[b],1]];
            eq(e,j,a,ext,flag,work);add(e,rem,-C,flag,carry);eq(e,j,a,ext,flag,work);
          }
          nz(e,prev,prefix,work);
        });
      }
      steps.push(e=>budgetStep(x,d,-1,e));
    }
    return steps;
  }
  // One table selection followed by one variable-word arithmetic pass,
  // instead of a separate full-width arithmetic pass per table entry.
  function wordAdd(e,x,y,c,subtract=false){
    const n=x.length;check(y.length>=n&&c.length>=n-1,"word adder width");
    function carry(i,f){
      const a=x[i],b=y[i],z=c[i];
      if(subtract)f(["X",a]);
      f(["CCX",a,b,z]);
      if(i){f(["CCX",a,c[i-1],z]);f(["CCX",b,c[i-1],z])}
      if(subtract)f(["X",a]);
    }
    for(let i=0;i<n-1;i++)carry(i,e);
    for(let i=n-1;i>=0;i--){
      e(["CX",y[i],x[i]]);
      if(i){e(["CX",c[i-1],x[i]]);reverseBlock(e,f=>carry(i-1,f))}
    }
  }
  function geWord(e,x,y,target,c,work){
    const n=x.length;check(y.length===n+1&&c.length>=n,"word comparator width");
    function borrow(i,f){
      f(["X",x[i]]);f(["CCX",x[i],y[i],c[i]]);
      if(i){f(["CCX",x[i],c[i-1],c[i]]);f(["CCX",y[i],c[i-1],c[i]])}
      f(["X",x[i]]);
    }
    for(let i=0;i<n;i++)borrow(i,e);
    const controls=n?[y[n],c[n-1]]:[y[n]];
    mcx(e,controls,controls.map(()=>0),target,work);
    for(let i=n-1;i>=0;i--)reverseBlock(e,f=>borrow(i,f));
  }
  function selectCount(M,x,i,b,prev,d,conditionOnDigit,e){
    for(let a=0;a<=M.w;a++)for(let p=0;p<=(prev.length?1:0);p++){
      const C=M.zeroCount(i,b,a,p),bits=x.selected.filter((_,j)=>one(C,j));
      if(!bits.length)continue;
      const ext=[[x.prefix,p],...(conditionOnDigit?[[d[b],1]]:[])];
      eq(e,x.j,a,ext,x.flag,x.work);
      for(const z of bits)e(["CX",x.flag,z]);
      eq(e,x.j,a,ext,x.flag,x.work);
    }
  }
  function lookupRankBody(M,x){
    const {r,N,w}=M,steps=[e=>setConst(e,x.j,w)],updates=[];
    for(let i=0;i<N;i++){
      const d=x.freq.slice(i*r,(i+1)*r);
      for(let b=r-1;b>=0;b--){
        const prev=d.slice(b+1);
        steps.push(e=>{
          nz(e,prev,x.prefix,x.work);
          selectCount(M,x,i,b,prev,d,true,e);
          wordAdd(e,x.code,x.selected,x.carry);
          selectCount(M,x,i,b,prev,d,true,e);
          nz(e,prev,x.prefix,x.work);
        });
      }
      const f=e=>budgetStep(x,d,-1,e);updates.push(f);steps.push(f);
    }
    steps.push(e=>run(updates,e,true),e=>setConst(e,x.j,w));return steps;
  }
  function lookupDecodeBody(M,x){
    const {r,N,w}=M,steps=[e=>{setConst(e,x.j,w);for(let i=0;i<x.code.length;i++)e(["CX",x.code[i],x.rem[i]])}];
    for(let i=0;i<N;i++){
      const d=x.freq.slice(i*r,(i+1)*r);
      for(let b=r-1;b>=0;b--){
        const prev=d.slice(b+1);
        steps.push(e=>{
          nz(e,prev,x.prefix,x.work);
          selectCount(M,x,i,b,prev,d,false,e);
          geWord(e,x.rem,x.selected,d[b],x.carry,x.work);
          for(let k=0;k<x.masked.length;k++)e(["CCX",d[b],x.selected[k],x.masked[k]]);
          wordAdd(e,x.rem,x.masked,x.carry,true);
          for(let k=x.masked.length-1;k>=0;k--)e(["CCX",d[b],x.selected[k],x.masked[k]]);
          selectCount(M,x,i,b,prev,d,false,e);
          nz(e,prev,x.prefix,x.work);
        });
      }
      steps.push(e=>budgetStep(x,d,-1,e));
    }
    return steps;
  }
  function compress(M,lookup=false){
    const {r,N}=M,P=prep(M);
    const B=rankLayout(M,false,lookup),D=rankLayout(M,true,lookup),C=rankLayout(M,false,lookup);
    const freq=(x,e)=>{for(let i=0;i<r*N;i++)e(["CCX",x.data[i],x.F[Math.floor(i/r)],x.freq[i]])};
    const rank=lookup?lookupRankBody:rankBody,decode=lookup?lookupDecodeBody:decodeBody;
    const rb=rank(M,B),dc=decode(M,D),rc=rank(M,C);
    const tx={name:"B_encode",party:"B",A:B.A,steps:[e=>freq(B,e),...rb,e=>freq(B,e)]};
    const act={name:"A_phase_erase",party:"A",A:D.A,steps:[...dc,e=>{for(let i=0;i<r*N;i++)e(["CZ",D.data[i],D.freq[i]])},e=>run(dc,e,true),e=>{for(const b of D.code)e(["H",b]);for(const b of D.code)e(["M",b])}]};
    const corr={name:"B_correct",party:"B",A:C.A,steps:[e=>freq(C,e),...rc,e=>{for(let i=0;i<C.code.length;i++)e(["ZC",C.code[i],i])},e=>run(rc,e,true),e=>freq(C,e),e=>{for(const b of C.F)e(["H",b])}]};
    return{stages:[P,tx,act,corr],decoder:{A:D.A,steps:dc}};
  }
  function direct(M){
    const {r,N}=M,m=r*N;
    const a=alloc();a.a("q",m);const f=a.a("F",N);
    const b=alloc(),q=b.a("q",m),F=b.a("F",N),code=b.a("code",m);
    const c=alloc(),p=c.a("p",m),z=c.a("code",m);
    const d=alloc(),qq=d.a("q",m),ff=d.a("F",N);
    return [
      {name:"B_prepare",party:"B",A:a,steps:[e=>f.forEach(x=>e(["H",x]))]},
      {name:"B_encode",party:"B",A:b,steps:[e=>q.forEach((x,i)=>e(["CCX",x,F[Math.floor(i/r)],code[i]]))]},
      {name:"A_phase_erase",party:"A",A:c,steps:[e=>p.forEach((x,i)=>e(["CZ",x,z[i]])),e=>z.forEach(x=>e(["H",x])),e=>z.forEach(x=>e(["M",x]))]},
      {name:"B_correct",party:"B",A:d,steps:[e=>qq.forEach((x,i)=>e(["CZC",x,ff[Math.floor(i/r)],i])),e=>ff.forEach(x=>e(["H",x]))]}
    ];
  }
  const arity={X:1,H:1,M:1,ZC:1,CX:2,CZ:2,RY:2,CZC:2,CCX:3};
  function stats(s,M){
    const width=s.A.width(),last=new Uint32Array(width),gates={X:0,CX:0,CCX:0,CZ:0,H:0,RY:0,M:0,ZC:0,CZC:0};let depth=0,total=0;
    run(s.steps,g=>{
      const a=arity[g[0]],ids=g.slice(1,a+1);
      check(a&&ids.every(x=>Number.isInteger(x)&&0<=x&&x<width)&&new Set(ids).size===ids.length,"gate wires");
      let t=1;for(const x of ids)t=Math.max(t,last[x]+1);for(const x of ids)last[x]=t;
      depth=Math.max(depth,t);gates[g[0]]++;total++;
    });
    const idle=s.party==="A"?M.r*M.N+M.N:M.r*M.N;
    return{name:s.name,party:s.party,width,depth,total,gates,reservedSlotLayers:(width+idle)*depth};
  }
  function totals(stages,M,communicated){
    const s=stages.map(x=>stats(x,M)),gates={};for(const x of s)for(const [k,v] of Object.entries(x.gates))gates[k]=(gates[k]||0)+v;
    return{stages:s,total:s.reduce((a,x)=>a+x.total,0),depth:s.reduce((a,x)=>a+x.depth,0),peakAlice:Math.max(...s.filter(x=>x.party==="A").map(x=>x.width)),peakBob:Math.max(...s.filter(x=>x.party==="B").map(x=>x.width)),reservedSlotLayers:s.reduce((a,x)=>a+x.reservedSlotLayers,0),quantum:communicated,classical:communicated,gates};
  }
  function gateList(s,inv=false){const a=[];run(s.steps,g=>a.push(g),inv);return a}
  function basisApply(a,gs){
    for(const g of gs){
      const [op,x,y,z]=g;
      if(op==="X")a[x]^=1;
      else if(op==="CX")a[y]^=a[x];
      else if(op==="CCX")a[z]^=a[x]&a[y];
      else throw Error("basis gate "+op);
    }
  }
  function read(a,ids){return ids.reduce((s,x,i)=>s+(BigInt(a[x])<<BigInt(i)),0n)}
  function write(a,ids,v){ids.forEach((x,i)=>{a[x]=one(v,i)})}
  function digits(v,r,N){const a=Array(N).fill(0);for(let i=N-1;i>=0;i--){a[i]=v%2**r;v=Math.floor(v/2**r)}return a}
  const packed=(x,r)=>x.reduce((a,z,i)=>a+(BigInt(z)<<BigInt(i*r)),0n);
  const wt=x=>x.filter(y=>y!==0).length;
  function encTest(r,N,w,lookup=false){
    const M=model(r,N,w),S=compress(M,lookup),tx=S.stages[1],dec=S.decoder;
    const tg=gateList(tx),dg=gateList(dec),di=gateList(dec,true);
    let k=0n,invalid=0;
    for(let v=0;v<2**(r*N);v++){
      const x=digits(v,r,N);if(wt(x)>w){invalid++;continue}
      const p=packed(x,r),a=new Uint8Array(tx.A.width()),b=new Uint8Array(dec.A.width());
      write(a,tx.A.reg.q,p);write(a,tx.A.reg.F,pow(N)-1n);basisApply(a,tg);
      check(read(a,tx.A.reg.q)===p&&read(a,tx.A.reg.F)===pow(N)-1n&&read(a,tx.A.reg.code)===k,"encoder lex rank");
      for(const [name,ids] of Object.entries(tx.A.reg))if(!["q","F","code"].includes(name))check(read(a,ids)===0n,"encoder garbage "+name);
      write(b,dec.A.reg.code,k);basisApply(b,dg);
      check(read(b,dec.A.reg.freq)===p&&read(b,dec.A.reg.code)===k&&read(b,dec.A.reg.rem)===0n,"decoder lex unrank");
      basisApply(b,di);for(const [name,ids] of Object.entries(dec.A.reg))check(read(b,ids)===(name==="code"?k:0n),"decoder inverse "+name);
      k++;
    }
    check(k===M.L,"lex count");return{r,N,w,lookup,valid:Number(k),invalid};
  }
  const bi=i=>1n<<BigInt(i);
  const has=(x,i)=>Boolean(x&bi(i));
  const bitPar=x=>{let p=0;while(x){p^=1;x&=x-1n}return p};
  const place=(x,ids)=>ids.reduce((s,b,i)=>s+(one(x,i)?bi(b):0n),0n);
  const extract=(x,ids)=>ids.reduce((s,b,i)=>s+(has(x,b)?bi(i):0n),0n);
  const mask=ids=>ids.reduce((s,b)=>s|bi(b),0n);
  const norm=s=>[...s.values()].reduce((a,b)=>a+b*b,0);
  function simulate(M,terms,exact=false,angleBits=null,lookup=false,override=null){
    const {r,N,l}=M,codeLen=override?override.codeLen:exact?r*N:l,stages=override?override.stages:exact?direct(M):compress(M,lookup).stages;
    const A=alloc(),p=A.a("p",r*N),q=A.a("q",r*N),F=A.a("F",N),code=A.a("code",codeLen),ref=A.a("ref",3),keep=mask([...p,...q,...F,...ref]),codeMask=mask(code);
    const init=new Map(),target=new Map();
    let termMass=0,gSum=0;
    for(const a of terms){
      const base=place(BigInt(a.p),p)|place(BigInt(a.q),q)|place(BigInt(a.ref),ref);
      check(!init.has(base),"duplicate test term");init.set(base,a.amp);
      let z=0n,t=0;
      for(let i=0;i<N;i++){
        const d=BigInt(a.q)>>BigInt(i*r)&(pow(r)-1n),u=BigInt(a.p)>>BigInt(i*r)&(pow(r)-1n);
        if(d)t++;if(bitPar(d&u))z|=bi(i);
      }
      target.set(base|place(z,F),a.amp);termMass+=a.amp*a.amp;
      gSum+=a.amp*a.amp*Math.sqrt(Number(M.cumulative(t,M.w))/2**t);
    }
    check(Math.abs(termMass-1)<1e-12,"input norm");
    let peakTerms=init.size,rotationErrorBound=0;
    const compile=s=>{
      const map=[];
      for(const [name,ids] of Object.entries(s.A.reg)){
        const gs=A.reg[name]??A.a(s.name+"_"+name,ids.length);
        check(gs.length===ids.length,"stage shared length");
        ids.forEach((id,i)=>map[id]=gs[i]);
      }
      return gateList(s).map(g=>[g[0],...g.slice(1,arity[g[0]]+1).map(x=>map[x]),...g.slice(arity[g[0]]+1)]);
    };
    const gs=stages.map(compile);
    function apply(s,list,m=0n,charge=false){
      for(const g of list){
        const [op,x,y,z]=g;if(op==="M")continue;
        if((op==="ZC"&&!one(m,y))||(op==="CZC"&&!one(m,z)))continue;
        const next=new Map();
        const put=(k,v)=>{if(v!==0)next.set(k,(next.get(k)||0)+v)};
        if(op==="H"||op==="RY"){
          let co=Math.SQRT1_2,si=Math.SQRT1_2;
          if(op==="RY"){
            const a=2*Math.asin(Math.sqrt(Number(g[3])/Number(g[4])));
            let b=a;
            if(angleBits!==null){const grid=2*Math.PI/2**angleBits;b=Math.round(a/grid)*grid;if(charge)rotationErrorBound+=Math.abs(a-b)/2}
            co=Math.cos(b/2);si=Math.sin(b/2);
          }
          const t=op==="H"?x:y;
          for(const [k,v] of s){
            if(op==="RY"&&!has(k,x)){put(k,v);continue}
            const b=has(k,t);
            if(op==="H"){put(k,v*(b?-co:co));put(k^bi(t),v*si)}
            else {put(k,v*co);put(k^bi(t),v*(b?-si:si))}
          }
        }else for(const [k,v] of s){
          if(op==="X")put(k^bi(x),v);
          else if(op==="CX")put(has(k,x)?k^bi(y):k,v);
          else if(op==="CCX")put(has(k,x)&&has(k,y)?k^bi(z):k,v);
          else if(op==="CZ"||op==="CZC")put(k,has(k,x)&&has(k,y)?-v:v);
          else if(op==="ZC")put(k,has(k,x)?-v:v);
          else throw Error("simulation gate "+op);
        }
        // Eliminate only floating-point cancellation noise, not intentional
        // small amplitudes. The tested circuits are tiny.
        for(const [k,v] of next)if(Math.abs(v)<1e-15)next.delete(k);
        s=next;peakTerms=Math.max(peakTerms,s.size);
      }
      return s;
    }
    let s=init;s=apply(s,gs[0],0n,true);s=apply(s,gs[1]);s=apply(s,gs[2]);
    const branches=new Map();
    for(const [k,v] of s){const m=extract(k,code),a=branches.get(m)||new Map(),x=k&~codeMask;a.set(x,(a.get(x)||0)+v);branches.set(m,a)}
    let fidelity=0,mass=0,garbage=0,maxBranchDeviation=0;
    for(const [m,a] of branches){
      const b=apply(a,gs[3],m);mass+=norm(b);
      maxBranchDeviation=Math.max(maxBranchDeviation,Math.abs(norm(b)-2**(-codeLen)));
      let overlap=0;for(const [x,v] of b){if(x&~keep)garbage+=v*v;overlap+=v*(target.get(x)||0)}
      fidelity+=overlap*overlap;
    }
    check(branches.size===2**codeLen,"measurement outcomes");
    check(Math.abs(mass-1)<1e-10&&garbage<1e-10&&maxBranchDeviation<1e-10,"channel mass/garbage/erasure");
    const expected=override?override.expected:exact?1:gSum*gSum;
    if(angleBits===null)check(Math.abs(fidelity-expected)<1e-10,"coherent fidelity");
    else check(Math.abs(fidelity-expected)<=rotationErrorBound+1e-10,"angle error contract");
    return{fidelity,expected,mass,garbage,maxBranchDeviation,branches:branches.size,peakTerms,rotationErrorBound,angleBits};
  }
  function productTerms(r,N){
    const K=2**r,qs=[];for(let v=0;v<K**N;v++){const x=digits(v,r,N);if(wt(x)===N)qs.push(packed(x,r))}
    const a=1/Math.sqrt(K**N*qs.length),terms=[];
    for(let p=0;p<K**N;p++)for(const q of qs)terms.push({p:BigInt(p),q,ref:0,amp:a});
    return terms;
  }
  function refTerms(r,N){
    const M=pow(r*N)-1n;
    return [{p:0n,q:0n,ref:0,amp:.5},{p:M,q:M,ref:0,amp:-.5},{p:M,q:1n,ref:1,amp:.5},{p:1n,q:M,ref:2,amp:.5}];
  }
  function targetWeight(M,num,den){
    for(let w=0;w<=M.N;w++)if(M.cumulative(M.N,w)*BigInt(den)>=pow(M.N)*BigInt(num))return w;
    throw Error("target");
  }
  function runAll(){
    const encoding=[];
    for(const [r,N] of [[1,2],[1,3],[2,1],[2,2],[2,3],[3,2]])for(let w=0;w<=N;w++)for(const lookup of [false,true])encoding.push(encTest(r,N,w,lookup));
    const coherent=[];
    for(const [r,N,w] of [[1,1,0],[1,2,1],[1,3,1],[2,1,0],[2,2,1],[2,2,2]]){
      const M=model(r,N,w);
      for(const lookup of [false,true])coherent.push({r,N,w,l:M.l,lookup,product:simulate(M,productTerms(r,N),false,null,lookup),reference:simulate(M,refTerms(r,N),false,null,lookup)});
    }
    const M=model(2,2,1),reference=refTerms(2,2);
    const angles=[8,12,16].map(b=>({bits:b,...simulate(M,reference,false,b,true)}));
    const baseline=simulate(M,reference,true);
    const resources=[];
    for(const [r,N,num,den] of [[2,4,3,4],[4,4,3,4],[4,8,9,10],[8,8,9,10],[4,16,9,10],[8,16,99,100]]){
      const w=targetWeight(model(r,N,N),num,den),M=model(r,N,w),S=compress(M),a=totals(S.stages,M,M.l),opt=totals(compress(M,true).stages,M,M.l),b=totals(direct(M),M,r*N),saved=r*N-M.l;
      const breakEven=saved>0?{numerator:opt.depth-b.depth,denominator:saved}:null;
      resources.push({r,N,w,L:M.L.toString(),l:M.l,target:num+"/"+den,fidelity:Number(M.cumulative(N,w))/2**N,saved,compressed:a,lookup:opt,direct:b,breakEven});
    }
    return{status:"CCG08_GATE_IR_PASS",encoding,encodingWords:encoding.reduce((s,x)=>s+x.valid,0),coherent,angles,baseline,resources};
  }
  function emit(r,N,w,lookup=true){
    const M=model(r,N,w),S=compress(M,lookup);
    return {r,N,w,L:String(M.L),l:M.l,gateModel:"X CX CCX CZ H RY(control,target,successNumerator,successDenominator) M ZC; RY maps |0> to sqrt(1-p)|0>+sqrt(p)|1> when enabled",stages:S.stages.map(s=>({name:s.name,party:s.party,width:s.A.width(),registers:s.A.reg,gates:gateList(s)}))};
  }
  return{runAll,emit,model,compress,direct,stats,totals,encTest,simulate};
}
// CLI
module.exports=CCG08;
if(require.main===module){
const api=CCG08();
const args=process.argv.slice(2);
const result=args[0]==="--emit"||args[0]==="--emit-serial"?api.emit(...args.slice(1).map(Number),args[0]==="--emit"):api.runAll();
console.log(JSON.stringify(result,(_,v)=>typeof v==="bigint"?String(v):v,2));
}
