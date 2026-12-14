"use strict";
// Independent sparse regression: recycle the simulator arena at stage boundaries.
function fastChannel(r,N,w,measured,kind,pattern,fallback,P){
  const ck=(x,m)=>{if(!x)throw Error(m)},bit=i=>1n<<BigInt(i),has=(k,b)=>Boolean(k&b),wt=x=>{let t=0;while(x){t++;x&=x-1n}return t};
  const l=P.codeLen,arity={X:1,H:1,Z:1,S:1,SD:1,T:1,TD:1,M:1,ML:1,XC:1,XL:1,ZC:1,CX:2,CZ:2,CZC:2,CZL:2};
  const reg={},make=(name,n)=>reg[name]=Array.from({length:n},(_,i)=>bit(Object.values(reg).reduce((a,x)=>a+x.length,0)+i));
  // Allocate shared data and a single reusable scratch arena across stages.
  // Each stage is independently checked to return every scratch bit to zero.
  let pos=0;function alloc(name,n){reg[name]=Array.from({length:n},()=>bit(pos++));return reg[name]}
  const p=alloc("p",r*N),q=alloc("q",r*N),F=alloc("F",N),code=alloc("code",l),ref=alloc("ref",2),core=pos;
  const cm=code.reduce((a,b)=>a|b,0n),keep=[...p,...q,...F,...ref].reduce((a,b)=>a|b,0n),dataKeep=keep|cm;
  const place=(v,ids)=>ids.reduce((s,b,i)=>s+(has(v,bit(i))?b:0n),0n),pick=(v,ids)=>ids.reduce((s,b,i)=>s+(has(v,b)?bit(i):0n),0n);
  function compile(s){
    const map=[],used=new Set();let ix=core;
    for(const [k,ids] of Object.entries(s.registers)){
      const a=reg[k]??ids.map(()=>bit(ix++));
      ck(a.length===ids.length,"shared width");
      ids.forEach((v,i)=>{ck(!used.has(v),"register overlap");used.add(v);map[v]=a[i]});
    }
    ck(used.size===s.width,"register coverage");
    return s.gates.map(g=>{const a=arity[g[0]];ck(a,"gate");const b=g.slice(1,1+a).map(i=>map[i]);ck(b.every(x=>x!==undefined),"wire");return [g[0],...b,...g.slice(1+a)]});
  }
  const G=P.stages.map(compile),sqrt=Math.SQRT1_2,stats={local:0,measureErr:0};
  const mass=s=>{let n=0;for(const v of s.values())n+=v[0]*v[0]+v[1]*v[1];return n};
  function run(initial,gs,remote){
    let s=initial;const local=new Map();
    for(const [op,a,b,c] of gs){
      if(op==="M")continue;
      if(op==="ML"){
        const m=pattern===0?0:pattern===1?1:b%2,before=mass(s),z=new Map();let after=0;
        for(const [k,v] of s)if(Number(has(k,a))===m){after+=v[0]*v[0]+v[1]*v[1];z.set(k,[v[0]*Math.SQRT2,v[1]*Math.SQRT2])}
        const e=Math.abs(after-before/2);stats.measureErr=Math.max(stats.measureErr,e);stats.local++;ck(e<1e-10,"measurement probability");local.set(b,m);s=z;continue;
      }
      if((op==="XL"&&!local.get(b))||(op==="CZL"&&!local.get(c))||(op==="ZC"&&!has(remote,bit(b)))||(op==="CZC"&&!has(remote,bit(c))))continue;
      // Clifford permutations and diagonal gates are injective; only H
      // needs an amplitude sum. No full dense statevector is allocated.
      const z=new Map();
      if(op==="H"){
        function add(k,x,y){const v=z.get(k);if(v){v[0]+=x;v[1]+=y}else z.set(k,[x,y])}
        for(const [k,v] of s){const x=v[0]*sqrt,y=v[1]*sqrt,sgn=has(k,a)?-1:1;add(k,x*sgn,y*sgn);add(k^a,x,y)}
        for(const [k,v] of z)if(Math.hypot(v[0],v[1])<1e-14)z.delete(k);
      }else if(op==="X"||op==="XL"){
        for(const [k,v] of s)z.set(k^a,v);
      }else if(op==="CX"){
        for(const [k,v] of s)z.set(has(k,a)?k^b:k,v);
      }else if(["T","TD","S","SD"].includes(op)){
        const co=op==="T"||op==="TD"?sqrt:0,si=op==="T"?sqrt:op==="TD"?-sqrt:op==="S"?1:-1;
        for(const [k,v] of s)z.set(k,has(k,a)?[v[0]*co-v[1]*si,v[0]*si+v[1]*co]:v);
      }else if(["Z","ZC","CZ","CZC","CZL"].includes(op)){
        for(const [k,v] of s){const neg=has(k,a)&&(op==="Z"||op==="ZC"||has(k,b));z.set(k,neg?[-v[0],-v[1]]:v)}
      }else throw Error("unsupported op "+op);
      s=z;
    }
    return s;
  }
  const max=bit(r*N)-1n,terms=[[0n,0n,0n,[.5,0]],[max,max,0n,[0,-.5]],[1n,max,1n,[-.5,0]],[max,1n,2n,[0,.5]]],initial=new Map(),target=new Map();
  const masks=fallback?[0n]:Array.from({length:2**N},(_,i)=>BigInt(i)).filter(x=>wt(x)<=w);
  for(const [u,v,z,a] of terms){
    const k=place(u,p)|place(v,q)|place(z,ref);let out=0n;
    for(let i=0;i<N;i++)if(wt((u&v)>>BigInt(r*i)&(bit(r)-1n))%2)out|=bit(i);
    target.set(k|place(out,F),a);
    for(const f of masks)initial.set(k|place(f,F),[a[0]/Math.sqrt(masks.length),a[1]/Math.sqrt(masks.length)]);
  }
  function clean(s,mask){let g=0;for(const [k,v] of s)if(k&~mask)g+=v[0]*v[0]+v[1]*v[1];ck(g<1e-10,"stage scratch not clean");return g}
  let s=run(initial,G[0],0n),stageGarbage=clean(s,dataKeep);
  s=run(s,G[1],0n);stageGarbage+=clean(s,dataKeep);
  const branches=new Map();for(const [k,v] of s){const m=pick(k,code),b=branches.get(m)??new Map();b.set(k&~cm,v);branches.set(m,b)}
  let fidelity=0,massSum=0,garbage=0,branchError=0;
  for(const [m,b] of branches){const z=run(b,G[2],m),n=mass(z);massSum+=n;branchError=Math.max(branchError,Math.abs(n-2**(-l)));garbage+=clean(z,keep);
    let re=0,im=0;for(const [k,v] of z){const a=target.get(k);if(a){re+=v[0]*a[0]+v[1]*a[1];im+=v[1]*a[0]-v[0]*a[1]}}fidelity+=re*re+im*im;
  }
  const expected=masks.length/2**N;
  ck(branches.size===2**l&&Math.abs(massSum-1)<1e-9&&branchError<1e-9&&garbage<1e-10&&Math.abs(fidelity-expected)<1e-9,"channel");
  return{r,N,w,measured,kind,pattern,fallback,branches:branches.size,fidelity,expected,mass:massSum,garbage,stageGarbage,branchError,...stats};
}
module.exports=fastChannel;
