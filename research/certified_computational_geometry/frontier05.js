"use strict";
// CCG-05 finite checks; Node.js 18+, no dependencies.
function runCCG05(){
  const check=(x,m)=>{if(!x)throw Error(m)};
  const bit=i=>(1<<i)>>>0;
  function parity(x){x^=x>>>16;x^=x>>>8;x^=x>>>4;return(0x6996>>>(x&15))&1}
  function basis(xs,N){
    const piv=new Uint32Array(N),out=[];
    for(let x of xs){x>>>=0;while(x){const j=31-Math.clz32(x);if(piv[j])x=(x^piv[j])>>>0;else{piv[j]=x;out.push(x);break}}}
    return out;
  }
  let rng=0x21e70f15;
  function rand(){rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return rng>>>0}
  function geometry(n,c){
    const d=n*n,N=2*n*c,mask=(1<<n)-1,full=N===32?0xffffffff:2**N-1;
    let I=0;for(let i=0;i<n;i++)I|=bit(i*n+i);
    function mul(a,b){
      let out=0;
      for(let i=0;i<n;i++){let z=0,x=(a>>>(i*n))&mask;for(let j=0;j<n;j++)if(x&bit(j))z^=(b>>>(j*n))&mask;out|=z<<(i*n)}
      return out>>>0;
    }
    function tr(a){let t=0;for(let i=0;i<n;i++)t^=(a>>>(i*n+i))&1;return t}
    const mod=[0,3,7,11,19][n];
    function times(a,b){let z=0;while(b){if(b&1)z^=a;b>>>=1;a<<=1;if(a&bit(n))a^=mod}return z&mask}
    const G=[];
    for(let a=0;a<=mask;a++){
      let g=0;for(let j=0;j<n;j++){const y=times(a,bit(j));for(let i=0;i<n;i++)if(y&bit(i))g|=bit(i*n+j)}G.push(g>>>0);
    }
    for(let a=1;a<=mask;a++){
      const inv=G.findIndex(g=>mul(G[a],g)===I);
      check(inv>0&&mul(G[inv],G[a])===I,"finite field inverse");
    }
    function unpack(p){
      let A=0,B=0;
      for(let i=0;i<n;i++)for(let j=0;j<c;j++)if(p&bit(i*c+j))A|=bit(i*n+j);
      for(let i=0;i<c;i++)for(let j=0;j<n;j++)if(p&bit(n*c+i*n+j))B|=bit(i*n+j);
      return[A>>>0,B>>>0];
    }
    function pack(A,B){
      let p=0;
      for(let i=0;i<n;i++)for(let j=0;j<c;j++)if(A&bit(i*n+j))p|=bit(i*c+j);
      for(let i=0;i<c;i++)for(let j=0;j<n;j++)if(B&bit(i*n+j))p|=bit(n*c+i*n+j);
      return p>>>0;
    }
    const generators=Array.from({length:N},(_,i)=>unpack(bit(i)));
    function witness(constraints,w){
      // w=(Y,X) is a trace-dual representative, not an entrywise-dot
      // dual coordinate. q=(G Y,X G) must lie in the constrained space.
      const [Y,X]=unpack(w);
      for(let a=1;a<=mask;a++){
        const C=mul(G[a],Y),D=mul(X,G[a]),q=pack(C,D);
        if(!constraints.every(z=>parity(z&q)===0))continue;
        check(pack(...unpack(q))===q,"coordinate roundtrip");
        const F=G.find(g=>mul(G[a],g)===I);
        check(F!==undefined&&mul(D,F)===X&&mul(F,C)===Y,"dual representation");
        // Independently test the trace functional on every ambient basis vector.
        for(const [A,B] of generators){
          const lhs=tr(mul(F,mul(A,D)^mul(C,B)));
          const rhs=tr(mul(A,X))^tr(mul(Y,B));
          check(lhs===rhs,"trace functional mismatch");
        }
        return true;
      }
      throw Error("no invertible witness");
    }
    function randomConstraints(j){let xs=[];while(xs.length<j)xs=basis([...xs,(rand()&full)>>>0],N);return xs}
    const records=[];
    for(let j=0;j<n;j++){
      let spaces=0,reps=0;
      if(n<=2){
        const cases=j===0?[[]]:Array.from({length:2**N-1},(_,i)=>[i+1]);
        for(const constraints of cases){spaces++;for(let w=0;w<2**N;w++){witness(constraints,w);reps++}}
      }else{
        for(let a=0;a<16;a++){const constraints=randomConstraints(j);check(constraints.length===j,"constraint rank");spaces++;for(let t=0;t<32;t++){witness(constraints,(rand()&full)>>>0);reps++}}
      }
      records.push({n,c,j,activeDimension:N-j,spaces,representatives:reps,exhaustive:n<=2});
    }
    return records;
  }
  const geometryRecords=[];
  for(let n=1;n<=4;n++)for(let c=1;c<=n;c++)geometryRecords.push(...geometry(n,c));
  function binom(n,j){
    if(j<0||j>n)return 0n;
    let z=1n;for(let i=1;i<=j;i++)z=z*BigInt(n-i+1)/BigInt(i);return z;
  }
  function scalar(K,N,L){
    const k=BigInt(K),d=k-1n,cap=k**BigInt(N);
    if(L>cap)L=cap;
    if(L<0n)L=0n;
    const D=2n**BigInt(N)*d**BigInt(N);
    let num=0n,left=L;
    const x=[];
    for(let j=0;j<=N;j++){
      const count=binom(N,j)*d**BigInt(j);
      const take=left<count?left:count;
      left-=take;num+=take*d**BigInt(N-j);
      x.push([take,count]);
    }
    check(left===0n&&0n<=num&&num<=D,"topL formula");
    return{num,D,x};
  }
  let directChecks=0,primalChecks=0;
  for(const K of [2,4,8])for(let N=1;N<=4;N++){
    const count=K**N;if(count>4096)continue;
    const d=BigInt(K-1),weights=[];
    for(let s=0;s<count;s++){
      let x=s,j=0;for(let i=0;i<N;i++){if(x%K!==0)j++;x=Math.floor(x/K)}
      weights.push(d**BigInt(N-j));
    }
    weights.sort((a,b)=>a>b?-1:a<b?1:0);
    const budgets=new Set([1n,BigInt(count)]);
    for(let b=0;b<=Math.ceil(Math.log2(count));b++)budgets.add(2n**BigInt(b)<BigInt(count)?2n**BigInt(b):BigInt(count));
    if(count<=64)for(let l=1;l<=count;l++)budgets.add(BigInt(l));
    for(const L of budgets){
      const r=scalar(K,N,L);
      check(weights.slice(0,Number(L)).reduce((s,x)=>s+x,0n)===r.num,"direct sorted topL");
      directChecks++;
      // Symmetric primal x_j is constant on each weight shell. Use one
      // common denominator and check all numbers t of nonzero q slots.
      const den=r.x.reduce((s,x)=>s*x[1],1n);
      const marg=r.x.map(([a,b])=>a*(den/b));
      for(let t=0;t<=N;t++){
        let a=0n;for(let j=0;j<=t;j++)a+=binom(t,j)*marg[j];
        check(a*r.D>=r.num*den*2n**BigInt(t),"primal worst-case shell");
        if(t===N)check(a*r.D===r.num*den*2n**BigInt(t),"primal dual equality");
        primalChecks++;
      }
    }
  }
  function decimal(a,b){const scaled=a*100000000n/b;return String(scaled/100000000n)+"."+String(scaled%100000000n).padStart(8,"0")}
  const rates=[];
  for(const r of [1,2,4,8])for(const N of [1,2,4,8,16,32,64,128]){
    const K=2**r,values=[];
    for(const [a,z] of [[9n,10n],[99n,100n]]){
      let lo=0,hi=r*N;
      while(lo<hi){const mid=Math.floor((lo+hi)/2),x=scalar(K,N,2n**BigInt(mid));if(x.num*z>=a*x.D)hi=mid;else lo=mid+1}
      const x=scalar(K,N,2n**BigInt(lo));check(x.num*z>=a*x.D,"threshold attained");
      if(lo>0){const y=scalar(K,N,2n**BigInt(lo-1));check(y.num*z<a*y.D,"threshold minimal")}
      values.push({target:String(a)+"/"+String(z),bits:lo,rate:lo/N,fidelityFloor8:decimal(x.num,x.D)});
    }
    rates.push({r,N,exactBits:r*N,entropyRate:1+Math.log2(K-1)/2,values});
  }
  return{status:"CCG05_PASS",seed:"0x21e70f15",geometryRecords,geometryChecks:geometryRecords.reduce((a,x)=>a+x.representatives,0),exhaustiveChecks:geometryRecords.filter(x=>x.exhaustive).reduce((a,x)=>a+x.representatives,0),directChecks,primalChecks,rates};
}
console.log(JSON.stringify(runCCG05(),null,2));
