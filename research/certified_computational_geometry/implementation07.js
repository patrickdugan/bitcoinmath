"use strict";
// CCG-07: exact scalar shell encoding and weighted preparation checks; Node.js 18+.
function runCCG07(){
  const check=(x,m)=>{if(!x)throw Error(m)};
  const sum=xs=>xs.reduce((a,b)=>a+b,0n);
  const mod=(x,m)=>((x%m)+m)%m;
  const ceilLog=x=>x<=1n?0:(x-1n).toString(2).length;
  const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
  const frac=(a,b)=>{const g=gcd(a,b);return [a/g,b/g]};
  const fs=(a,b)=>frac(a,b).map(String).join("/");
  let seed=0x773cc021;
  function rand(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0}
  function randomBelow(m){
    check(m>0n,"random range");
    if(m===1n)return 0n;
    const bits=ceilLog(m);
    for(;;){let x=0n;for(let k=0;k<bits;k+=32)x=(x<<32n)|BigInt(rand());x&=(1n<<BigInt(bits))-1n;if(x<m)return x}
  }
  function model(r,N){
    const K=2**r,D=BigInt(K-1),W=r*N+1;
    const C=Array.from({length:N+1},(_,i)=>Array(i+1).fill(0n));
    for(let i=0;i<=N;i++){C[i][0]=C[i][i]=1n;for(let j=1;j<i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j]}
    const pow=Array.from({length:N+1},(_,i)=>D**BigInt(i));
    const count=(n,j)=>j<0||j>n?0n:C[n][j]*pow[j];
    const shells=Array.from({length:N+1},(_,j)=>count(N,j)),prefix=[0n];
    for(const a of shells)prefix.push(prefix.at(-1)+a);
    check(prefix.at(-1)===BigInt(K)**BigInt(N),"shell total");
    const weight=x=>x.reduce((a,b)=>a+(b!==0?1:0),0);
    function rank(x){
      check(x.length===N&&x.every(v=>Number.isInteger(v)&&0<=v&&v<K),"rank input");
      let j=weight(x),s=0n,w=j;
      for(let i=0;i<N;i++){
        const a=x[i],m=N-i-1;
        if(a){s+=count(m,j)+BigInt(a-1)*count(m,j-1);j--}
      }
      check(j===0&&s<shells[w],"shell rank bounds");
      return{w,s};
    }
    function unrank(w,s){
      check(0<=w&&w<=N&&0n<=s&&s<shells[w],"unrank input");
      const x=[];let j=w;
      for(let i=0;i<N;i++){
        const m=N-i-1,B0=count(m,j),B1=count(m,j-1);
        if(s<B0){x.push(0);continue}
        check(B1>0n,"nonzero rank block");s-=B0;
        const a=s/B1;check(a<D,"digit overflow");
        x.push(Number(a)+1);s%=B1;j--;
      }
      check(j===0&&s===0n,"unrank termination");return x;
    }
    function cut(L){
      check(1n<=L&&L<=prefix.at(-1),"capacity");
      let w=0;while(prefix[w+1]<L)w++;
      return {w,a:L-prefix[w],M:shells[w],L,l:ceilLog(L),m:ceilLog(shells[w])};
    }
    function encode(x,T,z){
      const {w,s}=rank(x);
      check(w<=T.w&&0n<=z&&z<T.M,"encode context");
      if(w<T.w)return prefix[w]+s;
      const t=mod(s-z,T.M);check(t<T.a,"excluded word");
      return prefix[w]+t;
    }
    function decode(k,T,z){
      check(0n<=k&&k<T.L&&0n<=z&&z<T.M,"decode context");
      if(k>=prefix[T.w])return unrank(T.w,mod(k-prefix[T.w]+z,T.M));
      let w=0;while(prefix[w+1]<=k)w++;
      return unrank(w,k-prefix[w]);
    }
    function weighted(t,j,T){
      let v=0n;for(let i=0;i<=t;i++){if(j+i<T.w)v+=T.M*C[t][i];else if(j+i===T.w)v+=T.a*C[t][i]}
      return v;
    }
    function numerator(t,T){return weighted(t,0,T)}
    function fidelity(t,T){return [numerator(t,T),T.M*(1n<<BigInt(t))]}
    function minBits(a,b){
      let lo=0,hi=r*N;
      while(lo<hi){const m=Math.floor((lo+hi)/2),T=cut(1n<<BigInt(m)),[x,y]=fidelity(N,T);if(x*b>=y*a)hi=m;else lo=m+1}
      const T=cut(1n<<BigInt(lo));let [x,y]=fidelity(N,T);
      check(x*b>=y*a,"threshold attained");
      if(lo){const [p,q]=fidelity(N,cut(1n<<BigInt(lo-1)));check(p*b<q*a,"threshold minimal")}
      return{bits:lo,T,x,y};
    }
    return {r,N,K,D,W,C,count,shells,prefix,rank,unrank,cut,encode,decode,weighted,numerator,fidelity,minBits,weight};
  }
  let exhaustiveRanks=0,exhaustiveCodes=0,jointPairs=0,weightRecurrences=0,uniformRanges=0,uniformDuals=0,seededRanks=0,seededCodes=0,fullShellBounds=0;
  const small=[];
  for(let r=1;r<=3;r++)for(let N=1;N<=5;N++){
    const M=model(r,N),{K,rank,unrank,prefix,shells,cut,encode,decode,weighted,fidelity}=M;
    if(K**N<=32768){
      const seen=new Set();
      for(let v=0;v<K**N;v++){
        let t=v;const x=[];for(let i=0;i<N;i++){x.push(t%K);t=Math.floor(t/K)}
        // Enumerate in lexicographic order, with position 0 most significant.
        x.reverse();
        const a=rank(x);
        check(unrank(a.w,a.s).every((z,i)=>z===x[i]),"rank roundtrip");
        const k=prefix[a.w]+a.s;check(!seen.has(k),"rank collision");
        seen.add(k);exhaustiveRanks++;
      }
      check(seen.size===K**N,"rank exhaustiveness");
    }
    if(K**N>256)continue;
    const capacities=new Set([1n,prefix.at(-1)]);
    for(let b=0;b<=r*N;b++)capacities.add(1n<<BigInt(b));
    for(let w=0;w<=N;w++){capacities.add(prefix[w]+1n);capacities.add(prefix[w+1]);if(shells[w]>2n)capacities.add(prefix[w]+shells[w]/2n)}
    const testOffsets=T=>T.M<=32n?Array.from({length:Number(T.M)},(_,i)=>BigInt(i)):[0n,T.M/2n,T.M-1n];
    for(const L of capacities){
      const T=cut(L);
      for(const z of testOffsets(T)){
        const seen=new Set();
        for(let k=0n;k<L;k++){const x=decode(k,T,z),v=encode(x,T,z);check(v===k,"offset code roundtrip");seen.add(x.join(","));exhaustiveCodes++}
        check(seen.size===Number(L),"offset code collision");
      }
      for(let t=0;t<=N;t++)for(let j=0;j<=N;j++){
        const a=weighted(t,j,T);
        if(t)check(a===weighted(t-1,j,T)+weighted(t-1,j+1,T),"weighted recurrence");
        else check(a===(j<T.w?T.M:j===T.w?T.a:0n),"weighted boundary");
        weightRecurrences++;
      }
      // Independent count of the support of a prepared uniform integer range.
      // Prefix tree: full nodes choose both children equally; partial nodes
      // choose proportional to their leaf counts. Check exact path products.
      for(const m of new Set([T.M,T.a])){
        if(m>256n)continue;
        const bits=ceilLog(m),top=1n<<BigInt(bits);
        for(let z=0n;z<top;z++){
          let a=1n,b=1n,start=0n,width=top;
          for(let i=0;i<bits;i++){
            const half=width/2n,left=m<=start?0n:m>=start+half?half:m-start;
            const right=m<=start+half?0n:m>=start+width?half:m-start-half;
            const next=(z&(half))?right:left,den=left+right;
            if(den===0n||next===0n){a=0n;break}
            a*=next;b*=den;if(z&half)start+=half;width=half;
          }
          check(z<m?a*m===b:a===0n,"uniform range path probability");uniformRanges++;
        }
      }
      if(K**N<=64&&T.M<=64n){
        const dual=Array(Number(T.M)).fill(0n);
        let qCount=0n;
        for(let qv=0;qv<K**N;qv++){
          let v=qv;const q=[];for(let i=0;i<N;i++){q.push(v%K);v=Math.floor(v/K)}
          const t=M.weight(q),allActive=t===N;
          const W=weighted(t,0,T);
          check(W>0n,"nonzero normalizer");
          const joint=Array(Number(T.M)).fill(0n);
          let mass=0n;
          for(let F=0;F<2**N;F++){
            const x=q.map((a,i)=>F&(1<<i)?a:0),a=rank(x);
            const scale=a.w<T.w?T.M:a.w===T.w?T.a:0n;
            let incidence=0n;
            for(let z=0n;z<T.M;z++){
              const included=a.w<T.w||(a.w===T.w&&mod(a.s-z,T.M)<T.a);
              if(included){incidence++;joint[Number(z)]++;jointPairs++;if(allActive)dual[Number(z)]++;}
            }
            check(incidence===scale,"subset incidence");
            mass+=scale;
          }
          check(mass===W*(1n<<BigInt(N-t))&&sum(joint)===mass,"joint preparation normalization");
          const [a,b]=fidelity(t,T),[c,d]=fidelity(N,T);
          check(a*d>=c*b,"worst slice active");
          if(allActive)qCount++;
        }
        check(dual.every(x=>x===dual[0]),"constant dual across cyclic offsets");
        const [a,b]=fidelity(N,T);
        check(dual[0]*b===a*qCount*(1n<<BigInt(N)),"dual score equals closed fidelity");
        uniformDuals++;
      }
    }
    small.push({r,N,capacities:capacities.size});
  }
  const larger=[];
  for(const r of [2,4,8,16])for(const N of [16,64,128,256]){
    const M=model(r,N),{rank,unrank,cut,encode,decode,shells,prefix}=M;
    for(let trial=0;trial<32;trial++){
      const x=Array.from({length:N},()=>rand()%M.K),a=rank(x);
      check(unrank(a.w,a.s).every((z,i)=>z===x[i]),"seeded rank");seededRanks++;
      const w=rand()%(N+1),L=prefix[w]+1n+randomBelow(shells[w]),T=cut(L),z=randomBelow(T.M);
      for(let k=0;k<4;k++){const label=randomBelow(L),x=decode(label,T,z);check(encode(x,T,z)===label,"seeded offset roundtrip");seededCodes++}
    }
    const results=[];
    for(const [a,b] of [[9n,10n],[99n,100n]]){
      const x=M.minBits(a,b),{T}=x;
      let w=0;while(sum(M.C[N].slice(0,w+1))*b<a*(1n<<BigInt(N)))w++;
      const full=M.cut(M.prefix[w+1]),fullBits=full.l;
      const [p,q]=M.fidelity(N,full);check(p*b>=a*q,"full shell success");
      if(w>0){const prev=M.cut(M.prefix[w]),[u,v]=M.fidelity(N,prev);check(u*b<a*v,"minimal full shell");const ratioBound=1n+M.D*BigInt(N-w+1);const overheadBound=ceilLog(ratioBound);check(fullBits-x.bits<=overheadBound,"coarse overhead");fullShellBounds++}
      // Table-based implementation resource counts are parameter bounds,
      // not synthesized gate counts. Report rotation table entries and
      // a tighter reachable-state-independent count for one pass.
      const offsetBits=T.a===T.M?0:T.m;
      const decimals=(p,q)=>{const z=p*1000000n/q;return String(z/1000000n)+"."+String(z%1000000n).padStart(6,"0")};
      results.push({target:String(a)+"/"+String(b),exactBits:r*N,optimalBits:x.bits,optimalFidelity:decimals(x.x,x.y),boundaryWeight:T.w,partial:T.a!==T.M,offsetBits,classicalNoEntanglement:offsetBits+x.bits,fullShellWeight:w,fullShellBits:fullBits,fullShellFidelity:decimals(p,q),fullShellOverhead:fullBits-x.bits,rotationTableEntries:(N+1)**2,wordWidth:M.W});
    }
    larger.push({r,N,results});
  }
  return{status:"CCG07_IMPLEMENTATION_CHECKS_PASS",seed:"0x773cc021",exhaustiveRanks,exhaustiveCodes,jointPairs,weightRecurrences,uniformRanges,uniformDuals,seededRanks,seededCodes,fullShellBounds,small,larger};
}
console.log(JSON.stringify(runCCG07(),null,2));
