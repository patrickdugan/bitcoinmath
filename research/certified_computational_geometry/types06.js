"use strict";
// CCG-06: exact finite type-count bounds and scalar exponent diagnostics; Node.js 18+.
function runCCG06(){
  const check=(x,m)=>{if(!x)throw Error(m)};
  const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
  const lcm=(a,b)=>a/gcd(a,b)*b;
  const frac=(a,b)=>{check(b>0n,"positive denominator");const g=gcd(a,b);return [a/g,b/g]};
  const add=(x,y)=>frac(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
  const le=(x,y)=>x[0]*y[1]<=y[0]*x[1];
  const fs=x=>x[0].toString()+"/"+x[1].toString();
  const sum=xs=>xs.reduce((a,b)=>a+b,0n);
  const min=xs=>xs.reduce((a,b)=>le(a,b)?a:b);
  const max=xs=>xs.reduce((a,b)=>le(a,b)?b:a);
  const one=[1n,1n];
  const zero=[0n,1n];
  const complement=x=>frac(x[1]-x[0],x[1]);
  function binom(n,k){
    if(k<0||k>n)return 0n;
    k=Math.min(k,n-k);let z=1n;
    for(let i=1;i<=k;i++)z=z*BigInt(n-i+1)/BigInt(i);
    return z;
  }
  function compositions(N,k){
    const a=Array(k).fill(0),out=[];
    function rec(i,left){if(i===k-1){a[i]=left;out.push([...a]);return}for(let j=0;j<=left;j++){a[i]=j;rec(i+1,left-j)}}
    rec(0,N);return out;
  }
  function multinomial(t){let z=1n,remaining=t.reduce((a,b)=>a+b,0);for(const x of t){z*=binom(remaining,x);remaining-=x}return z}
  const key=t=>t.join(",");
  function histogram(N,K,supports,qt){
    let hist=new Map([[key(Array(K).fill(0)),1n]]),den=1n;
    for(let q=0;q<supports.length;q++)for(let j=0;j<qt[q];j++){
      const nxt=new Map();den*=BigInt(supports[q].length);
      for(const [k,v] of hist){
        const t=k.split(",").map(Number);
        for(const s of supports[q]){t[s]++;const l=key(t);nxt.set(l,(nxt.get(l)||0n)+v);t[s]--}
      }
      hist=nxt;
    }
    check(sum([...hist.values()])===den,"histogram mass");
    check([...hist].every(([k,v])=>v<=multinomial(k.split(",").map(Number))),"conditional count exceeds type size");
    return {hist,den};
  }
  function directHist(K,supports,qword){
    const hist=new Map(),t=Array(K).fill(0);let den=0n;
    // Independent enumeration of all ambient output words, filtering
    // by the actual allowed symbol at each position.
    for(let idx=0;idx<K**qword.length;idx++){
      let x=idx,ok=true;t.fill(0);
      for(let i=0;i<qword.length;i++){
        const s=x%K;x=Math.floor(x/K);
        if(!supports[qword[i]].includes(s)){ok=false;break}
        t[s]++;
      }
      if(ok){const k=key(t);hist.set(k,(hist.get(k)||0n)+1n);den++}
    }
    return{hist,den};
  }
  function scalarExact(K,N,L){
    const d=BigInt(K-1);let left=L,num=0n;
    for(let j=0;j<=N;j++){const shell=binom(N,j)*d**BigInt(j);const take=left<shell?left:shell;num+=take*d**BigInt(N-j);left-=take}
    check(left===0n,"scalar support capacity");
    return frac(num,2n**BigInt(N)*d**BigInt(N));
  }
  const families=[
    {name:"scalar_rank1",supports:[[0],[0,1]],scalar:true,maxN:9},
    {name:"scalar_rank2",supports:[[0],[0,1],[0,2],[0,3]],scalar:true,maxN:7},
    {name:"unequal_disjoint",supports:[[0,1],[0,2,3,4]],maxN:9},
    {name:"mixed_overlap",supports:[[0],[0,1,2,3],[0,4],[0,3,5,6]],maxN:6},
    {name:"full_support",supports:[[0],[0,1],[0,1,2,3]],full:true,maxN:8}
  ];
  let directChecks=0,typeMassChecks=0,budgetChecks=0,scalarChecks=0,fullChecks=0;
  const records=[];
  for(const f of families){
    const K=Math.max(...f.supports.flat())+1,m=f.supports.length,points=[];
    for(let N=1;N<=f.maxN;N++){
      const ts=compositions(N,K),qt=compositions(N,m),T=BigInt(ts.length),all=BigInt(K)**BigInt(N);
      const M=new Map(ts.map(t=>[key(t),multinomial(t)]));
      check(sum([...M.values()])===all,"ambient multinomial count");typeMassChecks++;
      const hists=new Map(qt.map(t=>[key(t),histogram(N,K,f.supports,t)]));
      typeMassChecks+=qt.length;
      if(N<=3)for(let i=0;i<m**N;i++){
        let x=i;const qword=[],counts=Array(m).fill(0);
        for(let j=0;j<N;j++){const q=x%m;x=Math.floor(x/m);qword.push(q);counts[q]++}
        const direct=directHist(K,f.supports,qword),grouped=hists.get(key(counts));
        check(direct.den===grouped.den&&direct.hist.size===grouped.hist.size&&[...direct.hist].every(([k,v])=>grouped.hist.get(k)===v),"direct word versus grouped histogram");
        directChecks++;
      }
      let D=1n;for(const z of M.values())D=lcm(D,z);D*=T;
      const budgets=new Set([1n,all]);
      for(let b=0;2n**BigInt(b)<all;b++)budgets.add(2n**BigInt(b));
      if(all<=32n)for(let L=1n;L<=all;L++)budgets.add(L);
      const sorted=[...budgets].sort((a,b)=>a<b?-1:a>b?1:0);
      for(const L of sorted){
        const clamp=z=>z>D?D:z;
        const lo=new Map(),hi=new Map(),typical=new Set();
        for(const [k,v] of M){
          lo.set(k,clamp(L*(D/(T*v))));
          hi.set(k,clamp(L*(D/v)));
          if(T*v<=L)typical.add(k);
        }
        check(sum([...M].map(([k,v])=>v*lo.get(k)))<=L*D,"feasible balanced marginals");
        check(sum([...typical].map(k=>M.get(k)))<=L,"feasible typical set");
        const scores=[];
        for(const {hist,den} of hists.values()){
          const low=frac(sum([...hist].map(([k,v])=>v*lo.get(k))),den*D);
          const high=frac(sum([...hist].map(([k,v])=>v*hi.get(k))),den*D);
          const typ=frac(sum([...hist].map(([k,v])=>typical.has(k)?v:0n)),den);
          check(le(low,high)&&le(high,one)&&le(high,frac(T*low[0],low[1])),"polynomial bracket per type");
          scores.push({low,high,typ});
        }
        const lower=min(scores.map(s=>s.low)),upper=min(scores.map(s=>s.high)),typicalLower=min(scores.map(s=>s.typ));
        check(le(lower,upper)&&le(upper,frac(T*lower[0],lower[1])),"polynomial bracket");
        check(le(typicalLower,upper),"typical set upper");
        const bestLower=max([lower,typicalLower]);
        const errLower=complement(upper),errUpper=complement(bestLower);
        check(le(errLower,errUpper),"error bracket");
        let exact=null;
        if(f.scalar){exact=scalarExact(K,N,L);check(le(bestLower,exact)&&le(exact,upper),"scalar exact bracket");scalarChecks++}
        if(f.full){exact=frac(L,all);check(le(bestLower,exact)&&le(exact,upper),"full support exact bracket");fullChecks++}
        budgetChecks++;
        if(N===f.maxN)points.push({L:L.toString(),lower:fs(bestLower),upper:fs(upper),errorLower:fs(errLower),errorUpper:fs(errUpper),exact:exact?fs(exact):null});
      }
    }
    records.push({name:f.name,K,m,N:f.maxN,outputTypes:compositions(f.maxN,K).length,inputTypes:compositions(f.maxN,m).length,points});
  }
  function logBig(x){if(x===0n)return-Infinity;const s=x.toString(2);const a=s.slice(0,53);return s.length-a.length+Math.log2(parseInt(a,2))}
  function h2(x){return x===0||x===1?0:-x*Math.log2(x)-(1-x)*Math.log2(1-x)}
  function shellRoot(K,R){
    let lo=0,hi=(K-1)/K;
    for(let i=0;i<90;i++){const x=(lo+hi)/2;if(h2(x)+x*Math.log2(K-1)<R)lo=x;else hi=x}
    return (lo+hi)/2;
  }
  const exponents=[];
  for(const K of [4,8,256]){
    const H=1+0.5*Math.log2(K-1);
    const rates=[Math.floor(H*2)/2-0.5,Math.ceil(H*2)/2+0.5].filter(R=>R>=0&&R<Math.log2(K));
    // For K=4, include an above-threshold rate strictly below log K.
    if(K===4)rates.push(1.875);
    for(const R of [...new Set(rates)]){
      const root=shellRoot(K,R),pred=1-h2(root),side=R<H?"success":"error",finite=[];
      for(const N of [32,128,512,1024]){
        const b=Math.floor(N*R),L=2n**BigInt(b);
        const f=scalarExact(K,N,L),p=side==="success"?f:complement(f);
        const observed=(logBig(p[1])-logBig(p[0]))/N;
        check(Number.isFinite(observed)&&observed>=-1e-12,"finite exponent");
        finite.push({N,b,observed});
      }
      // Display-only convergence diagnostic; no proof rests on tolerance.
      exponents.push({K,H,R,side,root,predicted:pred,finite});
    }
  }
  // Unequal-disjoint example: exact H_2 optimizer pi=1/4.
  // sum of squared masses = (1-pi+2pi^2)/4. At pi=a/b:
  // excess over 7/32 is (4a-b)^2/(32 b^2).
  let renyi2Checks=0;
  for(let b=1n;b<=128n;b++)for(let a=0n;a<=b;a++){
    const actual=frac(b*b-a*b+2n*a*a,4n*b*b);
    const expected=add([7n,32n],frac((4n*a-b)**2n,32n*b*b));
    check(actual[0]===expected[0]&&actual[1]===expected[1],"Renyi2 square identity");
    renyi2Checks++;
  }
  return {status:"CCG06_TYPE_BRACKETS_PASS",directChecks,typeMassChecks,budgetChecks,scalarChecks,fullChecks,renyi2Checks,records,exponents};
}
console.log(JSON.stringify(runCCG06(),null,2));
