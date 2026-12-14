"use strict";

// CCG-02 finite checks. Node.js 18+, no dependencies; n <= 4.
function runCCG02(){
  function check(ok,message){if(!ok)throw Error(message)}
  function basis(xs){
    const piv=new Uint32Array(32), out=[];
    for(let x of xs){
      x>>>=0;
      while(x){const i=31-Math.clz32(x);if(piv[i])x=(x^piv[i])>>>0;else{piv[i]=x;out.push(x);break}}
    }
    return out;
  }
  const rank=xs=>basis(xs).length;
  function span(rows){let s=[0];for(const r of rows){let len=s.length;for(let i=0;i<len;i++)s.push((s[i]^r)>>>0)}return s}
  function parity(x){x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1}
  let rng=0x9e3779b9;
  function rand(){rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return rng>>>0}
  function model(n){
    const d=n*n,N=2*d,mask=(1<<d)-1,full=N===32?0xffffffff:(2**N-1),rowMask=(1<<n)-1;
    let identity=0;for(let i=0;i<n;i++)identity|=1<<(i*n+i);
    const pair=(a,b)=>(a|(b<<d))>>>0;
    const A=p=>p&mask,B=p=>p>>>d;
    function mul(a,b){
      let out=0;
      for(let i=0;i<n;i++){let row=0,x=(a>>>(i*n))&rowMask;for(let k=0;k<n;k++)if(x&(1<<k))row^=(b>>>(k*n))&rowMask;out|=row<<(i*n)}
      return out;
    }
    const mr=a=>rank(Array.from({length:n},(_,i)=>(a>>>(n*i))&rowMask));
    const polar=(p,q)=>mul(A(p),B(q))^mul(A(q),B(p));
    const sr=(rows,q)=>rank(rows.map(p=>polar(p,q)));
    function projected(rows){
      let piv=new Uint32Array(d),pure=[],reps=[];
      for(let q of rows){
        while(B(q)){const i=31-Math.clz32(B(q));if(piv[i])q=(q^piv[i])>>>0;else{piv[i]=q;reps.push(q);break}}
        if(!B(q)&&q)pure.push(q);
      }
      check(rank(pure)===pure.length&&rank(reps.map(B))===reps.length&&pure.length+reps.length===rows.length,"projection split");
      return {pure,reps};
    }
    function polarTable(rows){return rows.map(p=>rows.map(q=>polar(p,q)))}
    function formRows(table,f){return table.map(row=>row.reduce((a,b,j)=>(a|(parity(f&b)<<j))>>>0,0))}
    function formRank(table,f){return rank(formRows(table,f))}
    function quotient(table){
      const rows=[];for(let bit=0;bit<d;bit++)rows.push(...formRows(table,1<<bit));
      return rank(rows);
    }
    function support(table,t){
      const all=new Set();
      for(let f=0;f<=mask;f++){
        for(const v of span(basis(formRows(table,f))))all.add(v);
        if(all.size===2**t)break;
      }
      return all.size;
    }
    function randomSpace(k){let rows=[];while(rows.length<k){rows=basis([...rows,(rand()&full)>>>0])}return rows}
    function outer(c){
      const rows=[];for(let i=0;i<d;i++)rows.push(pair(1<<i,0));
      for(let i=0;i<n;i++)for(let j=0;j<c;j++)rows.push(pair(0,1<<(i*n+j)));
      return rows;
    }
    function inner(c){
      const rows=[];for(let i=0;i<n;i++)for(let j=n-c;j<n;j++)rows.push(pair(1<<(i*n+j),0));
      for(let i=0;i<d;i++)rows.push(pair(0,1<<i));return rows;
    }
    return {n,d,N,mask,identity,pair,A,B,mul,mr,polar,sr,projected,polarTable,formRank,quotient,support,randomSpace,outer,inner};
  }
  function fieldChecks(M){
    const {n,mr}=M,mod=[0,3,7,11,19][n],mask=(1<<n)-1;
    function times(a,b){let z=0;while(b){if(b&1)z^=a;b>>>=1;a<<=1;if(a&(1<<n))a^=mod}return z&mask}
    const counts=[];
    for(let r=0;r<n;r++){
      const rows=[];
      for(let i=0;i<n-r;i++)for(let a=0;a<n;a++){
        let mat=0;
        for(let j=0;j<n;j++){let x=1<<j;for(let k=0;k<i;k++)x=times(x,x);const y=times(1<<a,x);for(let k=0;k<n;k++)if(y&(1<<k))mat|=1<<(k*n+j)}
        rows.push(mat);
      }
      check(rank(rows)===n*(n-r),"MRD dimension");
      let min=n+1,count=0;for(const x of span(rows)){if(x){min=Math.min(min,mr(x));count++}}
      check(min===r+1,"MRD minimum rank");
      counts.push({maxExcludedRank:r,dimension:rows.length,nonzero:count,minRank:min});
    }
    return counts;
  }
  const records=[];
  for(let n=1;n<=4;n++){
    const M=model(n),{d,N,identity,pair,A,B,mr,sr,projected,polarTable,formRank,quotient,support,randomSpace,outer,inner}=M;
    const matrixCounts=Array(n+1).fill(0);for(let x=0;x<=M.mask;x++)matrixCounts[mr(x)]++;
    let cumulative=0;
    const structured=[];
    for(let c=0;c<=n;c++){
      cumulative+=matrixCounts[c];
      const h=n*(n-c),a=outer(c),b=inner(c);
      const ta=polarTable(a),tb=polarTable(b),qa=quotient(ta),qb=quotient(tb);
      check(a.length===N-h&&b.length===N-h,"codimension witness");
      const outerSlice=sr(a,pair(identity,0));
      let partialI=0;for(let i=n-c;i<n;i++)partialI|=1<<(i*n+i);
      const innerSlice=sr(b,pair(partialI,partialI));
      check(outerSlice===n*c,"outer witness slice");
      check(innerSlice===2*n*c-c*c,"inner witness slice");
      check(qa===(c===0?0:d+n*c),"outer quotient");
      check(qb===2*n*c&&formRank(tb,identity)===qb,"inner coherent exact");
      for(let trial=0;trial<32;trial++){
        const sample=rows=>rows.reduce((z,x)=>((rand()&1)?z^x:z)>>>0,0);
        const p=sample(a),q=sample(b);
        check(sr(a,p)<=n*c,"outer slice upper");
        const ra=mr(A(q)),rb=mr(B(q)&(M.mask^(2**(n*(n-c))-1)));
        check(sr(b,q)===n*(ra+rb)-ra*rb,"inner rank formula");
      }
      if(n<=2){
        check(Math.max(...span(a).map(q=>sr(a,q)))===outerSlice,"exhaustive outer slice");
        check(Math.max(...span(b).map(q=>sr(b,q)))===innerSlice,"exhaustive inner slice");
      }
      const expectedSupport=cumulative*2**(n*c);
      let observedOuter=null,observedInner=null;
      if(n<=3){
        observedOuter=support(ta,qa);observedInner=support(tb,qb);
        check(observedOuter===expectedSupport&&observedInner===2**qb,"phase-frequency support");
      }
      const outerLower=Math.ceil(Math.log2(expectedSupport));
      if(c===n-1&&n>=2)check(outerLower===d+n*c,"one-column exact cost");
      structured.push({c,h,outerSlice,innerSlice,outerQuotient:qa,innerQuotient:qb,outerSupport:expectedSupport,observedOuter,observedInner,outerCoherentLower:outerLower,innerCoherentExact:qb});
    }
    let sampled=0,fullRank=0,projectionChecks=0,frequencyChecks=0;
    const sampleByH=[];
    for(let h=0;h<=N;h++){
      let worstFound=d;
      for(let trial=0;trial<8;trial++){
        const rows=randomSpace(N-h),{pure,reps}=projected(rows),hA=d-pure.length,hB=d-reps.length;
        check(hA+hB===h,"projection codim sum");
        let target=Math.ceil(reps.length/n),q=0;
        for(const x of span(reps)){if(mr(B(x))>=target){q=x;break}}
        check(mr(B(q))>=target,"anticode witness");
        const found=sr(rows,q);
        check(found>=Math.max(0,n*target-hA),"pure projection lower");
        check(found>=Math.max(0,d-h),"global floor");
        projectionChecks++;
        let best=found;
        if(hB<n&&h+hA<=n){
          let complete=false;
          for(const a of span(pure)){if(sr(rows,(q^a)>>>0)===d){complete=true;best=d;break}}
          check(complete,"full slice condition");fullRank++;
        }
        const table=polarTable(rows),r=formRank(table,identity),t=quotient(table);
        check(r%2===0&&r>=Math.max(0,2*(d-h))&&t>=r,"symplectic restriction");
        if(n<=2){const S=support(table,t);check(S>=2**r&&S<=2**t,"phase support bracket");frequencyChecks++}
        worstFound=Math.min(worstFound,best);sampled++;
      }
      sampleByH.push({h,worstConstructedSlice:worstFound});
    }
    records.push({n,MRD:fieldChecks(M),matrixRankCounts:matrixCounts,structured,sampled,projectionChecks,fullRank,frequencyChecks,sampleByH});
  }
  return {status:"CCG02_EXACT_STRUCTURED_AND_SAMPLED_PASS",seed:"0x9e3779b9",records};
}

console.log(JSON.stringify(runCCG02(), null, 2));
