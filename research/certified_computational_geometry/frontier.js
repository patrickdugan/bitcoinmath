"use strict";

// Exhaustive finite-field checks for CCG-01. Node.js 18+, no dependencies.
function study(n) {
  const d=n*n, N=2*d, mask=(1<<d)-1, size=1<<N;
  function mul(a,b){
    let z=0;
    for(let i=0;i<n;i++)for(let j=0;j<n;j++){
      let v=0;
      for(let k=0;k<n;k++)v^=((a>>(i*n+k))&1)&((b>>(k*n+j))&1);
      z|=v<<(i*n+j);
    }
    return z;
  }
  const prod=Array.from({length:1<<d},(_,a)=>Array.from({length:1<<d},(_,b)=>mul(a,b)));
  const polar=Array.from({length:size},(_,p)=>Uint8Array.from({length:size},(_,q)=>prod[p&mask][q>>d]^prod[q&mask][p>>d]));
  function span(rows){
    let s=[0];
    for(const r of rows){let l=s.length;for(let i=0;i<l;i++)s.push(s[i]^r)}
    return s;
  }
  function rank(rows,q){
    let piv=new Int32Array(d),r=0;
    for(const p of rows){
      let x=polar[p][q];
      while(x){
        let i=31-Math.clz32(x);
        if(piv[i])x^=piv[i];
        else{piv[i]=x;r++;break}
      }
    }
    return r;
  }
  function maxRank(rows){
    let r=0,arg=0;
    for(const q of span(rows)){
      let x=rank(rows,q);
      if(x>r){r=x;arg=q;if(r===d)break}
    }
    return [r,arg];
  }
  // Unique RREF bases, low-bit pivot order. A row can have free entries
  // only to the right of its pivot and outside all pivot columns.
  function spaces(k,visit){
    for(let p=0;p<size;p++){
      if(p.toString(2).replace(/0/g,"").length!==k)continue;
      const piv=[];
      for(let i=0;i<N;i++)if(p&(1<<i))piv.push(i);
      const rows=piv.map(i=>1<<i),free=[];
      for(let i=0;i<k;i++)for(let j=piv[i]+1;j<N;j++)if(!(p&(1<<j)))free.push([i,j]);
      function rec(t){
        if(t===free.length){visit(rows);return}
        rec(t+1);
        const [i,j]=free[t];
        rows[i]^=1<<j;rec(t+1);rows[i]^=1<<j;
      }
      rec(0);
    }
  }
  function gaussian(k){
    let a=[1];
    for(let m=1;m<=N;m++){
      let b=[];
      for(let j=0;j<=m;j++)b.push((a[j-1]||0)+(2**j)*(a[j]||0));
      a=b;
    }
    return a[k];
  }
  const records=[];let cumulative=d;
  for(let h=0;h<=N;h++){
    let min=d+1,count=0,witness=null,distribution=Array(d+1).fill(0);
    spaces(N-h,rows=>{
      count++;
      let [r,q]=maxRank(rows);
      distribution[r]++;
      if(r<min){min=r;witness={basis:[...rows],q}}
    });
    if(count!==gaussian(N-h))throw Error("Gaussian count mismatch");
    // Independent extremizer verification using full image sets, not elimination.
    const points=span(witness.basis);
    let exact=0;
    for(const q of points){
      const outputs=new Set(points.map(p=>polar[p][q]));
      exact=Math.max(exact,Math.log2(outputs.size));
    }
    if(exact!==min)throw Error("extremal witness verification failed");
    if(Math.log2(new Set(points.map(p=>polar[p][witness.q])).size)!==min)
      throw Error("maximizing slice witness failed");
    cumulative=Math.min(cumulative,min);
    const track19=Math.max(0,n-Math.floor(Math.sqrt(h)))**2;
    if(cumulative<track19)throw Error("Track19 lower bound violated");
    if(n>=2&&h===1&&min!==d)throw Error("hyperplane theorem violated");
    if(n>=2&&h<d&&min<2)throw Error("nontrivial slice theorem violated");
    records.push({h,count,minExact:min,minAtMost:cumulative,track19,distribution,witness});
  }
  return {n,totalSubspaces:records.reduce((s,r)=>s+r.count,0),records};
}

function run(){
  const results=[study(1),study(2)];
  const expected=[[1,0,0],[4,4,2,2,0,0,0,0,0]];
  for(let i=0;i<results.length;i++){
    if(JSON.stringify(results[i].records.map(r=>r.minAtMost))!==JSON.stringify(expected[i]))
      throw Error("frontier mismatch");
  }
  return {status:"CCG01_EXACT_FRONTIER_PASS",results};
}

console.log(JSON.stringify(run(), null, 2));
