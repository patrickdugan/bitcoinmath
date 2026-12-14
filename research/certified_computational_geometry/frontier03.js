"use strict";
// CCG-03: Node.js 18+; exact binary subspaces and combinatorial checks.
function runCCG03(){
  const check=(x,m)=>{if(!x)throw Error(m)};
  function basis(xs,N){const piv=new Uint32Array(N),out=[];for(let x of xs){x>>>=0;while(x){const i=31-Math.clz32(x);if(piv[i])x=(x^piv[i])>>>0;else{piv[i]=x;out.push(x);break}}}return out}
  function span(rows){const a=[0];for(const r of rows){let l=a.length;for(let i=0;i<l;i++)a.push((a[i]^r)>>>0)}return a}
  function model(n){
    const d=n*n,N=2*d,mask=(1<<d)-1,rowMask=(1<<n)-1;
    function mul(a,b){let z=0;for(let i=0;i<n;i++){let w=0,x=(a>>>(i*n))&rowMask;for(let j=0;j<n;j++)if(x&(1<<j))w^=(b>>>(j*n))&rowMask;z|=w<<(i*n)}return z}
    function parity(x){x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1}
    const pair=(a,b)=>(a|(b<<d))>>>0,A=x=>x&mask,B=x=>x>>>d;
    const P=(p,q)=>mul(A(p),B(q))^mul(A(q),B(p));
    const table=rows=>rows.map(p=>rows.map(q=>P(p,q)));
    function form(T,f){return T.map(row=>row.reduce((a,x,j)=>(a|(parity(f&x)<<j))>>>0,0))}
    const Tspan=(x,F)=>pair(mul(F,A(x)),mul(B(x),F));
    function closureDim(R){let rows=[];for(let i=0;i<d;i++)for(const r of R)rows.push(Tspan(r,1<<i));return basis(rows,N).length}
    function support(rows){const T=table(rows),t=rows.length,S=new Set([0]),dual=[];for(let f=0;f<=mask;f++){const fr=form(T,f);dual.push(...fr);for(const x of span(basis(fr,t)))S.add(x)}const D=basis(dual,t);return {K:S.size,t:D.length,rd:t-D.length}}
    function spaces(k,visit){
      for(let p=0;p<2**N;p++){const piv=[];for(let i=0;i<N;i++)if(p&(1<<i))piv.push(i);if(piv.length!==k)continue;
        const rows=piv.map(i=>1<<i),free=[];for(let i=0;i<k;i++)for(let j=piv[i]+1;j<N;j++)if(!(p&(1<<j)))free.push([i,j]);
        function rec(t){if(t===free.length){visit(rows);return}rec(t+1);const [i,j]=free[t];rows[i]^=1<<j;rec(t+1);rows[i]^=1<<j}rec(0)}
    }
    function gaussian(k){let a=[1];for(let i=1;i<=N;i++){const b=[];for(let j=0;j<=i;j++)b.push((a[j-1]||0)+2**j*(a[j]||0));a=b}return a[k]}
    function innerExtra(k,j){let rows=[];for(let i=0;i<n;i++)for(let z=k;z<n;z++)rows.push(pair(1<<(i*n+z),0));for(let i=0;i<d;i++)rows.push(pair(0,1<<i));return rows.slice(j)}
    return {n,d,N,mask,pair,A,B,P,table,form,Tspan,closureDim,support,spaces,gaussian,innerExtra};
  }
  const exhaustive=[];
  for(let n=1;n<=2;n++){
    const M=model(n),{d,N,support,spaces,gaussian}=M;const records=[];let minBudget=N;
    for(let h=0;h<=N;h++){
      let count=0,minK=Infinity,minCost=N+1,equality=0,classification=0,dist={};
      spaces(N-h,rows=>{
        count++;const {K,rd}=support(rows),cost=Math.ceil(Math.log2(K)),floor=Math.max(0,2*(d-h));
        check(cost>=floor,"base floor");
        if(h<d&&h%n!==0)check(cost>=floor+1,"strict nonlattice floor");
        if(h<=d&&cost===floor){
          equality++;check(rd===h&&h%n===0,"equality radical/lattice");
          const T=M.table(rows),R=[];
          for(let i=0;i<2**rows.length;i++){let ok=true;for(let j=0;j<rows.length;j++){let z=0;for(let a=0;a<rows.length;a++)if(i&(1<<a))z^=T[a][j];if(z){ok=false;break}}if(ok){let x=0;for(let a=0;a<rows.length;a++)if(i&(1<<a))x^=rows[a];R.push(x>>>0)}}
          const rb=basis(R,N);check(rb.length===h&&M.closureDim(rb)===h,"stable equality radical");
          if(n>=2){check(R.filter(x=>M.A(x)===0).length*R.filter(x=>M.B(x)===0).length===R.length,"split equality radical");classification++}
        }
        minK=Math.min(minK,K);minCost=Math.min(minCost,cost);dist[cost]=(dist[cost]||0)+1;
      });
      check(count===gaussian(N-h),"subspace count");minBudget=Math.min(minBudget,minCost);
      records.push({h,count,minK,minExactCost:minCost,minBudgetCost:minBudget,baseEqualityCount:equality,classificationChecks:classification,costDistribution:dist});
    }
    const expected=n===1?[2,0,0]:[8,7,4,3,0,0,0,0,0];
    check(JSON.stringify(records.map(r=>r.minBudgetCost))===JSON.stringify(expected),"exact n<=2 frontier");
    exhaustive.push({n,records});
  }
  const structured=[];
  for(let n=2;n<=3;n++){const M=model(n);for(let k=0;k<n;k++)for(let j=0;j<n;j++){const h=n*k+j,rows=M.innerExtra(k,j),r=M.support(rows),b=Math.ceil(Math.log2(r.K));check(rows.length===M.N-h,"upper codimension");check(b<=2*n*(n-k)-j,"upper bound");if(j<=1)check(b===2*n*(n-k)-j,"exact adjacent lattice");structured.push({n,k,j,h,K:r.K,quotient:r.t,cost:b})}}
  const instruments=[];
  for(let K=2;K<=10;K++)for(let L=1;L<=K;L++){
    let subsets=0;const one=Array(K).fill(0),two=Array.from({length:K},()=>Array(K).fill(0));
    for(let s=0;s<2**K;s++){const labels=[];for(let i=0;i<K;i++)if(s&(1<<i))labels.push(i);if(labels.length!==L)continue;subsets++;for(const i of labels){one[i]++;for(const j of labels)two[i][j]++}}
    for(let i=0;i<K;i++){check(one[i]*K===subsets*L,"single inclusion");for(let j=0;j<K;j++)if(i!==j)check(two[i][j]*(K-1)===one[i]*(L-1),"pair inclusion")}
    let trials=0;const w=Array(K).fill(0);function rec(i,left){if(i===K-1){w[i]=left;const sumsq=w.reduce((s,x)=>s+x*x,0);check((L-1)*K*K+(K-L)*sumsq>=L*K*(K-1),"fidelity floor");trials++;return}for(let x=0;x<=left;x++){w[i]=x;rec(i+1,left-x)}}
    rec(0,K);instruments.push({K,L,subsets,probabilityVectors:trials});
  }
  return {status:"CCG03_PASS",exhaustive,structured,instruments};
}
console.log(JSON.stringify(runCCG03(),null,2));
