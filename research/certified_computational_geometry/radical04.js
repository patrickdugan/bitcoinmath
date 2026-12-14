"use strict";
// CCG-04 exact GF(2) radical and expansion checks; Node.js 18+.
function radicalChecks(){
 const check=(x,m)=>{if(!x)throw Error(m)};
 const bit=i=>(1<<i)>>>0;
 function basis(xs,N){
   const piv=new Uint32Array(N),out=[];
   for(let x of xs){x>>>=0;while(x){const i=31-Math.clz32(x);if(piv[i])x=(x^piv[i])>>>0;else{piv[i]=x;out.push(x);break}}}
   return {piv,out,rank:out.length};
 }
 function parity(x){x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1}
 function kernel(xs,N){
   const {piv,rank}=basis(xs,N),rows=[];
   for(let j=0;j<N;j++)if(!piv[j]){
     let x=bit(j);
     for(let i=0;i<N;i++)if(piv[i]&&parity(piv[i]&x))x=(x^bit(i))>>>0;
     check(xs.every(a=>parity(a&x)===0),"kernel");
     rows.push(x);
   }
   check(rows.length===N-rank,"nullity");
   return rows;
 }
 let rng=0x812fd039;
 function rand(){rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return rng>>>0}
 function model(n){
   const d=n*n,N=2*d,mask=(1<<d)-1,full=N===32?0xffffffff:2**N-1,rowMask=(1<<n)-1;
   const pair=(a,b)=>(a|(b<<d))>>>0,A=x=>x&mask,B=x=>x>>>d;
   function mul(a,b){let out=0;for(let i=0;i<n;i++){let z=0,x=(a>>>(i*n))&rowMask;for(let j=0;j<n;j++)if(x&(1<<j))z^=(b>>>(j*n))&rowMask;out|=z<<(i*n)}return out}
   const raw=(p,q)=>mul(A(p),B(q))^mul(A(q),B(p));
   const tab=n<=2?Array.from({length:2**N},(_,p)=>Uint8Array.from({length:2**N},(_,q)=>raw(p,q))):null;
   const polar=tab?(p,q)=>tab[p][q]:raw;
   function equations(rows){
     const E=[];
     for(const q of rows){
       const v=new Uint32Array(d);
       for(let i=0;i<rows.length;i++){let z=polar(rows[i],q);while(z){let k=31-Math.clz32(z);v[k]=(v[k]|bit(i))>>>0;z^=bit(k)}}
       E.push(...v);
     }
     return E;
   }
   function radical(rows,withClosure){
     const E=equations(rows),r=rows.length-basis(E,rows.length).rank;
     if(!withClosure)return {r};
     const K=kernel(E,rows.length),R=K.map(x=>rows.reduce((a,b,i)=>(x&bit(i))?(a^b)>>>0:a,0));
     check(R.every(p=>rows.every(q=>polar(p,q)===0)),"radical witness");
     const closure=[];
     for(let i=0;i<d;i++)for(const p of R)closure.push(pair(mul(bit(i),A(p)),mul(B(p),bit(i))));
     const c=basis(closure,N).rank,H=N-rows.length;
     check(c>=n*Math.ceil(r/n)&&c<=H,"module expansion");
     return {r,c};
   }
   function spaces(k,visit){
     for(let p=0;p<2**N;p++){const piv=[];for(let i=0;i<N;i++)if(p&bit(i))piv.push(i);if(piv.length!==k)continue;
       const rows=piv.map(bit),free=[];for(let i=0;i<k;i++)for(let j=piv[i]+1;j<N;j++)if(!(p&bit(j)))free.push([i,j]);
       function rec(t){if(t===free.length){visit(rows);return}rec(t+1);const [i,j]=free[t];rows[i]=(rows[i]^bit(j))>>>0;rec(t+1);rows[i]=(rows[i]^bit(j))>>>0}rec(0)}
   }
   function gaussian(k){let a=[1];for(let i=1;i<=N;i++){let b=[];for(let j=0;j<=i;j++)b.push((a[j-1]||0)+2**j*(a[j]||0));a=b}return a[k]}
   function random(k){let rows=[];while(rows.length<k)rows=basis([...rows,(rand()&full)>>>0],N).out;return rows}
   function witness(H){
     if(H>=d)return Array.from({length:N-H},(_,i)=>pair(bit(i),0));
     const k=Math.floor(H/n),j=H%n,rows=[];
     for(let i=0;i<n;i++)for(let z=k;z<n;z++)rows.push(pair(bit(i*n+z),0));
     for(let i=0;i<d;i++)rows.push(pair(0,bit(i)));
     return rows.slice(j);
   }
   return {n,d,N,radical,spaces,gaussian,random,witness};
 }
 const result=[];
 for(let n=1;n<=4;n++){
   const M=model(n),{d,N,radical,spaces,gaussian,random,witness}=M;
   const records=[];
   let exhaustiveCount=0,sampledCount=0;
   for(let H=0;H<=N;H++){
     const upper=Math.min(n*Math.floor(H/n),N-H);
     let count=0,max=0,distribution={};
     function visit(rows){const {r}=radical(rows,n>2);check(r<=upper,"rounded radical");max=Math.max(max,r);count++;distribution[r]=(distribution[r]||0)+1}
     if(n<=2){spaces(N-H,visit);check(count===gaussian(N-H),"Gaussian enumeration");exhaustiveCount+=count;check(max===upper,"exhaustive extremum")}
     else {for(let trial=0;trial<16;trial++)visit(random(N-H));sampledCount+=count}
     const w=witness(H);check(w.length===N-H,"witness dimension");const {r,c}=radical(w,true);check(r===upper,"matching witness");
     records.push({H,count,maxObservedRadical:max,upper,extremalWitness:r,closureDimension:c,minQuotient:N-H-r,distribution});
   }
   result.push({n,exhaustiveCount,sampledCount,records});
 }
 return {status:"CCG04_ROUNDED_RADICAL_PASS",seed:"0x812fd039",exhaustive:result.reduce((a,x)=>a+x.exhaustiveCount,0),sampled:result.reduce((a,x)=>a+x.sampledCount,0),extremizers:result.reduce((a,x)=>a+x.records.length,0),result};
}
console.log(JSON.stringify(radicalChecks(),null,2));
