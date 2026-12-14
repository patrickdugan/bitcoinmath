"use strict";
// Recheck occupied stock across the longest demand-free interval.
function idle15(rows){
 const ck=(x,m)=>{if(!x)throw Error(m)};
 return rows.map(x=>{
  const y=x.choices.find(z=>z.name==="warm").best,p=x.profile,bs={};
  for(const k of ["A","B"]){
   const t=x.traces[k],z=y[k],delay=y.liveDelay,issues=t.issues.map(([u,n])=>[u+delay,n]),end=t.end+delay;
   const points=[0,...issues.map(a=>a[0]),end];let best=[0,0];
   for(let i=1;i<points.length;i++)if(points[i]-points[i-1]>best[1]-best[0])best=[points[i-1],points[i]];
   let stock=0,age=0,ptr=0,ix=0,area=0,total=0,stockAtStart=null,stockAtEnd=null;
   for(let j=0;j<=end;j++){
    if(j>0&&j%p.period===0){const n=j/p.period;while(ix<z.runs.length&&z.runs[ix][1]<n)ix++;const on=ix<z.runs.length&&z.runs[ix][0]<=n;age=on?Math.min(2,age+1):0;if(age===2)stock=Math.min(p.capacity,stock+p.batch);}
    if(ptr<issues.length&&issues[ptr][0]===j){stock-=issues[ptr++][1];ck(stock>=0,"infeasible ledger")}
    if(j===best[0])stockAtStart=stock;if(j===best[1]-1)stockAtEnd=stock;
    if(j>=best[0]&&j<best[1])area+=stock;
    if(j<end)total+=stock;
   }
   ck(total===z.area&&ptr===issues.length,"area mismatch");
   bs[k]={area:z.area,largestDemandGap:best,gapArea:area,stockAtStart,stockAtEnd};
  }
  return{label:x.label,policy:x.policy,cycles:y.liveCycles,cost:y.cost,occupied:y.A.area+y.B.area+y.prep.area,banks:bs};
 });
}
if(require.main===module)console.log(JSON.stringify(idle15([require("./activation15_r8_n32_fifo.json"),require("./activation15_r8_n32_quarter.json")]),null,2));
module.exports=idle15;
