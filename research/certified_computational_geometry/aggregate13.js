"use strict";
// Rebuild the complete CCG-13 receipt from checked sharded executions.
function aggregate(api,read){
  const ck=(c,m)=>{if(!c)throw Error(m)};
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const small=read("ccg13_tests_small.json"),large=read("ccg13_tests_large.json");
  ck(small.status==="CCG13_TESTS_PASS"&&large.status===small.status&&equal(small.gadget,large.gadget),"coherent shards");
  const channels=[...small.channels,...large.channels];
  const groups=["ccg13_r8_n8","ccg13_r8_n16","ccg13_r16_n16","ccg13_r8_n32","ccg13_r16_n32"].map(x=>read(x+".json"));
  const shards=["refs","plain","fan","other"].map(x=>read("ccg13_r8_n64_"+x+".json"));
  const last=shards.flatMap(x=>x.rows);
  groups.push({status:"CCG13_RESOURCE_PASS",r:8,N:64,w:42,part:"all",rows:last,selected:api.selectRows(last)});
  const rows=groups.flatMap(x=>x.rows),selected=groups.flatMap(x=>x.selected);
  for(const g of groups){
    ck(g.status==="CCG13_RESOURCE_PASS"&&g.rows.length===19&&new Set(g.rows.map(x=>x.label)).size===19,"complete resource group");
    ck(equal(g.selected,api.selectRows(g.rows)),"selection replay");
    for(const row of g.rows){ck(row.r===g.r&&row.N===g.N&&row.w===g.w&&row.resources.length===2,"row mismatch");for(const p of row.resources){ck(p.depth<=p.originalDepth&&p.intervals.length===3,"schedule/resource accounting")}}
  }
  ck(channels.length===152&&channels.every(x=>x.garbage===0&&Math.abs(x.fidelity-x.expected)<1e-9&&Math.abs(x.mass-1)<1e-9&&x.measureErr<1e-10),"channel regression");
  const count={channels:channels.length,localOutcomes:channels.reduce((a,x)=>a+x.local,0),resourceRows:rows.length,intervals:rows.flatMap(x=>x.resources).flatMap(x=>x.intervals).length,widthSelections:selected.length};
  ck(count.resourceRows===114&&count.intervals===684,"sweep size");
  return{status:"CCG13_DAG_ROUTE_PASS",gadget:small.gadget,channels,rows,selected,counts:count};
}
const B=require("./compiler08.js")(),C=require("./compiler09.js")(B),D=require("./compiler10.js")(B,C),E=require("./compiler11.js")(B,D),J=require("./compiler12.js")(B,D,E),api=require("./compiler13.js")(B,D,E,J);
if(require.main===module)console.log(JSON.stringify(aggregate(api,n=>require("./"+n)),null,2));
module.exports=aggregate;
