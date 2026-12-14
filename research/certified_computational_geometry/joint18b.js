"use strict";
// CCG-18B: generic finite calendar dominance; no dependencies.
function run18b(){
  "use strict";
  const INF=Infinity, assert=(p,m)=>{if(!p)throw Error(m);};
  const op=(m,t)=>t>0&&t%m.P===0, done=q=>q<=-2;
  // Backward per-unit surplus price. Terminal inventory has zero value.
  function prices(m){
    const k=Array(m.T+1).fill(0);
    for(let t=m.T-1;t>=0;t--)k[t]=op(m,t)?
      Math.max(m.V,Math.min(m.D,m.M+k[t+1])):m.M+k[t+1];
    return k;
  }
  function warmBound(m,k,t,hi,lo){
    let j=0,v=0;
    for(let u=t;u<m.T;u++)if(op(m,u)){
      j++;
      if(lo+j>=m.W)break;
      if(hi+j>=m.W)v+=m.B*k[u];
    }
    return v;
  }
  function bound(m,k,t,xh,ah,xl,al){
    assert(xh>=xl&&ah>=al,"unordered inventory/age");
    return (xh-xl)*k[t]+warmBound(m,k,t,ah,al);
  }
  // Independent exhaustive fixed-demand continuation oracle. Includes
  // arbitrary initial bank states, not just states reached from empty.
  function bankOracle(m,t,x,a,d){
    if(t===m.T)return 0;
    const demand=d[t];
    if(!op(m,t))return x<demand?INF:m.M*(x-demand)+bankOracle(m,t+1,x-demand,a,d);
    let best=INF;
    for(const on of [0,1]){
      const age=on?Math.min(m.W,a+1):0;
      const raw=x+(on&&age===m.W?m.B:0),y=Math.min(m.H,raw);
      const charge=m.O*on+(on&&a===0?m.S:0)+m.V*(raw-y);
      for(let discard=0;discard<=y-demand;discard++){
        const r=y-discard-demand;
        best=Math.min(best,charge+m.D*discard+m.M*r+bankOracle(m,t+1,r,age,d));
      }
    }
    return best;
  }
  const checks={bankFixtures:0,orderedPairs:0,feasibleLowPairs:0,infeasibleLowPairs:0,
    strictRichCostIncreases:0,strictRichCostDecreases:0,upperBoundEqualities:0,positiveWarmBounds:0,
    maxBoundSlack:0,gridCases:0,gridFeasible:0,gridInfeasible:0,replayedWitnesses:0,
    independentSchedules:0,independentLegalSchedules:0,independentDemandTraces:0};
  const priceProfiles=[
    {O:1,S:3,M:1,V:0,D:0},{O:0,S:0,M:2,V:5,D:1},
    {O:2,S:4,M:1,V:1,D:9},{O:0,S:1,M:0,V:4,D:0},
    {O:1,S:0,M:0,V:0,D:7},{O:0,S:0,M:3,V:2,D:2}
  ];
  for(const p of priceProfiles)for(const P of [1,2,3])for(const W of [1,2,3])
  for(const B of [1,2])for(const t of [0,1,2]){
    const m={...p,P,W,B,H:2,T:t+3,J:2},k=prices(m);
    for(let u=0;u<27;u++){
      const d=Array(t).fill(0).concat([u%3,Math.floor(u/3)%3,Math.floor(u/9)]);
      const vals=Array.from({length:3},(_,x)=>Array.from({length:W+1},(_,a)=>bankOracle(m,t,x,a,d)));
      checks.bankFixtures++;
      for(let xl=0;xl<=2;xl++)for(let xh=xl;xh<=2;xh++)
      for(let al=0;al<=W;al++)for(let ah=al;ah<=W;ah++){
        const lo=vals[xl][al],hi=vals[xh][ah],b=bound(m,k,t,xh,ah,xl,al);
        checks.orderedPairs++;
        if(lo===INF){checks.infeasibleLowPairs++;continue;}
        checks.feasibleLowPairs++;
        assert(hi<=lo+b,"bank surplus bound violation "+JSON.stringify({m,t,d,xl,xh,al,ah,lo,hi,b}));
        if(hi>lo)checks.strictRichCostIncreases++;
        if(hi<lo)checks.strictRichCostDecreases++;
        if(hi===lo+b)checks.upperBoundEqualities++;
        if(warmBound(m,k,t,ah,al)>0)checks.positiveWarmBounds++;
        checks.maxBoundSlack=Math.max(checks.maxBoundSlack,lo+b-hi);
      }
    }
  }
  const witnesses=[
    {name:"surplus_cost_tight_no_opportunity",m:{T:3,P:4,H:2,W:1,B:1,J:1,O:0,S:0,M:3,V:0,D:0},t:0,d:[0,0,0],lo:[0,0],hi:[1,0],expect:[0,9,9]},
    {name:"reverse_feasibility_cliff",m:{T:1,P:2,H:1,W:1,B:1,J:1,O:0,S:0,M:0,V:0,D:0},t:0,d:[1],lo:[0,0],hi:[1,0],expect:[INF,0,0]},
    {name:"reverse_cost_unbounded_family_sample",m:{T:2,P:1,H:1,W:1,B:1,J:1,O:1000000,S:0,M:0,V:0,D:0},t:1,d:[0,1],lo:[0,0],hi:[1,0],expect:[1000000,0,0]},
    {name:"warm_age_can_hurt",m:{T:3,P:1,H:1,W:2,B:1,J:1,O:0,S:0,M:1,V:2,D:2},t:1,d:[0,0,1],lo:[0,0],hi:[0,1],expect:[0,1,2]}
  ].map(({name,m,t,d,lo,hi,expect})=>{
    const k=prices(m),a=bankOracle(m,t,...lo,d),b=bankOracle(m,t,...hi,d),ub=bound(m,k,t,...hi,...lo);
    assert(a===expect[0]&&b===expect[1]&&ub===expect[2],"witness mismatch "+name+" "+[a,b,ub]);
    return {name,m,t,d,lo,hi,loCost:Number.isFinite(a)?a:"infeasible",hiCost:b,upper:ub,k};
  });
  // Independent absolute start-vector enumeration and fixed-demand oracle.
  function ledger(m,s){
    const n=m.d.length,finish=s.map((v,i)=>v+m.d[i]);
    if(s.length!==n||s.some((v,i)=>!Number.isInteger(v)||v<m.release[i]||finish[i]>m.T))return null;
    for(const [i,j,l] of m.edges)if(finish[i]+l>s[j])return null;
    const demand=Array(m.T).fill(0),width=Array(m.T).fill(0);
    for(let i=0;i<n;i++)if(m.magic[i])demand[s[i]]++;
    for(const [i,j,w] of m.intervals)for(let t=s[i];t<finish[j];t++)width[t]+=w;
    if(demand.some(v=>v>m.J)||width.some(v=>v>m.cap))return null;
    return {demand,area:width.reduce((a,b)=>a+b,0)};
  }
  function independent(m){
    const n=m.d.length,s=Array(n).fill(0),cache=new Map();let best=INF;
    function rec(i){
      if(i===n){
        checks.independentSchedules++;
        const l=ledger(m,s);if(!l)return;
        checks.independentLegalSchedules++;
        const key=l.demand.join(",");
        if(!cache.has(key)){checks.independentDemandTraces++;cache.set(key,bankOracle(m,0,0,0,l.demand));}
        best=Math.min(best,cache.get(key)+m.lambda*l.area);return;
      }
      let lb=m.release[i];
      for(const [u,v,l] of m.edges)if(v===i)lb=Math.max(lb,s[u]+m.d[u]+l);
      for(let t=lb;t+m.d[i]<=m.T;t++){s[i]=t;rec(i+1);}
    }
    rec(0);return best;
  }
  const modes=["none","inventory","inventory_warm","progress"];
  const metrics=Object.fromEntries(modes.map(s=>[s,{expanded:0,transitions:0,pruned:0,comparisons:0,peak:0,rawPeak:0}]));
  function sameStarted(a,b){return a.every((v,i)=>(v===-1)===(b[i]===-1));}
  function progresses(a,b){return sameStarted(a,b)&&a.every((v,i)=>v===-1||v<=b[i]);}
  // Keep one representative of mutually dominating labels using a stable index.
  // Pairwise dominance implies an actual kept label can replace all removed ones:
  // the cost certificate is a preorder for the same task vector/started set,
  // or more generally follows via transitivity of the continuation-cost relation.
  // Sequential removal below always has a currently live witness.
  function prune(m,k,t,map,mode,met){
    if(mode==="none")return map;
    const rows=[...map.entries()],groups=new Map(),removed=new Set();
    for(let i=0;i<rows.length;i++){
      const v=rows[i][1];
      const g=mode==="progress"?v.z.map(q=>q===-1?0:1).join(""):v.z.join(",");
      if(!groups.has(g))groups.set(g,[]);groups.get(g).push(i);
    }
    for(const group of groups.values()){
      for(const i of group){
        if(removed.has(i))continue;
        const lo=rows[i][1];
        for(const j of group){
          if(i===j||removed.has(j))continue;
          const hi=rows[j][1];
          if(hi.x<lo.x||hi.a<lo.a||(mode==="inventory"&&hi.a!==lo.a))continue;
          if(mode==="progress"&&!progresses(hi.z,lo.z))continue;
          met.comparisons++;
          if(hi.c+bound(m,k,t,hi.x,hi.a,lo.x,lo.a)<=lo.c){removed.add(i);break;}
        }
      }
    }
    met.pruned+=removed.size;
    return new Map(rows.filter((_,i)=>!removed.has(i)));
  }
  function solve(m,mode){
    const met=metrics[mode],n=m.d.length,L=Math.max(0,...m.edges.map(e=>e[2])),k=prices(m);
    const key=(z,x,a)=>z.join(",")+"|"+x+"|"+a;
    const init={z:Array(n).fill(-1),x:0,a:0,c:0,s:Array(n).fill(-1),p:[]};
    let layer=new Map([[key(init.z,0,0),init]]);
    for(let t=0;t<m.T;t++){
      met.expanded+=layer.size;met.peak=Math.max(met.peak,layer.size);
      const next=new Map();
      for(const v of layer.values()){
        const eligible=[];
        for(let i=0;i<n;i++)if(v.z[i]===-1&&t>=m.release[i]&&t+m.d[i]<=m.T&&
          m.edges.every(([u,j,l])=>j!==i||v.z[u]<=-2-l))eligible.push(i);
        for(let mask=0;mask<(1<<eligible.length);mask++){
          const z=v.z.slice(),s=v.s.slice();let demand=0;
          for(let j=0;j<eligible.length;j++)if(mask&(1<<j)){
            const i=eligible[j];z[i]=m.d[i];s[i]=t;demand+=m.magic[i];
          }
          if(demand>m.J)continue;
          let width=0;
          for(const [i,j,w] of m.intervals)if(z[i]!==-1&&!done(z[j]))width+=w;
          if(width>m.cap)continue;
          const nz=z.map(q=>q===-1?-1:q>1?q-1:q===1?-2:Math.max(-2-L,q-1));
          function put(x,a,c,action){
            if(x<demand)return;
            const r=x-demand,total=v.c+c+m.M*r+m.lambda*width,id=key(nz,r,a);
            met.transitions++;
            if(!next.has(id)||total<next.get(id).c)next.set(id,{z:nz,x:r,a,c:total,s,p:v.p.concat([action])});
          }
          if(!op(m,t)){put(v.x,v.a,0,null);continue;}
          for(const on of [0,1]){
            const a=on?Math.min(m.W,v.a+1):0,raw=v.x+(on&&a===m.W?m.B:0),y=Math.min(raw,m.H);
            const c=m.O*on+(on&&v.a===0?m.S:0)+m.V*(raw-y);
            for(let keep=demand;keep<=y;keep++)put(keep,a,c+m.D*(y-keep),[on,y-keep]);
          }
        }
      }
      met.rawPeak=Math.max(met.rawPeak,next.size);
      layer=prune(m,k,t+1,next,mode,met);
    }
    met.peak=Math.max(met.peak,layer.size);
    let best=null;
    for(const v of layer.values())if(v.z.every(done)&&(!best||v.c<best.c))best=v;
    return best;
  }
  function replay(m,v){
    const l=ledger(m,v.s);assert(l&&v.p.length===m.T,"invalid schedule");
    let x=0,a=0,c=m.lambda*l.area;
    for(let t=0;t<m.T;t++){
      if(op(m,t)){
        const [on,discard]=v.p[t];assert(on===0||on===1,"activation");
        if(on){c+=m.O+(a===0?m.S:0);a=Math.min(m.W,a+1);if(a===m.W)x+=m.B;}else a=0;
        if(x>m.H){c+=m.V*(x-m.H);x=m.H;}
        assert(Number.isInteger(discard)&&discard>=0&&discard<=x,"discard");
        x-=discard;c+=m.D*discard;
      }else assert(v.p[t]===null,"factory phase");
      x-=l.demand[t];assert(x>=0,"inventory");c+=m.M*x;
    }
    assert(c===v.c,"ledger cost");checks.replayedWitnesses++;
  }
  const profiles=[
    {P:2,B:2,H:2,J:1,W:1,O:2,S:3,M:1,V:2,D:1,lambda:1},
    {P:1,B:1,H:2,J:2,W:2,O:1,S:4,M:2,V:1,D:3,lambda:2}
  ],pairs=[[0,1],[0,2],[1,2]];
  for(let e=0;e<8;e++)for(let magic=0;magic<8;magic++)for(let lag=0;lag<2;lag++)
  for(let dur=0;dur<2;dur++)for(let f=0;f<2;f++)for(const cap of [2,6]){
    const edges=pairs.flatMap(([i,j],q)=>e&(1<<q)?[[i,j,lag*(1+q%2)]]:[]);
    const m={...profiles[f],T:6,cap,d:[1,1+dur,1],release:[0,0,1],
      magic:[0,1,2].map(i=>(magic>>i)&1),edges,
      intervals:[[0,0,1],[1,1,1],[2,2,1],...edges.map(([i,j])=>[i,j,1])]};
    const exact=independent(m);checks.gridCases++;
    if(exact===INF)checks.gridInfeasible++;else checks.gridFeasible++;
    for(const mode of modes){
      const v=solve(m,mode);
      assert((v?v.c:INF)===exact,"joint optimum mismatch "+JSON.stringify({mode,m,exact,v}));
      if(v)replay(m,v);
    }
  }
  return {status:"CCG18B_GENERIC_DOMINANCE_PASS",checks,metrics,witnesses,
    scope:"Generic deterministic fixed-horizon task scheduling; independent fixed-demand and absolute-start exhaustive oracles.",
    limitations:["Upper one-sided surplus bound, not an exact marginal value.","No scalable full-size experiment, hardware, coherent simulation, or Lean proof."]};
}
if (typeof module !== "undefined" && require.main === module) console.log(JSON.stringify(run18b(),null,2));
