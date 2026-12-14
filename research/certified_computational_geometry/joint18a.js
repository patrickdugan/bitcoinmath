"use strict";
// CCG-18A: generic finite-horizon task scheduling oracle. No external dependencies.
function run18() {
  "use strict";
  const INF = Infinity;
  const assert = (ok, msg) => { if (!ok) throw Error(msg); };
  const opp = (m,t) => t>0 && t%m.P===0;
  const done = z => z<=-2;
  const count = {cases:0, feasible:0, infeasible:0, oracleSchedules:0, oracleLegalSchedules:0, oracleFactoryNodes:0, dpStates:0, dpTransitions:0, witnessReplays:0, maxLayer:0};
  // Independent schedule ledger: absolute start times and half-open intervals.
  function scheduleLedger(m,s) {
    const n=m.d.length, end=s.map((v,i)=>v+m.d[i]);
    if (s.length!==n || s.some((v,i)=>!Number.isInteger(v)||v<m.release[i]||end[i]>m.T)) return null;
    for (const [i,j,l] of m.edges) if (end[i]+l>s[j]) return null;
    const demand=Array(m.T).fill(0), width=Array(m.T).fill(0);
    for (let i=0;i<n;i++) if(m.magic[i]) demand[s[i]]++;
    for (const [i,j,w] of m.intervals)
      for (let t=s[i];t<end[j];t++) width[t]+=w;
    if(demand.some(x=>x>m.J)||width.some(x=>x>m.cap)) return null;
    return {demand,width,area:width.reduce((a,b)=>a+b,0),finish:Math.max(...end)};
  }
  // Independent fixed-trace exhaustive factory history enumeration. No memoization
  // of inventory states, no suffix minima, no use of the joint DP.
  function factoryOracle(m,demand) {
    let best=INF;
    function visit(t,x,a,cost) {
      count.oracleFactoryNodes++;
      if(t===m.T){best=Math.min(best,cost);return;}
      if(!opp(m,t)){
        if(x>=demand[t]) visit(t+1,x-demand[t],a,cost+m.M*(x-demand[t]));
        return;
      }
      for(let on=0;on<=1;on++){
        const age=on?Math.min(m.W,a+1):0;
        const offered=x+(age===m.W?m.B:0);
        const y=Math.min(m.H,offered);
        const opCost=m.O*on+(on&&a===0?m.S:0)+m.V*(offered-y);
        for(let discarded=0;discarded<=y-demand[t];discarded++){
          const remaining=y-discarded-demand[t];
          visit(t+1,remaining,age,cost+opCost+m.D*discarded+m.M*remaining);
        }
      }
    }
    visit(0,0,0,0);
    return best;
  }
  function fixed(m,s){
    const ledger=scheduleLedger(m,s);
    return ledger?factoryOracle(m,ledger.demand)+m.lambda*ledger.area:INF;
  }
  // Enumerate all absolute start vectors in topological vertex order.
  function oracle(m) {
    const n=m.d.length,s=Array(n).fill(0),cache=new Map();
    let best=INF;
    function visit(i){
      if(i===n){
        count.oracleSchedules++;
        const l=scheduleLedger(m,s);
        if(!l)return;
        count.oracleLegalSchedules++;
        const key=l.demand.join(",");
        if(!cache.has(key))cache.set(key,factoryOracle(m,l.demand));
        best=Math.min(best,cache.get(key)+m.lambda*l.area);
        return;
      }
      let lb=m.release[i];
      for(const [u,v,lag] of m.edges)if(v===i)lb=Math.max(lb,s[u]+m.d[u]+lag);
      for(let t=lb;t+m.d[i]<=m.T;t++){s[i]=t;visit(i+1);}
    }
    visit(0);
    return best;
  }
  // Joint calendar DP: -1 unstarted, positive remaining duration,
  // -2-age completed, with the age saturated at the maximum edge lag.
  function joint(m){
    const n=m.d.length,L=Math.max(0,...m.edges.map(e=>e[2]));
    const key=(z,x,a)=>z.join(",")+"|"+x+"|"+a;
    let layer=new Map();
    const init={z:Array(n).fill(-1),x:0,a:0,c:0,s:Array(n).fill(-1),p:[]};
    layer.set(key(init.z,0,0),init);
    for(let t=0;t<m.T;t++){
      count.dpStates+=layer.size;
      count.maxLayer=Math.max(count.maxLayer,layer.size);
      const next=new Map();
      for(const v of layer.values()){
        const eligible=[];
        for(let i=0;i<n;i++)if(v.z[i]===-1&&t>=m.release[i]&&t+m.d[i]<=m.T&&
            m.edges.every(([u,j,l])=>j!==i||v.z[u]<=-2-l))eligible.push(i);
        for(let mask=0;mask<(1<<eligible.length);mask++){
          const z=v.z.slice(),s=v.s.slice();
          let demand=0;
          for(let k=0;k<eligible.length;k++)if(mask&(1<<k)){
            const i=eligible[k];z[i]=m.d[i];s[i]=t;demand+=m.magic[i];
          }
          if(demand>m.J)continue;
          let width=0;
          for(const [i,j,w] of m.intervals)if(z[i]!==-1&&!done(z[j]))width+=w;
          if(width>m.cap)continue;
          const nz=z.map(q=>q===-1?-1:q>1?q-1:q===1?-2:Math.max(-2-L,q-1));
          function put(x,a,c,action){
            if(x<demand)return;
            const r=x-demand, total=v.c+c+m.M*r+m.lambda*width;
            const k=key(nz,r,a);
            count.dpTransitions++;
            const prev=next.get(k);
            if(!prev||total<prev.c)next.set(k,{z:nz,x:r,a,c:total,s,p:v.p.concat([action])});
          }
          if(!opp(m,t)){put(v.x,v.a,0,null);continue;}
          for(let on=0;on<=1;on++){
            const a=on?Math.min(m.W,v.a+1):0;
            const raw=v.x+(a===m.W?m.B:0),y=Math.min(raw,m.H);
            const c=m.O*on+(on&&v.a===0?m.S:0)+m.V*(raw-y);
            for(let keep=demand;keep<=y;keep++)put(keep,a,c+m.D*(y-keep),[on,y-keep]);
          }
        }
      }
      layer=next;
    }
    count.maxLayer=Math.max(count.maxLayer,layer.size);
    let best=null;
    for(const v of layer.values())if(v.z.every(done)&&(!best||v.c<best.c))best=v;
    return best;
  }
  // Third check: replay the concrete selected action word and schedule.
  function replay(m,s,p){
    const l=scheduleLedger(m,s);
    assert(l&&p.length===m.T,"invalid selected schedule");
    let x=0,a=0,c=m.lambda*l.area;
    for(let t=0;t<m.T;t++){
      if(opp(m,t)){
        assert(Array.isArray(p[t])&&p[t].length===2,"missing factory action");
        const [on,discard]=p[t];
        assert(on===0||on===1,"invalid activation");
        if(on){
          if(a===0)c+=m.S;
          c+=m.O;
          a=Math.min(a+1,m.W);
        }else a=0;
        if(a===m.W)x+=m.B;
        if(x>m.H){c+=m.V*(x-m.H);x=m.H;}
        assert(Number.isInteger(discard)&&discard>=0&&discard<=x,"invalid disposal");
        c+=m.D*discard;x-=discard;
      }else assert(p[t]===null,"out-of-phase factory action");
      x-=l.demand[t];assert(x>=0,"stock shortage");
      c+=m.M*x;
    }
    count.witnessReplays++;
    return c;
  }
  const profiles=[
    {P:2,B:2,H:2,J:1,W:1,O:2,S:3,M:1,V:2,D:1,lambda:1},
    {P:1,B:1,H:2,J:2,W:2,O:1,S:4,M:2,V:1,D:3,lambda:2}
  ];
  const pairs=[[0,1],[0,2],[1,2]];
  for(let e=0;e<8;e++)for(let magic=0;magic<8;magic++)for(let lag=0;lag<2;lag++)
  for(let dur=0;dur<2;dur++)for(let f=0;f<2;f++)for(const cap of [2,6]){
    const edges=pairs.flatMap(([i,j],k)=>e&(1<<k)?[[i,j,lag*(1+k%2)]]:[]);
    const m={...profiles[f],T:6,cap,d:[1,1+dur,1],release:[0,0,1],
      magic:[0,1,2].map(i=>(magic>>i)&1),edges,
      intervals:[[0,0,1],[1,1,1],[2,2,1],...edges.map(([i,j])=>[i,j,1])]};
    const a=oracle(m), b=joint(m);
    assert(a===(b?b.c:INF),"oracle mismatch "+JSON.stringify({m,a,b}));
    count.cases++;
    if(b){count.feasible++;assert(replay(m,b.s,b.p)===a,"replay mismatch");}
    else count.infeasible++;
  }
  const examples=[
    {name:"inventory_residue",m:{T:5,cap:0,d:[1,1],release:[0,4],magic:[1,0],edges:[],intervals:[],
      P:2,B:2,H:2,J:1,W:1,O:1,S:0,M:1,V:0,D:10,lambda:0},
      earliest:[2,4],delayed:[4,4],expected:[4,2]},
    {name:"interval_occupancy",m:{T:4,cap:1,d:[1,1],release:[0,3],magic:[0,1],edges:[[0,1,0]],intervals:[[0,1,1]],
      P:1,B:1,H:1,J:1,W:1,O:1,S:0,M:0,V:0,D:0,lambda:1},
      earliest:[0,3],delayed:[2,3],expected:[5,3]}
  ];
  const witnesses=examples.map(({name,m,earliest,delayed,expected})=>{
    const before=fixed(m,earliest),after=fixed(m,delayed),optimal=joint(m);
    assert(before===expected[0]&&after===expected[1]&&optimal.c===after&&oracle(m)===after,"counterexample mismatch");
    assert(replay(m,optimal.s,optimal.p)===after,"counterexample replay");
    const le=scheduleLedger(m,earliest),ld=scheduleLedger(m,delayed);
    assert(le.finish===ld.finish,"different completion");
    const order=s=>s.map((t,i)=>[t,i]).filter(([,i])=>m.magic[i]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]).map(([,i])=>i).join(",");
    assert(order(earliest)===order(delayed),"different demand order");
    return {name,model:m,earliest,delayed,earliestCost:before,delayedCost:after,optimalCost:optimal.c,
      finish:le.finish,earliestArea:le.area,delayedArea:ld.area,attainingStarts:optimal.s,attainingActions:optimal.p};
  });
  return {status:"CCG18A_BOUNDED_GENERIC_JOINT_ORACLE_PASS",scope:"synthetic finite fixed-horizon task DAGs only",counts:count,witnesses,
    grid:{edgeMasks:8,demandMasks:8,lagPatterns:2,durationPatterns:2,factoryProfiles:2,capacityChoices:2,horizon:6},
    limitations:["three-node exhaustive grid and two explicit two-node witnesses","fixed horizon and deterministic task lifetimes; no full inherited correction trace","no physical or coherent execution or Lean verification"]};
}
if (typeof module !== "undefined" && require.main === module) console.log(JSON.stringify(run18(),null,2));
