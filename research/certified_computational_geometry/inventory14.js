"use strict";
// Fixed demand magic-production gating with independent finite-state checks.
function Inventory14(){
  const ck=(x,m)=>{if(!x)throw Error(m)};
  const sum=a=>a.reduce((s,x)=>s+x,0);
  const nat=x=>Number.isSafeInteger(x)&&x>=0;
  function demand(p,trace){
    const {batch,period,capacity,ports}=p,{end,issues}=trace;
    ck([batch,period,capacity,ports].every(x=>nat(x)&&x>0)&&nat(end),"profile");
    const J=Math.floor(end/period),d=Array(J+1).fill(0);
    let previous=-1,total=0;
    for(const [t,n] of issues){ck(nat(t)&&t<=end&&t>previous&&nat(n)&&n>0&&n<=ports,"issue trace");d[Math.floor(t/period)]+=n;total+=n;previous=t}
    return{J,d,total};
  }
  function plan(p,trace,mode){
    ck(mode==="partial"||mode==="full","production mode");
    const {batch:B,capacity:H,period:P}=p,{J,d,total}=demand(p,trace);
    const R=Array(J+2).fill(0);
    for(let j=J;j>=1;j--)R[j]=d[j]+Math.max(0,R[j+1]-B);
    if(d[0]>0||R[1]>B||R.some(x=>x>H))return null;
    let stock=0;const arrivals=[];
    for(let j=1;j<=J;j++){
      const amount=stock<R[j]?(mode==="partial"?R[j]-stock:B):0;
      ck(amount<=B,"batch limit");
      if(amount)arrivals.push([j*P,amount]);
      stock=Math.min(H,stock+amount);ck(stock>=R[j],"reserve");stock-=d[j];
    }
    const a=audit(p,trace,arrivals);
    ck(a.used===total,"demand conservation");
    if(mode==="partial")ck(a.produced===total&&a.spilled===0&&a.stock===0,"divisible optimum");
    return{mode,arrivals,requiredPeak:R.reduce((a,b)=>Math.max(a,b),0),...a};
  }
  // Deliberately independent forward cycle ledger. End-of-trace arrivals
  // are included in production; area is over [0,end).
  function audit(p,trace,arrivals){
    const {batch:B,capacity:H,period:P,ports:J}=p,{end,issues}=trace;
    let stock=0,produced=0,spilled=0,used=0,peak=0,area=0,a=0,i=0;
    for(let t=0;t<=end;t++){
      if(a<arrivals.length&&arrivals[a][0]===t){
        const n=arrivals[a++][1];ck(t>0&&t%P===0&&nat(n)&&n>0&&n<=B,"arrival");
        produced+=n;spilled+=Math.max(0,stock+n-H);stock=Math.min(H,stock+n);peak=Math.max(peak,stock);
      }
      if(i<issues.length&&issues[i][0]===t){
        const n=issues[i++][1];ck(n<=J&&n<=stock,"issue feasibility");stock-=n;used+=n;
      }
      if(t<end)area+=stock;
    }
    ck(a===arrivals.length&&i===issues.length&&produced===spilled+used+stock,"ledger");
    return{end,stock,produced,spilled,used,peak,area,batches:arrivals.length};
  }
  function always(p,trace){const a=[];for(let t=p.period;t<=trace.end;t+=p.period)a.push([t,p.batch]);return audit(p,trace,a)}
  // Independent finite-state dynamic program over actual stock at each
  // cycle. No backward-reserve recurrence is used in this oracle.
  function exactDP(p,trace,mode){
    const issue=new Map(trace.issues);let states=new Map([[0,{batches:0,area:0,peak:0}]]);
    for(let t=0;t<=trace.end;t++){
      const next=new Map(),opts=t>0&&t%p.period===0?(mode==="full"?[0,p.batch]:Array.from({length:p.batch+1},(_,i)=>i)):[0];
      const d=issue.get(t)||0;
      for(const [x,o] of states)for(const a of opts){
        const y=Math.min(p.capacity,x+a);if(y<d)continue;const z=y-d,n={batches:o.batches+Number(a>0),area:o.area+(t<trace.end?z:0),peak:Math.max(o.peak,y)};
        const old=next.get(z);
        // Compare only the target criterion; retain a separate minimum
        // for the other two coordinates to avoid an invalid tie claim.
        if(!old)next.set(z,n);
        else next.set(z,{batches:Math.min(old.batches,n.batches),area:Math.min(old.area,n.area),peak:Math.min(old.peak,n.peak)});
      }
      states=next;
    }
    if(!states.size)return null;
    const a=[...states.values()];return{batches:Math.min(...a.map(x=>x.batches)),area:Math.min(...a.map(x=>x.area)),peak:Math.min(...a.map(x=>x.peak))};
  }
  function tests(){
    let cases=0,feasible=0,fullOptimal=0,partialOptimal=0,fullWithSpill=0;
    for(const period of [1,2])for(let B=1;B<=4;B++)for(let H=1;H<=4;H++){
      const p={period,batch:B,capacity:H,ports:4},end=4*period+1;
      for(let k=0;k<625;k++){
        let v=k,issues=[];
        for(let j=1;j<=4;j++){const d=v%5;v=Math.floor(v/5);if(d)issues.push([j*period+(period===2&&j%2?1:0),d])}
        const trace={end,issues},a=plan(p,trace,"partial"),b=plan(p,trace,"full"),x=exactDP(p,trace,"partial"),y=exactDP(p,trace,"full");
        ck(Boolean(a)===Boolean(x)&&Boolean(b)===Boolean(y)&&Boolean(a)===Boolean(b),"feasibility vs DP");cases++;
        if(!a)continue;
        feasible++;ck(a.area===x.area&&a.peak===x.peak,"minimal occupied area/peak");partialOptimal++;
        ck(b.batches===y.batches,"minimal active batches");fullOptimal++;
        if(b.spilled)fullWithSpill++;
        const z=always(p,trace);ck(a.area<=z.area&&a.peak<=z.peak&&b.batches<=z.batches,"baseline dominance");
      }
    }
    // Explicit early impossible demand and several issue cycles inside
    // the same production period.
    let boundary=0;
    for(const p of [{period:3,batch:3,capacity:4,ports:2},{period:2,batch:5,capacity:2,ports:2}]){
      for(const issues of [[[1,1]],[[p.period,2],[p.period+1,2]],[],[[p.period,1],[2*p.period,2]]]){
        const trace={end:3*p.period,issues},a=plan(p,trace,"partial"),b=plan(p,trace,"full"),x=exactDP(p,trace,"partial"),y=exactDP(p,trace,"full");
        ck(Boolean(a)===Boolean(x)&&Boolean(b)===Boolean(y),"boundary feasibility");
        if(a)ck(a.area===x.area&&a.peak===x.peak&&b.batches===y.batches,"boundary optimality");
        boundary++;
      }
    }
    return{status:"INVENTORY14_OPTIMA_PASS",cases,feasible,partialOptimal,fullOptimal,fullWithSpill,boundary};
  }
  function compare(p,trace){
    const base=always(p,trace),a=plan(p,trace,"partial"),b=plan(p,trace,"full");ck(a&&b,"registered schedule infeasible");
    for(const k of ["end","stock","produced","spilled","used","peak","area"])ck(base[k]===trace[k],"fixed demand baseline "+k);
    const compact=x=>{const {arrivals,...rest}=x;return rest};
    return{base,partial:compact(a),full:compact(b),fullBatchReduction:base.batches?1-b.batches/base.batches:0,partialAreaReduction:base.area?1-a.area/base.area:0};
  }
  function traceCase(api,r,N,w,q,label,profile,policy){
    const t=api.trace(r,N,w,q,label,profile,policy),p=t.profile;
    return{r,N,w,q,label,profile:p,policy,liveCycles:t.live.cycles,ideal:t.ideal,fidelityFloor:t.fidelityFloor,peak:t.peak,banks:{prep:compare(p,t.prep.bank),A:compare(p,t.live.banks.A),B:compare(p,t.live.banks.B)},traces:{prep:t.prep.bank.issues,A:t.live.banks.A.issues,B:t.live.banks.B.issues}};
  }
  return{plan,audit,tests,compare,traceCase};
}
if(require.main===module){const a=process.argv.slice(2);let v;if(a[0]==="--trace"){const B=require("./compiler08.js")(),C=require("./compiler09.js")(B),D=require("./compiler10.js")(B,C),E=require("./compiler11.js")(B,D),J=require("./compiler12.js")(B,D,E),K=require("./compiler13.js")(B,D,E,J),P=require("./compiler14.js")(B,D,E,J,K);v=Inventory14().traceCase(P,...a.slice(1,5).map(Number),...a.slice(5,8))}else v=Inventory14().tests();console.log(JSON.stringify(v,null,2))}
module.exports=Inventory14;
