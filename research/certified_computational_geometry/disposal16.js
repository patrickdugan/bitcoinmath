"use strict";
// CCG-16: exact suffix-minimum disposal controller and barrier retiming.
function Disposal16(){
  const ck=(x,m)=>{if(!x)throw Error(m)},nat=x=>Number.isSafeInteger(x)&&x>=0;
  function inputs(p,tr,c){
    const {batch:B,capacity:H,period:P,ports:J}=p,{warm:W,on:O,start:S,hold:M,spill:V,discard:D}=c;
    ck([B,H,P,J,W].every(x=>nat(x)&&x>0)&&[O,S,M,V,D,tr.end].every(nat),"contract");
    const m=Math.floor(tr.end/P),d=new Float64Array(m+1),C=new Float64Array(m+1),L=new Float64Array(m+1);
    for(let j=0;j<=m;j++)L[j]=Math.min(P,tr.end-j*P);
    let prev=-1,total=0;
    for(const [t,n] of tr.issues){ck(nat(t)&&t>prev&&t<=tr.end&&nat(n)&&n>0&&n<=J,"issue trace");const j=Math.floor(t/P);d[j]+=n;C[j]+=n*(j*P+L[j]-t);total+=n;prev=t}
    ck(nat(m*O+m*S+tr.end*H*M+m*B*(V+D)+H*D)&&nat(total),"integer cost bound");
    return{B,H,P,W,O,S,M,V,D,m,d,C,L,total};
  }
  function audit(p,tr,c,runs,drops){
    const {B,H,P,W,O,S,M,V,D,m}=inputs(p,tr,c);
    let last=0;for(const [a,b] of runs){ck(nat(a)&&nat(b)&&a>last&&b>=a&&b<=m,"activation run");last=b}
    last=0;for(const [j,n] of drops){ck(nat(j)&&j>last&&j<=m&&nat(n)&&n>0,"drop order");last=j}
    const out={on:0,starts:0,productive:0,produced:0,spilled:0,discarded:0,used:0,stock:0,peak:0,area:0,cost:0};
    let age=0,i=0,k=0,l=0;
    for(let t=0;t<=tr.end;t++){
      if(t>0&&t%P===0){
        const j=t/P;while(k<runs.length&&runs[k][1]<j)k++;
        const u=k<runs.length&&runs[k][0]<=j;
        if(u){out.on++;if(!age)out.starts++;age=Math.min(W,age+1);if(age===W){out.productive++;out.produced+=B;out.spilled+=Math.max(0,out.stock+B-H);out.stock=Math.min(H,out.stock+B)}}
        else age=0;
        out.peak=Math.max(out.peak,out.stock);
        if(l<drops.length&&drops[l][0]===j){const n=drops[l++][1];if(n>out.stock)return null;out.stock-=n;out.discarded+=n}
      }
      if(i<tr.issues.length&&tr.issues[i][0]===t){const n=tr.issues[i++][1];if(n>out.stock)return null;out.stock-=n;out.used+=n}
      if(t<tr.end)out.area+=out.stock;
    }
    ck(i===tr.issues.length&&l===drops.length&&out.produced===out.used+out.spilled+out.discarded+out.stock,"conservation");
    out.cost=O*out.on+S*out.starts+M*out.area+V*out.spilled+D*out.discarded;
    ck(Object.values(out).every(nat),"ledger integer");return out;
  }
  // Linear-time suffix minima over the post-deposit stock y. For
  // each age a', minimize over y>=v after reserving v for the period.
  function solve(p,tr,c){
    const z=inputs(p,tr,c),{B,H,W,O,S,M,V,D,m,d,C,L,total}=z;
    if(d[0])return null;
    const stride=H+1,K=stride*(W+1),block=512;ck(K<0x3fffffff,"state index");
    const checkpoints=[],initial=new Float64Array(K).fill(Infinity);initial[0]=0;checkpoints.push(initial);
    const post=new Float64Array(K),src=new Int32Array(K);
    let reachable=0,transitions=0,suffixVisits=0;
    function step(a,b,j,parent=null,off=0,count=false){
      post.fill(Infinity);src.fill(-1);b.fill(Infinity);if(parent)parent.fill(-1,off,off+K);
      for(let s=0;s<K;s++){
        const cost=a[s];if(!Number.isFinite(cost))continue;if(count)reachable++;
        const x=s%stride,age=Math.floor(s/stride);
        for(let u=0;u<=1;u++){
          const age2=u?Math.min(W,age+1):0,add=u&&age2===W?B:0,y=Math.min(H,x+add);
          if(y<d[j])continue;
          const k=age2*stride+y,v=cost+u*O+Number(u&&!age)*S+V*(x+add-y)+D*y;
          if(count)transitions++;
          if(v<post[k]){post[k]=v;src[k]=2*s+u}
        }
      }
      for(let age=0;age<=W;age++){
        let best=Infinity,pr=-1;
        for(let v=H;v>=d[j];v--){
          const k=age*stride+v;
          if(post[k]<best){best=post[k];pr=src[k]}
          if(count)suffixVisits++;
          if(!Number.isFinite(best))continue;
          const dest=age*stride+v-d[j],area=L[j]*v-C[j];
          ck(area>=0,"period area");b[dest]=best-D*v+M*area;
          if(parent)parent[off+dest]=pr;
        }
      }
    }
    let a=new Float64Array(initial),b=new Float64Array(K);
    for(let j=1;j<=m;j++){step(a,b,j,null,0,true);[a,b]=[b,a];if(j%block===0||j===m)checkpoints.push(new Float64Array(a))}
    let state=-1,best=Infinity;
    for(let i=0;i<K;i++)if(a[i]<best){best=a[i];state=i}
    if(state<0)return null;
    const active=Array(m).fill(0),drop=Array(m).fill(0);let end=m,ix=checkpoints.length-1;
    while(end){
      const start=Math.floor((end-1)/block)*block,parents=new Int32Array((end-start)*K);
      a=new Float64Array(checkpoints[ix-1]);b=new Float64Array(K);
      for(let j=start+1;j<=end;j++){step(a,b,j,parents,(j-start-1)*K);[a,b]=[b,a]}
      ck(a[state]===checkpoints[ix][state],"checkpoint reconstruction");
      for(let j=end;j>start;j--){
        const pr=parents[(j-start-1)*K+state];ck(pr>=0,"parent");
        const u=pr%2,s=Math.floor(pr/2),x=s%stride,age2=u?Math.min(W,Math.floor(s/stride)+1):0,y=Math.min(H,x+(u&&age2===W?B:0)),v=state%stride+d[j];
        ck(age2===Math.floor(state/stride)&&v<=y,"parent transition");
        active[j-1]=u;drop[j-1]=y-v;state=s;
      }
      end=start;ix--;
    }
    ck(state===0&&ix===0,"start reconstruction");
    const runs=[],drops=[];
    for(let j=1;j<=m;j++){if(active[j-1]){if(runs.length&&runs.at(-1)[1]===j-1)runs.at(-1)[1]=j;else runs.push([j,j])}if(drop[j-1])drops.push([j,drop[j-1]])}
    const result=audit(p,tr,c,runs,drops);ck(result&&result.used===total&&result.cost===best,"optimal ledger");
    return{...result,runs,drops,states:K,periods:m,reachable,transitions,suffixVisits,checkpointSlots:checkpoints.length*K,backtrackSlots:Math.min(block,m)*K};
  }
  // Independent quadratic transition oracle, deliberately evaluates
  // each cycle, explicitly trying each discard amount at arrivals.
  function oracle(p,tr,c){
    const {B,H,P,W,O,S,M,V,D}=inputs(p,tr,c),issue=new Map(tr.issues);
    let a=new Map([["0,0",0]]);
    for(let t=0;t<=tr.end;t++){
      const b=new Map(),n=issue.get(t)||0,arrival=t>0&&t%P===0;
      for(const [key,cost] of a){
        const [x,age]=key.split(",").map(Number);
        for(const u of arrival?[0,1]:[null]){
          const age2=u===null?age:u?Math.min(W,age+1):0,add=u&&age2===W?B:0,y=Math.min(H,x+add),base=cost+Number(u===1)*O+Number(u===1&&!age)*S+V*(x+add-y);
          for(let drop=0;drop<=(arrival?y:0);drop++){
            const stock=y-drop-n;if(stock<0)continue;
            const k=stock+","+age2,v=base+D*drop+(t<tr.end?M*stock:0);
            if(v<(b.get(k)??Infinity))b.set(k,v);
          }
        }
      }
      a=b;
    }
    return a.size?Math.min(...a.values()):null;
  }
  function tests(A){
    let cases=0,feasible=0,improved=0,discarded=0,highPriceMatches=0,monotone=0;
    for(const p of [{period:1,batch:2,capacity:2,ports:2},{period:2,batch:3,capacity:4,ports:3},{period:2,batch:4,capacity:2,ports:3},{period:3,batch:1,capacity:3,ports:2}]){
      for(let k=0;k<256;k++){
        let v=k,issues=[];for(let j=1;j<=4;j++){const n=v%4;v=Math.floor(v/4);if(n&&n<=p.ports)issues.push([j*p.period+(j%2?0:p.period-1),n])}
        const tr={end:5*p.period-1,issues};
        for(const warm of [1,2,3]){
          const c={warm,on:3,start:11,hold:1,spill:2},old=A.solve(p,tr,c);let prev=-1;
          for(const discard of [0,1,5,tr.end*c.hold+c.spill]){
            const c1={...c,discard},a=solve(p,tr,c1),b=oracle(p,tr,c1);cases++;
            ck(Boolean(a)===(b!==null)&&Boolean(a)===Boolean(old)&&(!a||a.cost===b),"suffix vs cycle oracle");
            if(!a)continue;feasible++;ck(a.cost<=old.cost&&a.cost>=prev,"dominance and monotonicity");
            if(prev>=0)monotone++;prev=a.cost;
            if(a.cost<old.cost)improved++;
            if(a.discarded)discarded++;
            if(discard===tr.end*c.hold+c.spill){ck(a.cost===old.cost,"high discard threshold");highPriceMatches++}
          }
        }
      }
    }
    const p={period:2,batch:2,capacity:3,ports:2},tr={end:2050,issues:[[4,1],[1024,2],[1026,1],[2048,2]]},c={warm:2,on:7,start:13,hold:1,spill:2,discard:1},w=solve(p,tr,c);
    ck(w&&w.periods===1025&&w.cost===oracle(p,tr,c),"checkpoint oracle");
    return{status:"CCG16_DISPOSAL_OPTIMA_PASS",cases,feasible,improved,discarded,highPriceMatches,monotone,checkpoint:w};
  }
  const shift=(tr,d)=>({end:tr.end+d,issues:tr.issues.map(([t,n])=>[t+d,n])});
  function compact(x){const {runs,drops,...r}=x;return r}
  function evaluate(x,old,prices=[0,1,16,128,4096]){
    const prior=x.choices.find(z=>z.name==="warm").best,c0=x.choices.find(z=>z.name==="warm").weights,p=x.profile;
    const ts={prep:shift(x.traces.prep,prior.prepDelay),A:shift(x.traces.A,prior.liveDelay),B:shift(x.traces.B,prior.liveDelay)};
    const stage=old.live.stages.find(z=>z.name==="B_correct"),cut=stage.start+prior.liveDelay;
    ck(old.live.cycles===x.prior.liveCycles&&old.errorUnits===x.prior.errorUnits&&old.peak===x.prior.peak&&stage&&ts.B.issues.filter(([t])=>t>=cut).reduce((a,b)=>a+b[1],0)===stage.T,"matched stage boundary");
    // Exact fixed-trace optimization at the original warm pre-roll.
    // Add a bounded public delay before B correction, leaving all
    // preceding instruction start times, links, and preparation fixed.
    const rows=[];
    for(const discard of prices){
      const c={...c0,discard},prep=solve(p,ts.prep,c),A0=solve(p,ts.A,c),oldCost=prior.cost;
      ck(prep&&A0,"prefix feasible");
      for(let wait=0;wait<p.period;wait++){
        const A=wait===0?A0:solve(p,{end:ts.A.end+wait,issues:ts.A.issues},c);
        const trB={end:ts.B.end+wait,issues:ts.B.issues.map(([t,n])=>[t+(t>=cut?wait:0),n])},B=solve(p,trB,c);
        if(!A||!B)continue;
        const n=BigInt(x.ideal.num),d=BigInt(x.ideal.den),U=10000000000n;
        // Prior stage scratch has been erased. During the added wait
        // retain both inputs, Bob output, and both reserved banks.
        const extraArea=wait*((2*x.r+1)*x.N+2*p.capacity),err=BigInt(prior.errorUnits)+BigInt(extraArea),num=n*U-d*err,den=d*U;
        const cost=prep.cost+A.cost+B.cost;
        if(!wait)ck(cost<=oldCost,"no-discard dominance");
        ck(prep.used===prior.prep.used&&A.used===prior.A.used&&B.used===prior.B.used,"fixed gate count");
        rows.push({discard,wait,cost,cycles:prior.liveCycles+wait,peak:prior.peak,extraArea,errorUnits:String(err),floor:Number(num<0n?0n:num)/Number(den),targetPassed:100n*num>=99n*den,prep,A,B});
      }
    }
    const picks=prices.map(discard=>{const g=rows.filter(y=>y.discard===discard&&y.targetPassed).sort((a,b)=>a.cost-b.cost||a.cycles-b.cycles);return{discard,best:g[0]?{...g[0],prep:compact(g[0].prep),A:compact(g[0].A),B:compact(g[0].B)}:null}});
    return{r:x.r,N:x.N,label:x.label,policy:x.policy,profile:p,weights:c0,cut,prior:{cost:prior.cost,cycles:prior.liveCycles,peak:prior.peak,floor:prior.floor,prepDelay:prior.prepDelay,liveDelay:prior.liveDelay,errorUnits:prior.errorUnits,occupied:prior.prep.area+prior.A.area+prior.B.area},prices,rows,picks};
  }
  return{solve,audit,oracle,tests,evaluate};
}
if(require.main===module){const a=process.argv.slice(2),I=Disposal16();if(a[0]==="--trace"){const x=require("./"+a[1]),old=require("./ccg14_r8_n"+x.N+".json").rows.find(r=>r.label===x.label&&r.policy===x.policy&&r.profile===x.profile.name);console.log(JSON.stringify(I.evaluate(x,old),null,2));}else console.log(JSON.stringify(I.tests(require("./activation15.js")()),null,2));}
module.exports=Disposal16;
