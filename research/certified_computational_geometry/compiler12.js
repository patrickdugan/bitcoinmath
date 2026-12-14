"use strict";
// CCG-12: recorded Fredkin conjugations with measured inverse and a bounded log arena.
function CCG12(B,D,E){
  const ck=(x,m)=>{if(!x)throw Error(m)};
  const H=E.helpers,{alloc,geometry,materialize,stage,adj,rtof,and4,copyAnd,run,distance}=H;
  const bit=i=>1n<<BigInt(i),one=(x,i)=>Number(x>>BigInt(i)&1n),has=(x,i)=>Boolean(x&bit(i)),wt=x=>{let t=0;while(x){t++;x&=x-1n}return t};
  // A clean toggle log t=c(a xor b). The conjugated AND uses the
  // existing a register as its temporary parity input.
  function recorded(c,a,b,t){return[["CX",b,a],...and4(c,a,t),["CX",t,b],["CX",b,a]]}
  function undo(c,a,b,t,m,measured){
    if(!measured)return adj(recorded(c,a,b,t));
    return [["CX",b,a],["CX",t,b],["CX",b,a],["H",t],["ML",t,m],["CZL",c,a,m],["CZL",c,b,m],["XL",t,m]];
  }
  function oldSwap(c,a,b){return c===true?[["CX",a,b],["CX",b,a],["CX",a,b]]:[["CX",b,a],...rtof(c,a,b),["CX",b,a]]}
  function gadgetTests(){
    let cases=0,maxError=0,maxMeasureError=0;
    const s=new Map([[0n,[.5,0]],[1n,[0,.5]],[6n,[-.5,0]],[23n,[0,-.5]]]);
    function perm(x){return has(x,0)&&has(x,1)!==has(x,2)?x^6n:x}
    for(let x=0n;x<8n;x++){
      const a=run(new Map([[x,[1,0]]]),recorded(0,1,2,3),0n,0,{local:0,measureErr:0});
      const z=perm(x)|(has(x,0)&&has(x,1)!==has(x,2)?8n:0n);
      maxError=Math.max(maxError,distance(a,new Map([[z,[1,0]]])));
      cases++;
    }
    // The middle can be an arbitrary diagonal on the routed data or
    // an external-target copy; exercise both together on a complex
    // superposition correlated with a reference bit.
    const middle=[["CZ",0,1],["CX",2,5]],target=new Map();
    for(const [x,v] of s){const y=perm(x),sign=has(y,0)&&has(y,1)?-1:1,z=x|(has(y,2)?32n:0n);target.set(z,[v[0]*sign,v[1]*sign])}
    for(const measured of [false,true])for(const pattern of measured?[0,1]:[0]){
      const st={local:0,measureErr:0};
      const actual=run(s,[...recorded(0,1,2,3),...middle,...undo(0,1,2,3,0,measured)],0n,pattern,st);
      maxError=Math.max(maxError,distance(actual,target));maxMeasureError=Math.max(maxMeasureError,st.measureErr);cases++;
    }
    ck(maxError<1e-12&&maxMeasureError<1e-12,"recorded Fredkin gadget");
    return{cases,maxError,maxMeasureError};
  }
  function compile(r,N,w,lanes,cap,kind="prefix",measured=true){
    ck(Number.isInteger(lanes)&&lanes>=1&&lanes<=r&&Number.isInteger(cap)&&cap>=0&&N>=1&&w>=1&&w<=N,"parameters");
    const old=E.compile(r,N,w,measured,kind),l=old.codeLen;
    const metrics=[];
    function build(party){
      const A=alloc(),data=A.a(party==="A"?"p":"q",r*N),F=party==="B"?A.a("F",N):null,Z=A.a("code",l);
      const flags=party==="A"?Z.slice(0,N):F,G=geometry(N,w,party==="B");
      const pad=A.a("dataPad",r*(G.P-N)),words=[...data,...pad];
      const Q=materialize(A,flags,[...G.ops.map(x=>x.c),...G.active],measured);
      const nvar=G.ops.filter(x=>typeof Q.addr(x.c)!=="boolean").length;
      const recordedWords=Math.min(nvar,Math.floor(cap/lanes));
      // Record the first K variable-controlled word swaps, in the public
      // geometry order; no branch-dependent allocation or record decision.
      let vi=0;const ops=G.ops.map(o=>({...o,c:Q.addr(o.c),rec:typeof Q.addr(o.c)!=="boolean"?vi++<recordedWords:false}));
      const arena=A.a("toggleLog",recordedWords*lanes),g=[];
      let mid=Q.nextMid,nrec=0,nold=0,constants=0;
      if(F)for(let i=0;i<N;i++)g.push(["CX",F[i],Z[i]]);
      g.push(...Q.f);
      for(let start=0;start<r;start+=lanes){
        const size=Math.min(lanes,r-start),actions=[];let ix=0;
        for(const o of ops){
          if(o.c===false)continue;
          for(let lane=start;lane<start+size;lane++){
            const a=words[o.a*r+lane],b=words[o.b*r+lane];
            if(o.rec){const t=arena[ix++],f=recorded(o.c,a,b,t);ck(t!==undefined,"log overflow");g.push(...f);actions.push({a,b,c:o.c,t});nrec++}
            else {const f=oldSwap(o.c,a,b);g.push(...f);actions.push({f});if(o.c===true)constants++;else nold++}
          }
        }
        ck(ix===recordedWords*size,"log count");
        // Nothing in the middle modifies the routed data, mask, count
        // logic, or toggle logs. Bob only copies to blank payload bits.
        for(let j=0;j<w;j++)for(let lane=start;lane<start+size;lane++){
          const q=words[j*r+lane],z=Z[N+j*r+lane];
          if(party==="B")copyAnd(g,Q.addr(G.active[j]),q,z);
          else g.push(["CZ",q,z]);
        }
        for(let i=actions.length-1;i>=0;i--){
          const a=actions[i];
          if(a.f)g.push(...adj(a.f));
          else g.push(...undo(a.c,a.a,a.b,a.t,measured?mid++:0,measured));
        }
      }
      g.push(...Q.u);
      if(party==="A")g.push(...Z.map(x=>["H",x]),...Z.map((x,i)=>["M",x,i]));
      metrics.push({party,variableWordSwaps:nvar,recordedWords,recordedBitSwaps:nrec,unrecordedBitSwaps:nold,constantBitSwaps:constants,logSlots:arena.length,maskNodes:Q.nodes,maskAnds:Q.andCount,localMeasurements:mid});
      return stage(A,party==="A"?"A_phase_erase":"B_encode",party,g);
    }
    const stages=[build("B"),build("A"),old.stages[2]];
    const P={...old,stages,lanes,cap,metrics};
    ck(metrics.every(x=>x.logSlots<=cap&&x.recordedBitSwaps+x.unrecordedBitSwaps===r*x.variableWordSwaps),"resource contract");
    return P;
  }
  function fullTest(r,N,w,lanes,cap,kind,measured,pattern,fallback=false){
    const P=compile(r,N,w,lanes,cap,kind,measured);
    return {...E.fullTest(r,N,w,measured,kind,pattern,fallback,P),lanes,cap,recorded:P.metrics.reduce((n,x)=>n+x.recordedBitSwaps,0)};
  }
  function runAll(){
    const gadgets=gadgetTests(),channels=[];
    for(const [r,N,w] of [[1,2,1],[1,3,1],[2,2,1],[2,3,2],[2,4,2]]){
      for(const [lanes,cap,kind] of [[1,0,"prefix"],[1,99999,"prefix"],[r,99999,"stream"],[1,1,"stream"]]){
        for(const pattern of [0,1,2])channels.push(fullTest(r,N,w,lanes,cap,kind,true,pattern));
      }
      channels.push(fullTest(r,N,w,r,99999,"prefix",false,0));
    }
    channels.push(fullTest(2,3,2,1,99999,"prefix",true,2,true),fullTest(2,3,2,2,2,"stream",true,1,true));
    const rows=[],bounds=[];
    const configs=[[8,8,6],[8,16,13],[16,16,13],[16,32,24],[8,32,24],[8,64,42]];
    const contracts=[{name:"unitAbundant",factory:1000000,tCycle:1,cCycle:1,mCycle:1,feedback:0},{name:"four",factory:4,tCycle:1,cCycle:1,mCycle:5,feedback:3},{name:"sixteen",factory:16,tCycle:1,cCycle:1,mCycle:5,feedback:3}];
    for(const [r,N,w] of configs){
      const prefix=E.compile(r,N,w,true,"prefix"),stream=E.compile(r,N,w,true,"stream"),direct=E.direct(r,N);
      const G=geometry(N,w,true),S=G.ops.filter(x=>typeof x.c!=="boolean").length;
      // Full-record and half-record schedules; lane grouping limits the
      // number of simultaneously allocated toggle logs. Also preserve
      // the two previous CCG-11 variants under matched contracts.
      const specs=[{label:"ccg11-prefix",base:prefix},{label:"ccg11-stream",base:stream}];
      for(const kind of ["prefix","stream"])for(const lanes of [...new Set([1,Math.min(4,r),r])]){
        specs.push({label:"record-"+lanes+"-"+kind,kind,lanes,cap:S*lanes});
      }
      specs.push({label:"half-record-4-stream",kind:"stream",lanes:Math.min(4,r),cap:Math.floor(S/2)*Math.min(4,r)});
      specs.push({label:"half-record-all-prefix",kind:"prefix",lanes:r,cap:Math.floor(S/2)*r});
      const baseBy={prefix:E.costs(prefix,contracts[0]).liveT,stream:E.costs(stream,contracts[0]).liveT};
      for(const spec of specs){
        const P=spec.base??compile(r,N,w,spec.lanes,spec.cap,spec.kind,true);
        const recordedBits=(P.metrics||[]).reduce((a,x)=>a+x.recordedBitSwaps,0);
        const unit=E.costs(P,contracts[0]);
        const k=spec.kind??(spec.label.endsWith("stream")?"stream":"prefix");
        ck(unit.liveT===baseBy[k]-4*recordedBits,"T reduction identity");
        const resources=[];
        for(const contract of contracts){
          const p=contract.name==="unitAbundant"?unit:E.costs(P,contract),d=E.costs(direct,contract);
          const intervals=contract.name==="unitAbundant"?[]:E.frontier(P,direct,p,d,2,contract);
          resources.push({contract:contract.name,liveT:p.liveT,liveTotal:p.liveTotal,liveDepth:p.liveDepth,localMeasurements:p.localMeasurements,peakAlice:p.peakAlice,peakBob:p.peakBob,liveSlotCycles:p.liveSlotCycles,directT:d.liveT,directDepth:d.liveDepth,intervals});
        }
        rows.push({r,N,w,packet:P.codeLen,label:spec.label,kind:k,lanes:spec.lanes??null,cap:spec.cap??0,recordedBits,metrics:P.metrics??null,resources});
      }
      // Report reproducible selection for stated width caps, only among
      // the registered variants. First satisfy both party widths.
      const candidates=rows.filter(x=>x.r===r&&x.N===N&&x.w===w);
      const cap0=Math.max(...[E.costs(prefix).peakAlice,E.costs(prefix).peakBob]);
      const cap1=Math.max(...[E.costs(stream).peakAlice,E.costs(stream).peakBob]);
      for(const limit of [...new Set([cap1,cap0,2*cap0])]){
        const feasible=candidates.filter(x=>{const p=x.resources.find(y=>y.contract==="four");return Math.max(p.peakAlice,p.peakBob)<=limit});
        ck(feasible.length>0,"missing baseline under cap");
        feasible.sort((a,b)=>{const x=a.resources.find(y=>y.contract==="four"),y=b.resources.find(y=>y.contract==="four");return x.liveDepth-y.liveDepth||x.liveT-y.liveT||a.label.localeCompare(b.label)});
        const x=feasible[0],p=x.resources.find(y=>y.contract==="four");
        bounds.push({r,N,w,limit,label:x.label,depth:p.liveDepth,T:p.liveT,peakAlice:p.peakAlice,peakBob:p.peakBob,interval:p.intervals.find(y=>y.mode==="onlineExpected")?.interval??null,feasible:feasible.length});
      }
    }
    return{status:"CCG12_RECORDED_ROUTE_PASS",gadgets,channels,rows,bounds,counts:{channels:channels.length,localOutcomes:channels.reduce((a,x)=>a+x.local,0),resourceRows:rows.length,intervals:rows.flatMap(x=>x.resources).flatMap(x=>x.intervals).length,capSelections:bounds.length}};
  }
  return{runAll,compile,fullTest,gadgetTests};
}
const B=require("./compiler08.js")(),C=require("./compiler09.js")(B),D=require("./compiler10.js")(B,C),E=require("./compiler11.js")(B,D),api=CCG12(B,D,E);
if(require.main===module){const a=process.argv.slice(2),v=a[0]==="--emit"?api.compile(...a.slice(1,6).map(Number),a[6]||"prefix",true):api.runAll();console.log(JSON.stringify(v,(_,x)=>typeof x==="bigint"?String(x):x,2));}
module.exports=CCG12;
