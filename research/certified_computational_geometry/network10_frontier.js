"use strict";
// CCG-10: exact rational audit of the conditional link/fidelity interval.
function frontier10(R){
  const check=(x,m)=>{if(!x)throw Error(m)};
  const Q=10000000000n;
  const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
  const rat=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);check(d>0n,"denominator");const g=gcd(n,d);return {n:n/g,d:d/g}};
  const parse=x=>rat(x.num,x.den);
  const add=(x,y)=>rat(x.n*y.d+y.n*x.d,x.d*y.d),sub=(x,y)=>rat(x.n*y.d-y.n*x.d,x.d*y.d),mul=(x,y)=>rat(x.n*y.n,x.d*y.d);
  const floor=x=>x.n>=0n?x.n/x.d:-((-x.n+x.d-1n)/x.d);
  const dec=x=>Number(x.n)/Number(x.d);
  const format=x=>({num:String(x.n),den:String(x.d),decimal:dec(x)});
  const approx=(a,b)=>Math.abs(a-b)<1e-7*Math.max(1,Math.abs(b));
  const target=rat(99,100);
  const out=[];
  for(const s of R.scenarios.filter(x=>x.contract.name==="fourFactory"&&x.K===2)){
    const {r,N,packet:l,saved,packetResources:p,directResources:d,retry:rt,contract}=s;
    const rows=R.network.filter(x=>x.r===r&&x.N===N&&x.w===s.w);
    check(rows.length===3&&saved>0,"network row");
    const link=rows[0].link,base=BigInt((2*r+1)*N),c=BigInt(contract.cCycle);
    // All assumed errors must be multiples of 1e-10.
    for(const k of ["pC","pT","pM","pQ","pBit","pMem"])check(rows.every(x=>x.link[k]===link[k])&&Math.abs(link[k]*Number(Q)-Math.round(link[k]*Number(Q)))<1e-9,"error units");
    const error=k=>BigInt(Math.round(link[k]*Number(Q)));
    function model(z,code,ideal,K,a,b,deterministic){
      code=BigInt(code);const cap=BigInt(deterministic?1:K),rcap=BigInt(deterministic?0:K);
      const constQ=code?BigInt(link.qStartup):0n,constC=code?BigInt(link.cStartup)+code*BigInt(link.cPer):0n;
      const net0=constQ+constC;
      const lin=(base+code)*code;
      const slot0=BigInt(z.liveSlotCycles)+(base+code)*constQ+base*constC;
      const prepW=cap*BigInt(z.a.depth)+rcap*BigInt(z.z.depth);
      const prepE=add(mul(a,rat(z.a.depth)),mul(b,rat(z.z.depth)));
      const T=BigInt(z.liveT)+cap*BigInt(z.a.T)+rcap*BigInt(z.z.T);
      const ins=BigInt(z.liveTotal)+cap*BigInt(z.a.total)+rcap*BigInt(z.z.total);
      const meas=BigInt(z.s.reduce((n,x)=>n+(x.gates.M||0),0))+cap*BigInt(z.a.gates.M||0)+rcap*BigInt(z.z.gates.M||0);
      const memOn=slot0+(BigInt(2*r*N+z.a.width))*cap*BigInt(z.a.depth)+BigInt(2*r*N+z.z.width)*rcap*BigInt(z.z.depth);
      const memOff=slot0+cap*BigInt(z.a.slotCycles)+rcap*BigInt(z.z.slotCycles)+(base+BigInt(N))*3n*c+BigInt(N*link.bufferWait);
      const errors=(slots,instr)=>(instr-T-meas)*error("pC")+T*error("pT")+meas*error("pM")+code*(error("pQ")+error("pBit"))+slots*error("pMem");
      return{code,ideal,memOn,memOff,memSlope:lin,
        latExp:add(rat(BigInt(z.liveDepth)+net0),prepE),
        latWorst:rat(BigInt(z.liveDepth)+net0+prepW),
        latOff:rat(BigInt(z.liveDepth)+net0+3n*c),
        errOn:errors(memOn,ins),errOff:errors(memOff,ins+3n*BigInt(N)),errSlope:lin*error("pMem")};
    }
    const P=model(p,l,parse(rt.fidelity),2,parse(rt.attempts),parse(rt.resets),false);
    const D=model(d,r*N,rat(1),1,rat(1),rat(0),true);
    let crossChecks=0;
    for(const x of rows)for(const [M,y] of [[P,x.packet],[D,x.direct]]){
      const q=BigInt(x.link.qPer);
      check(M.memOn+M.memSlope*q===BigInt(y.onlineWorstSlots)&&M.memOff+M.memSlope*q===BigInt(y.offlineWorstSlots),"memory crosscheck");
      const lat=(z)=>add(z,rat(M.code*q));
      check(approx(dec(lat(M.latExp)),y.onlineExpected)&&approx(dec(lat(M.latWorst)),y.onlineWorst)&&approx(dec(lat(M.latOff)),y.offlineLive),"latency crosscheck");
      const err=z=>Math.min(1,Number(z+M.errSlope*q)/Number(Q));
      check(approx(err(M.errOn),y.onlineErrorBound)&&approx(err(M.errOff),y.offlineErrorBound),"error crosscheck");
      crossChecks++;
    }
    function last(M,err){
      const allowed=mul(sub(M.ideal,target),rat(Q));
      if(M.errSlope===0n)return err*allowed.d<=allowed.n?null:-1n;
      return floor(mul(sub(allowed,rat(err)),rat(1n,M.errSlope)));
    }
    function feasible(M,err,q){return q!==null&&q>=0n&&(err+M.errSlope*q)*M.ideal.d*target.d<=Q*(M.ideal.n*target.d-target.n*M.ideal.d)}
    const cases=[];
    for(const [name,lat,err] of [["onlineExpected","latExp","errOn"],["onlineWorst","latWorst","errOn"],["offlineLive","latOff","errOff"]]){
      const delta=sub(P[lat],D[lat]),cut=mul(delta,rat(1,saved));
      const lo0=floor(cut)+1n,lo=lo0>1n?lo0:1n;
      const hiP=last(P,P[err]),hiD=last(D,D[err]);
      check(hiP!==null&&hiD!==null,"positive idle charge");
      for(const [M,h] of [[P,hiP],[D,hiD]]){
        if(h>=0n)check(feasible(M,M[err],h)&&!feasible(M,M[err],h+1n),"fidelity endpoint");
      }
      const ahead=q=>sub(mul(rat(saved),rat(q)),delta).n>0n;
      check(ahead(lo)&&(!ahead(lo-1n)||lo===1n),"latency endpoint");
      const hi=hiP<hiD?hiP:hiD;
      cases.push({mode:name,strictLatencyThreshold:format(cut),minPositiveFaster:String(lo),maxPacket99:String(hiP),maxDirect99:String(hiD),commonTargetInterval:lo<=hi?[String(lo),String(hi)]:null});
    }
    out.push({r,N,w:s.w,packet:l,saved,idealFidelity:rt.fidelity,crossChecks,cases});
  }
  return{status:"CCG10_EXACT_NETWORK_INTERVALS_PASS",errorUnit:"1/10000000000",target:"99/100",assumption:"conditional additive trace-distance bound, four magic states per cycle, capped two-attempt independent preparation",out};
}
const R=require("./compiler10_receipt.json");
if(require.main===module)console.log(JSON.stringify(frontier10(R),null,2));
module.exports=frontier10;
