"use strict";
// CCG-09: mask/packet compression, elementary sorting-network routing and block allocation.
function CCG09(B){
  const check=(c,m)=>{if(!c)throw Error(m)};
  const pow=n=>1n<<BigInt(n);
  const one=(v,i)=>Number((v>>BigInt(i))&1n);
  const log=n=>n<=1n?0:(n-1n).toString(2).length;
  const arity={X:1,H:1,M:1,ZC:1,CX:2,CZ:2,RY:2,CZC:2,CCX:3};
  const alloc=()=>{let n=0;const reg={};return{reg,a(name,k){check(!Object.hasOwn(reg,name)&&k>=0,"register");const x=Array.from({length:k},(_,i)=>n+i);reg[name]=x;n+=k;return x},width:()=>n}};
  function reverse(e,f){const g=[];f(x=>g.push(x));for(let i=g.length-1;i>=0;i--)e(g[i])}
  function swap(e,c,a,b){e(["CX",b,a]);e(["CCX",c,a,b]);e(["CX",b,a])}
  function swaps(e,c,pairs,copies=[]){
    if(!copies.length){for(const [a,b] of pairs)swap(e,c,a,b);return}
    check(copies.length>=pairs.length-1,"fanout width");
    const used=[c,...copies.slice(0,pairs.length-1)],tree=[];
    for(let i=1;i<used.length;i++){const g=["CX",used[i-Math.pow(2,Math.floor(Math.log2(i)))],used[i]];e(g);tree.push(g)}
    // Independent copies control disjoint Fredkins. Reverse the fanout.
    for(let i=0;i<pairs.length;i++)swap(e,used[i],...pairs[i]);
    for(let i=tree.length-1;i>=0;i--)e(tree[i]);
  }
  function network(N){
    const P=2**log(BigInt(N)),layers=[];let idx=0;
    for(let k=2;k<=P;k*=2)for(let j=k/2;j>0;j/=2){
      const layer=[];for(let i=0;i<P;i++){const h=i^j;if(h>i)layer.push({i,h,desc:(i&k)===0,id:idx++,lane:layer.length})}
      layers.push(layer);
    }
    return{P,layers,count:idx};
  }
  function make(M,fan=false,fastPrep=true){
    const {r,N,w}=M,net=network(N),P=net.P,ell=w===0?0:N+r*w;
    const mk=(name,party,code,route)=>{
      const A=alloc(),data=A.a(party==="A"?"p":"q",r*N),F=party==="B"?A.a("F",N):null;
      const z=code?A.a("code",ell):[];
      if(!route)return{A,data,F,z};
      const fp=A.a("flagPad",P-N),dp=A.a("dataPad",r*(P-N)),hist=A.a("history",net.count);
      const fanBank=fan?A.a("fanout",r*(P/2|0)):[];
      const flags=[...(party==="B"?F:z.slice(0,N)),...fp],words=[...data,...dp];
      return{A,data,F,z,flags,words,hist,fanBank};
    };
    function compareGate(x,c,e){
      const a=x.flags[c.i],b=x.flags[c.h],h=x.hist[c.id],neg=c.desc?a:b;
      e(["X",neg]);e(["CCX",a,b,h]);e(["X",neg]);
      const pairs=[[a,b]];
      for(let k=0;k<r;k++)pairs.push([x.words[c.i*r+k],x.words[c.h*r+k]]);
      swaps(e,h,pairs,fan?x.fanBank.slice(c.lane*r,(c.lane+1)*r):[]);
    }
    function route(x,e,inv=false){
      if(!inv){for(const layer of net.layers)for(const c of layer)compareGate(x,c,e)}
      else for(let i=net.layers.length-1;i>=0;i--)for(let j=net.layers[i].length-1;j>=0;j--)reverse(e,g=>compareGate(x,net.layers[i][j],g));
    }
    function encode(x,e){
      if(!w)return;
      for(let i=0;i<N;i++)e(["CX",x.F[i],x.z[i]]);
      route(x,e);
      for(let i=0;i<w;i++)for(let k=0;k<r;k++)e(["CCX",x.flags[i],x.words[i*r+k],x.z[N+i*r+k]]);
      route(x,e,true);
    }
    function preparation(){
      const A=alloc();A.a("q",r*N);const F=A.a("F",N);
      if(w===0)return{name:"B_prepare",party:"B",A,steps:[]};
      if(w===N)return{name:"B_prepare",party:"B",A,steps:[e=>F.forEach(x=>e(["H",x]))]};
      const cnt=A.a("onehot",w+1),steps=[e=>e(["X",cnt[0]])];
      const prepFan=fastPrep?A.a("prepFanout",Math.max(0,Math.floor((w+1)/2)-1)):[];
      function advance(i,e){
        if(!fastPrep){for(let k=w;k>0;k--)swap(e,F[i],cnt[k-1],cnt[k]);return}
        // A cyclic right rotation equals two reversals. Each reversal
        // consists of disjoint swaps, so the coherent control can be fanned
        // out, used in parallel, and uncomputed.
        for(const len of [w,w+1]){
          const pairs=[];for(let j=0;j<Math.floor(len/2);j++)pairs.push([cnt[j],cnt[len-1-j]]);
          if(pairs.length)swaps(e,F[i],pairs,prepFan);
        }
      }
      for(let i=0;i<N;i++){
        steps.push(e=>{
          for(let j=0;j<=Math.min(i,w);j++){
            const den=M.cumulative(N-i,w-j),num=M.cumulative(N-i-1,w-j-1);
            if(num>0n)e(["RY",cnt[j],F[i],num,den]);
          }
        });
        if(i<N-1)steps.push(e=>advance(i,e));
      }
      steps.push(e=>{for(let i=N-2;i>=0;i--)reverse(e,g=>advance(i,g));e(["X",cnt[0]])});
      return{name:"B_prepare",party:"B",A,steps};
    }
    const a=mk("B_encode","B",true,w>0),p=mk("A_phase_erase","A",true,w>0),c=mk("B_correct","B",true,w>0);
    const stages=[preparation(),
      {name:"B_encode",party:"B",A:a.A,steps:[e=>encode(a,e)]},
      {name:"A_phase_erase",party:"A",A:p.A,steps:[e=>{if(w){route(p,e);for(let i=0;i<r*w;i++)e(["CZ",p.words[i],p.z[N+i]]);route(p,e,true)}for(const z of p.z)e(["H",z]);for(const z of p.z)e(["M",z])}]},
      {name:"B_correct",party:"B",A:c.A,steps:[e=>encode(c,e),e=>{for(let i=0;i<ell;i++)e(["ZC",c.z[i],i])},e=>reverse(e,g=>encode(c,g)),e=>c.F.forEach(x=>e(["H",x]))]}];
    return{stages,codeLen:ell,expected:Number(M.cumulative(N,w))/2**N,net,fan,fastPrep};
  }
  function list(s){const out=[];for(const f of s.steps)f(g=>out.push(g));return out}
  function set(a,ids,v){ids.forEach((x,i)=>a[x]=one(v,i))}
  function get(a,ids){return ids.reduce((v,x,i)=>v+(BigInt(a[x])<<BigInt(i)),0n)}
  function phaseParity(x){let b=0;while(x){b^=1;x&=x-1n}return b}
  function applyBasis(a,gs,m=0n){
    let phase=0;
    for(const [op,x,y,z] of gs){
      if(op==="X")a[x]^=1;
      else if(op==="CX")a[y]^=a[x];
      else if(op==="CCX")a[z]^=a[x]&a[y];
      else if(op==="CZ")phase^=a[x]&a[y];
      else if(op==="ZC")phase^=a[x]&one(m,y);
      else if(op==="CZC")phase^=a[x]&a[y]&one(m,z);
      else if(op==="H"||op==="M")continue;
      else throw Error("unexpected basis operation "+op);
    }
    return phase;
  }
  function packet(M,q,F,net){
    const {r,N,w}=M;if(!w)return 0n;
    const flags=Array.from({length:net.P},(_,i)=>i<N?one(F,i):0),data=Array.from({length:net.P},(_,i)=>i<N?(q>>BigInt(i*r))&(pow(r)-1n):0n);
    for(const l of net.layers)for(const {i,h,desc} of l)if(desc?flags[i]<flags[h]:flags[i]>flags[h]){
      [flags[i],flags[h]]=[flags[h],flags[i]];[data[i],data[h]]=[data[h],data[i]];
    }
    check(flags.every((x,i)=>!i||flags[i-1]>=x),"classical routing order");
    let z=F;for(let i=0;i<w;i++)if(flags[i])z|=data[i]<<BigInt(N+i*r);
    return z;
  }
  function weight(x){let w=0;while(x){w++;x&=x-1n}return w}
  let seed=0xd43173a9;
  function rand(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0}
  function rnd(n){let a=0n;for(let i=0;i<n;i+=32)a|=BigInt(rand())<<BigInt(i);return a&(pow(n)-1n)}
  function encodeTests(r,N,w,fan,exhaustive){
    const M=B.model(r,N,w),S=make(M,fan),T=S.stages[1],A=S.stages[2],C=S.stages[3],tg=list(T),ag=list(A),cg=list(C),tr=T.A.reg,ar=A.A.reg,cr=C.A.reg;
    let packets=0,phases=0,corrections=0;
    function visit(q,F){
      const z=packet(M,q,F,S.net),t=new Uint8Array(T.A.width());
      set(t,tr.q,q);set(t,tr.F,F);check(applyBasis(t,tg)===0,"encode phase");
      for(const [k,ids] of Object.entries(tr))check(get(t,ids)===(k==="q"?q:k==="F"?F:k==="code"?z:0n),"packet or encoder cleanup "+k);
      applyBasis(t,[...tg].reverse());for(const [k,ids] of Object.entries(tr))check(get(t,ids)===(k==="q"?q:k==="F"?F:0n),"inverse encoder "+k);
      packets++;
      const ps=exhaustive&&r*N<=4?Array.from({length:2**(r*N)},(_,i)=>BigInt(i)):[0n,pow(r*N)-1n,rnd(r*N)];
      for(const p of ps){
        const a=new Uint8Array(A.A.width());set(a,ar.p,p);set(a,ar.code,z);
        let expected=0;for(let i=0;i<N;i++)if(one(F,i))expected^=phaseParity((p&q)>>BigInt(i*r)&(pow(r)-1n));
        check(applyBasis(a,ag)===expected,"remote phase");
        for(const [k,ids] of Object.entries(ar))check(get(a,ids)===(k==="p"?p:k==="code"?z:0n),"Alice cleanup "+k);
        phases++;
      }
      for(const m of [0n,pow(S.codeLen)-1n,rnd(S.codeLen)]){
        const c=new Uint8Array(C.A.width());set(c,cr.q,q);set(c,cr.F,F);
        check(applyBasis(c,cg,m)===phaseParity(z&m),"corrected phase");
        for(const [k,ids] of Object.entries(cr))check(get(c,ids)===(k==="q"?q:k==="F"?F:0n),"Bob cleanup "+k);
        corrections++;
      }
    }
    if(exhaustive){for(let F=0n;F<pow(N);F++)if(weight(F)<=w)for(let q=0n;q<pow(r*N);q++)visit(q,F)}
    else for(let i=0;i<32;i++){let F=rnd(N);while(weight(F)>w)F&=F-1n;visit(rnd(r*N),F)}
    return{r,N,w,fan,exhaustive,packets,phases,corrections};
  }
  function refs(r,N){
    const m=pow(r*N)-1n;
    return [{p:0n,q:0n,ref:0,amp:.5},{p:m,q:m,ref:0,amp:-.5},{p:m,q:1n,ref:1,amp:.5},{p:1n,q:m,ref:2,amp:.5}];
  }
  function product(r,N){
    const qs=[],terms=[],K=pow(r*N),mask=pow(r)-1n;
    for(let q=0n;q<K;q++){let good=true;for(let i=0;i<N;i++)if(((q>>BigInt(i*r))&mask)===0n)good=false;if(good)qs.push(q)}
    const amp=1/Math.sqrt(Number(K)*qs.length);
    for(let p=0n;p<K;p++)for(const q of qs)terms.push({p,q,ref:0,amp});
    return terms;
  }
  function threshold(r,N,num,den){const M=B.model(r,N,N);for(let w=0;w<=N;w++)if(M.cumulative(N,w)*BigInt(den)>=pow(N)*BigInt(num))return w;throw Error("threshold")}
  function resource(r,N,w,fan,fastPrep=true){
    const M=B.model(r,N,w),S=make(M,fan,fastPrep);return B.totals(S.stages,M,S.codeLen);
  }
  function exactPlan(r,N,Bsize,num,den){
    check(N%Bsize===0,"equal blocks");
    const blocks=N/Bsize,M=B.model(r,Bsize,Bsize),choices=[{w:Bsize,cost:r*Bsize,mass:pow(Bsize),direct:true}];
    for(let w=0;w<Bsize;w++){
      const cost=w===0?0:Bsize+r*w;if(cost>=r*Bsize)continue;
      choices.push({w,cost,mass:M.cumulative(Bsize,w),direct:false});
    }
    // Exact DP: best dyadic numerator for each total communication budget.
    // Every block has denominator 2^Bsize, including direct blocks.
    let dp=new Map([[0,{mass:1n,counts:Array(choices.length).fill(0)}]]);
    for(let t=0;t<blocks;t++){
      const next=new Map();
      for(const [c,a] of dp)for(let i=0;i<choices.length;i++){
        const z=choices[i],k=c+z.cost,v=a.mass*z.mass,old=next.get(k);
        if(!old||old.mass<v){const counts=[...a.counts];counts[i]++;next.set(k,{mass:v,counts})}
      }
      dp=next;
    }
    const target=pow(N)*BigInt(num);
    const candidates=[...dp].filter(([_,v])=>v.mass*BigInt(den)>=target).sort((a,b)=>a[0]-b[0]);
    check(candidates.length,"DP feasible");
    const [cost,ans]=candidates[0];
    check([...dp].every(([c,v])=>c>=cost||v.mass*BigInt(den)<target),"DP minimal");
    const groups=choices.map((z,i)=>({...z,count:ans.counts[i]})).filter(z=>z.count>0);
    check(groups.reduce((a,z)=>a+z.count,0)===blocks&&groups.reduce((a,z)=>a+z.cost*z.count,0)===cost,"plan reconstruction");
    check(groups.reduce((a,z)=>a*z.mass**BigInt(z.count),1n)===ans.mass,"plan probability");
    return{cost,mass:ans.mass,groups,states:dp.size};
  }
  function planCost(r,N,Bsize,plan,cache){
    let total=0,serialDepth=0,seqA=0,seqB=0;
    const stages=[],implementations=[];
    for(const g of plan.groups){
      const k=[r,Bsize,g.w,g.direct].join(",");
      let x=cache.get(k);
      if(!x){
        const M=B.model(r,Bsize,g.w);
        const options=g.direct?[{kind:"direct",cost:B.totals(B.direct(M),M,r*Bsize)}]:[false,true].flatMap(fan=>[false,true].map(fastPrep=>({kind:(fan?"fanout":"serial")+(fastPrep?"-parallel-prep":"-ripple-prep"),cost:resource(r,Bsize,g.w,fan,fastPrep)})));
        options.sort((a,b)=>a.cost.depth-b.cost.depth||a.cost.total-b.cost.total);
        x={...options[0].cost,kind:options[0].kind};cache.set(k,x);
      }
      implementations.push({w:g.w,count:g.count,kind:x.kind,total:x.total,depth:x.depth});
      total+=g.count*x.total;serialDepth+=g.count*x.depth;
      seqA=Math.max(seqA,x.peakAlice+r*(N-Bsize));seqB=Math.max(seqB,x.peakBob+(r+1)*(N-Bsize));
      x.stages.forEach((s,i)=>{if(!stages[i])stages[i]={party:s.party,width:0,depth:0};stages[i].width+=g.count*s.width;stages[i].depth=Math.max(stages[i].depth,s.depth)});
    }
    const parallelDepth=stages.reduce((a,s)=>a+s.depth,0),peakAlice=Math.max(...stages.filter(s=>s.party==="A").map(s=>s.width)),peakBob=Math.max(...stages.filter(s=>s.party==="B").map(s=>s.width));
    const parallelSlotLayers=stages.reduce((a,s)=>a+(s.width+(s.party==="A"?(r+1)*N:r*N))*s.depth,0);
    return{total,serialDepth,parallelDepth,peakAlice,peakBob,serialPeakAlice:seqA,serialPeakBob:seqB,parallelSlotLayers,implementations};
  }
  function runAll(){
    const enc=[];
    for(const [r,N] of [[1,1],[1,3],[2,2],[2,3],[3,2]])for(let w=0;w<=N;w++)for(const fan of [false,true])enc.push(encodeTests(r,N,w,fan,true));
    for(const [r,N,w] of [[4,5,3],[8,8,6],[8,16,13],[16,17,10]])for(const fan of [false,true])enc.push(encodeTests(r,N,w,fan,false));
    const coherent=[];
    for(const [r,N,w] of [[1,1,0],[1,2,1],[1,3,1],[2,1,1],[2,2,1],[2,2,2]]){
      const M=B.model(r,N,w);
      for(const fan of [false,true])for(const fastPrep of [false,true]){const S=make(M,fan,fastPrep);coherent.push({r,N,w,fan,fastPrep,code:S.codeLen,product:B.simulate(M,product(r,N),false,null,false,S),reference:B.simulate(M,refs(r,N),false,null,false,S)})}
    }
    const comparisons=[];
    for(const [r,N,num,den] of [[2,4,3,4],[4,4,3,4],[4,8,9,10],[8,8,9,10],[4,16,9,10],[8,16,99,100]]){
      const w=threshold(r,N,num,den),M=B.model(r,N,w),a=resource(r,N,w,false,false),f=resource(r,N,w,true,false),ap=resource(r,N,w,false,true),fp=resource(r,N,w,true,true),old=B.totals(B.compress(M,true).stages,M,M.l),direct=B.totals(B.direct(M),M,r*N);
      const options=[{kind:"serial-ripple-prep",...a},{kind:"fanout-ripple-prep",...f},{kind:"serial-parallel-prep",...ap},{kind:"fanout-parallel-prep",...fp}];
      options.sort((a,b)=>a.depth-b.depth||a.total-b.total);
      const best=options[0];
      comparisons.push({r,N,w,target:num+"/"+den,fidelity:Number(M.cumulative(N,w))/2**N,packet:a.quantum,enumerative:M.l,serial:a,fanout:f,serialParallelPrep:ap,fanoutParallelPrep:fp,bestKind:best.kind,bestDepth:best.depth,old,direct,saved:r*N-a.quantum,breakEven:a.quantum<r*N?{numerator:best.depth-direct.depth,denominator:r*N-a.quantum}:null});
    }
    const plans=[],cache=new Map();
    for(const [r,N] of [[8,128],[16,128],[8,256]])for(const b of [4,8,16,32,64,128,256].filter(b=>b<=N)){
      const p=exactPlan(r,N,b,99,100),c=planCost(r,N,b,p,cache),direct=B.totals(B.direct(B.model(r,N,N)),B.model(r,N,N),r*N),saved=r*N-p.cost;
      plans.push({r,N,block:b,quantum:p.cost,classical:p.cost,saved,fidelity:Number(p.mass)/2**N,mass:p.mass.toString(),dpStates:p.states,groups:p.groups.map(g=>({...g,mass:g.mass.toString()})),...c,parallelBreakEven:saved?{numerator:c.parallelDepth-direct.depth,denominator:saved}:null});
    }
    return{status:"CCG09_ROUTING_PASS",enc,coherent,comparisons,plans,counts:{configurations:enc.length,packets:enc.reduce((s,x)=>s+x.packets,0),phases:enc.reduce((s,x)=>s+x.phases,0),corrections:enc.reduce((s,x)=>s+x.corrections,0),coherent:coherent.length*2,plans:plans.length}};
  }
  function emit(r,N,w,fan=true,fastPrep=true){
    const M=B.model(r,N,w),S=make(M,fan,fastPrep);
    return{r,N,w,fan,fastPrep,packetBits:S.codeLen,fidelity:S.expected,stages:S.stages.map(s=>({name:s.name,party:s.party,width:s.A.width(),registers:s.A.reg,gates:list(s)}))};
  }
  return{runAll,emit,make,encodeTests,resource,exactPlan};
}
const api=CCG09(require("./compiler08.js")());
if(require.main===module){const args=process.argv.slice(2);const result=args[0]==="--emit"?api.emit(...args.slice(1,4).map(Number),args[4]!=="serial"):api.runAll();console.log(JSON.stringify(result,(_,v)=>typeof v==="bigint"?String(v):v,2));}
module.exports=CCG09;
