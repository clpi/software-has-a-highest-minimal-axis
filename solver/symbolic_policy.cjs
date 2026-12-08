'use strict';
// Exact symbolic projection of ordered finite contingent policies.
function invariant(ok, message) {
  if (!ok) throw new Error(message);
}

function nat(x) {
  invariant((typeof x === "number" && Number.isSafeInteger(x) && x >= 0) ||
    (typeof x === "string" && /^(0|[1-9][0-9]*)$/.test(x)), "expected exact natural");
  return BigInt(x);
}

function idx(x, limit) {
  invariant(Number.isSafeInteger(x) && x >= 0 && x < limit, "index out of range");
  return x;
}

function identity(x) {
  invariant((typeof x === "string" && x.length > 0) ||
    (typeof x === "number" && Number.isSafeInteger(x) && x >= 0), "invalid action/outcome identity");
  return x;
}

function key(p) { return p.join(","); }

function join(a,b) { return a.map((x,i) => x > b[i] ? x : b[i]); }

function le(a,b) { return a.every((x,i) => x <= b[i]); }

function put(map,p,count,first) {
  if (count === 0n) return;
  const k=key(p), old=map.get(k);
  map.set(k,{p,count:count+(old?.count??0n),first:old && old.first<first?old.first:first});
}

function single(p) {
  const m=new Map();
  if (p!==null) put(m,p,1n,0n);
  return m;
}

function multiply(left,right,radix,work) {
  const m=new Map();
  for(const a of left.values()) for(const b of right.values()) {
    work.products++;
    put(m,join(a.p,b.p),a.count*b.count,a.first*radix+b.first);
  }
  return m;
}

function mass(hist,weights) {
  let count=0n;
  for(const [k,v] of hist) count+=v.count*(weights.get(k)??0n);
  return count;
}

function model(raw) {
  invariant(raw && Number.isSafeInteger(raw.dimensions) && raw.dimensions>0, "invalid dimensions");
  invariant(Array.isArray(raw.states)&&raw.states.length>0,"empty state set");
  const d=raw.dimensions;
  const states=raw.states.map(s=>{
    invariant(s&&Array.isArray(s.actions)&&s.actions.length>0,"empty action menu");
    invariant(s.terminal===null || (Array.isArray(s.terminal)&&s.terminal.length===d),"terminal width");
    const seen=new Set();
    const actions=s.actions.map(a=>{
      const id=identity(a.id), k=JSON.stringify(id);
      invariant(!seen.has(k),"duplicate action");seen.add(k);
      invariant(Array.isArray(a.outcomes)&&a.outcomes.length>0,"empty outcome menu");
      const out=new Set();
      return {id,outcomes:a.outcomes.map(o=>{
        const oid=identity(o.id),k=JSON.stringify(oid);
        invariant(!out.has(k),"duplicate outcome");out.add(k);
        return {id:oid,next:idx(o.next,raw.states.length)};
      })};
    });
    return {terminal:s.terminal===null?null:s.terminal.map(nat),actions};
  });
  return {d,states};
}

function zeroWork() {return {validated:0,reused:0,built:0,products:0,comparisons:0};}

class Atlas {
  #versions=[];
  #index=new Map();
  #get(v) {return this.#versions[idx(v,this.#versions.length)];}
  prepare(raw,state,horizon) {
    const m=model(raw), work=zeroWork(), live=new Map();
    idx(state,m.states.length);
    invariant(Number.isSafeInteger(horizon)&&horizon>=0&&horizon<=512,"horizon outside supported range 0..512");
    const build=(s,h)=>{
      const local=s+":"+h;
      if(live.has(local))return live.get(local);
      work.validated++;
      const input=m.states[s], p=input.terminal;
      const actions=h===0?[]:input.actions.map(a=>({id:a.id,children:a.outcomes.map(o=>({id:o.id,node:build(o.next,h-1)}))}));
      // Exact serialized structural signature, not a hash or a proof of foreign semantic identity.
      const signature=JSON.stringify([m.d,s,h,h===0?(p===null?null:key(p)):actions.map(a=>[a.id,a.children.map(c=>[c.id,c.node.version])])]);
      if(this.#index.has(signature)){
        work.reused++;
        const n=this.#get(this.#index.get(signature));live.set(local,n);return n;
      }
      let total=1n,hist=single(p),valid=p===null?0n:1n;
      if(h>0){
        total=0n;hist=new Map();valid=0n;
        for(const a of actions){
          const children=a.children, suffix=new Array(children.length+1);
          const radices=new Array(children.length+1).fill(1n);
          suffix[children.length]=single(Array(m.d).fill(0n));
          for(let i=children.length-1;i>=0;i--){
            const child=children[i].node;
            radices[i]=child.total*radices[i+1];
            suffix[i]=multiply(child.hist,suffix[i+1],radices[i+1],work);
          }
          a.suffix=suffix;a.radices=radices;a.offset=total;a.total=radices[0];
          for(const v of suffix[0].values()){
            put(hist,v.p,v.count,total+v.first);valid+=v.count;
          }
          total+=a.total;
        }
      }
      const frontier=[];
      for(const v of hist.values()){
        let dominated=false;
        for(const u of hist.values()){
          if(u===v)continue;
          work.comparisons++;
          if(le(u.p,v.p)){dominated=true;break;}
        }
        if(!dominated)frontier.push(v);
      }
      frontier.sort((a,b)=>a.first<b.first?-1:a.first>b.first?1:0);
      const n={version:this.#versions.length,state:s,h,d:m.d,actions,total,valid,hist,frontier,p:h===0?p:null};
      this.#versions.push(n);this.#index.set(signature,n.version);live.set(local,n);work.built++;
      return n;
    };
    const root=build(state,horizon);
    return {...this.summary(root.version),work,archive:this.#versions.length};
  }
  summary(version) {
    const n=this.#get(version);
    const row=v=>({profile:v.p.map(String),count:String(v.count),first:String(v.first)});
    return {version,state:n.state,horizon:n.h,policies:String(n.total),feasible:String(n.valid),
      frontier_identities:String(n.frontier.reduce((sum,v)=>sum+v.count,0n)),
      profiles:[...n.hist.values()].sort((a,b)=>a.first<b.first?-1:a.first>b.first?1:0).map(row),
      frontier:n.frontier.map(row)};
  }
  #split(n,rank) {
    invariant(rank>=0n&&rank<n.total,"policy rank out of range");
    if(n.h===0)return null;
    const a=n.actions.find(a=>rank<a.offset+a.total);
    let r=rank-a.offset;
    return {a,children:a.children.map((c,i)=>{
      const digit=r/a.radices[i+1];r%=a.radices[i+1];
      return {id:c.id,node:c.node,rank:digit};
    })};
  }
  #profile(n,rank) {
    invariant(rank>=0n&&rank<n.total,"policy rank out of range");
    if(n.valid===0n)return null;
    if(n.hist.size===1&&n.valid===n.total)return n.hist.values().next().value.p;
    if(n.h===0)return n.p;
    let p=Array(n.d).fill(0n);
    for(const c of this.#split(n,rank).children){
      const v=this.#profile(c.node,c.rank);
      if(v===null)return null;
      p=join(p,v);
    }
    return p;
  }
  inspect(version,id) {
    const n=this.#get(version),rank=nat(id), step=this.#split(n,rank),p=this.#profile(n,rank);
    return {version,id:String(rank),state:n.state,horizon:n.h,profile:p===null?null:p.map(String),
      frontier:p!==null&&n.frontier.some(v=>key(v.p)===key(p)),
      action:step===null?null:step.a.id,
      after:step===null?[]:step.children.map(c=>({outcome:c.id,version:c.node.version,id:String(c.rank)}))};
  }
  // Weighted order statistic over the original ordered policy space.
  // Every feasible policy occurs weight(profile) times, contiguously.
  #weighted(n,weights,ordinal){
    invariant(ordinal>=0n&&ordinal<mass(n.hist,weights),"weighted ordinal out of range");
    // When every identity has equal positive multiplicity, mixed-radix rank is direct.
    if(n.valid===n.total&&n.hist.size===1){
      const v=n.hist.values().next().value,w=weights.get(key(v.p));
      return {rank:ordinal/w,p:v.p,rest:ordinal%w};
    }
    if(n.h===0)return {rank:0n,p:n.p,rest:ordinal};
    let action;
    for(const a of n.actions){
      const count=mass(a.suffix[0],weights);
      if(ordinal<count){action=a;break;}
      ordinal-=count;
    }
    invariant(action!==undefined,"missing weighted action");
    let prefix=Array(n.d).fill(0n),rank=action.offset;
    for(let i=0;i<action.children.length;i++){
      const child=action.children[i].node, suffix=action.suffix[i+1], childWeights=new Map();
      for(const [k,v] of child.hist){
        let w=0n;
        for(const z of suffix.values()) w+=z.count*(weights.get(key(join(join(prefix,v.p),z.p)))??0n);
        if(w>0n)childWeights.set(k,w);
      }
      const chosen=this.#weighted(child,childWeights,ordinal);
      rank+=chosen.rank*action.radices[i+1];
      prefix=join(prefix,chosen.p);ordinal=chosen.rest;
    }
    return {rank,p:prefix,rest:ordinal};
  }
  select(version,profile,ordinal){
    const n=this.#get(version);
    invariant(Array.isArray(profile)&&profile.length===n.d,"profile width");
    const p=profile.map(nat),k=key(p),v=n.hist.get(k),r=nat(ordinal);
    invariant(v&&r<v.count,"profile ordinal out of range");
    const chosen=this.#weighted(n,new Map([[k,1n]]),r);
    invariant(chosen.rest===0n&&key(chosen.p)===k,"weighted selection invariant");
    return this.inspect(version,String(chosen.rank));
  }
  optimize(version,weights,kind="envelope",preferred=null) {
    const n=this.#get(version);
    invariant(Array.isArray(weights)&&weights.length===n.d,"weights width");
    const w=weights.map(nat);
    invariant(kind==="envelope"||kind==="scalar","unknown objective");
    if(n.valid===0n)return null;
    let best=null;
    if(kind==="envelope"){
      const dot=p=>p.reduce((s,x,i)=>s+x*w[i],0n);
      for(const v of n.frontier){
        const score=dot(v.p);
        if(!best||score<best.score||(score===best.score&&v.first<best.rank))best={score,rank:v.first};
      }
      if(preferred!==null){
        const r=nat(preferred),p=this.#profile(n,r);
        if(p!==null&&n.frontier.some(v=>key(v.p)===key(p))&&dot(p)===best.score)best.rank=r;
      }
    } else {
      // Scalar minimax must not weight coordinate envelopes: retain terminal correlation.
      // Independent dynamic program over the same archived action/child structure.
      const cache=new Map(), dot=p=>p.reduce((s,x,i)=>s+x*w[i],0n);
      const solve=node=>{
        if(cache.has(node.version))return cache.get(node.version);
        let result=null;
        if(node.h===0){if(node.p!==null)result={score:dot(node.p),rank:0n};}
        else for(const a of node.actions){
          let score=0n,rank=a.offset,ok=true;
          for(let i=0;i<a.children.length;i++){
            const c=solve(a.children[i].node);
            if(c===null){ok=false;break;}
            if(c.score>score)score=c.score;
            rank+=c.rank*a.radices[i+1];
          }
          if(ok&&(!result||score<result.score))result={score,rank};
        }
        cache.set(node.version,result);return result;
      };
      invariant(preferred===null,"preferred identity only supported for envelope");
      best=solve(n);
    }
    return {objective:kind,score:String(best.score),policy:this.inspect(version,String(best.rank))};
  }
}

function selftest(){
  let seed=0x7350a119;
  const random=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
  let cases=0,identities=0,selections=0,edits=0;
  // Independent explicit policy enumerator retains complete terminal vectors.
  // It does not use histogram multiplication or the weighted selector.
  const oracle=(m,s,h)=>{
    if(!h)return [{action:null,after:[],leaves:[m.states[s].terminal]}];
    const rows=[];
    for(const a of m.states[s].actions){
      let combinations=[[]];
      for(const o of a.outcomes){
        const next=[];
        for(const prefix of combinations)for(const child of oracle(m,o.next,h-1))next.push([...prefix,child]);
        combinations=next;
      }
      for(const after of combinations)rows.push({action:a.id,after,leaves:after.flatMap(c=>c.leaves)});
    }
    return rows;
  };
  const summarize=(row,d)=>row.leaves.includes(null)?null:Array.from({length:d},(_,i)=>Math.max(...row.leaves.map(p=>p[i])));
  const verify=(atlas,m,s,h)=>{
    const result=atlas.prepare(m,s,h),rows=oracle(m,s,h),profiles=rows.map(r=>summarize(r,m.dimensions));
    const buckets=new Map();
    profiles.forEach((p,i)=>{if(p!==null){const k=p.join(",");if(!buckets.has(k))buckets.set(k,[]);buckets.get(k).push(i);}});
    const nondominated=p=>p!==null&&!profiles.some(q=>q!==null&&q.every((x,i)=>x<=p[i])&&q.some((x,i)=>x<p[i]));
    invariant(result.policies===String(rows.length),"oracle total");
    invariant(result.feasible===String(profiles.filter(p=>p!==null).length),"oracle feasible");
    invariant(result.frontier_identities===String(profiles.filter(nondominated).length),"oracle frontier count");
    invariant(result.profiles.length===buckets.size,"oracle distinct profiles");
    for(const b of result.profiles){
      const ranks=buckets.get(b.profile.join(","));
      invariant(ranks&&b.count===String(ranks.length)&&b.first===String(ranks[0]),"oracle bucket count/first");
      for(let j=0;j<ranks.length;j++){
        invariant(atlas.select(result.version,b.profile,String(j)).id===String(ranks[j]),"oracle bucket rank selection");selections++;
      }
    }
    for(let i=0;i<rows.length;i++){
      const row=atlas.inspect(result.version,String(i)),p=profiles[i];
      invariant(JSON.stringify(row.profile)===JSON.stringify(p?.map(String)??null),"oracle profile");
      invariant(row.action===rows[i].action&&row.frontier===nondominated(p),"oracle action/frontier");
      // Reconstruct selected identity's immediate continuation profile recursively.
      function compare(got,want){
        invariant(got.action===want.action&&got.after.length===want.after.length,"oracle continuation");
        for(let k=0;k<got.after.length;k++){
          const ref=got.after[k];compare(atlas.inspect(ref.version,ref.id),want.after[k]);
        }
      }
      compare(row,rows[i]);identities++;
    }
    const w=Array.from({length:m.dimensions},()=>random(4));
    const dot=p=>p.reduce((a,x,i)=>a+x*w[i],0);
    for(const kind of ["scalar","envelope"]){
      const scores=rows.map((r,i)=>profiles[i]===null||kind==="envelope"&&!nondominated(profiles[i])?Infinity:
        kind==="envelope"?dot(profiles[i]):Math.max(...r.leaves.map(dot)));
      const min=Math.min(...scores),actual=atlas.optimize(result.version,w,kind);
      invariant(min===Infinity?actual===null:Number(actual.score)===min,"oracle optimum");
      if(min!==Infinity&&kind==="envelope")invariant(actual.policy.id===String(scores.indexOf(min)),"oracle envelope tie");
    }
    cases++;return result;
  };
  const a=new Atlas();
  for(let t=0;t<140;t++){
    const d=1+random(3), n=1+random(4);
    const m={dimensions:d,states:Array.from({length:n},()=>({
      terminal:random(7)===0?null:Array.from({length:d},()=>random(9)),
      actions:Array.from({length:1+random(2)},(_,i)=>({id:i,outcomes:Array.from({length:1+random(2)},(_,j)=>({id:j,next:random(n)}))}))
    }))};
    const s=random(n),h=random(4),original=verify(a,m,s,h);
    const altered=JSON.parse(JSON.stringify(m));altered.states[random(n)].terminal=Array(d).fill(random(11));
    verify(a,altered,s,h);
    const restored=verify(a,m,s,h);
    invariant(original.version===restored.version&&restored.work.built===0,"exact rollback");edits++;
  }
  // Correlated outcomes, equal-profile identity multiplicity, and a dominated child
  // that remains globally nondominated after another outcome masks it.
  const fixture={dimensions:2,states:[
    {terminal:[0,0],actions:[{id:"trade",outcomes:[{id:"l",next:1},{id:"r",next:2}]},{id:"flat",outcomes:[{id:"x",next:3}]}]},
    ...[[0,10],[10,0],[6,6]].map((p,i)=>({terminal:p,actions:[{id:0,outcomes:[{id:0,next:i+1}]}]}))
  ]};
  const c=verify(a,fixture,0,1);
  invariant(a.optimize(c.version,[1,1],"scalar").policy.action==="trade"&&a.optimize(c.version,[1,1]).policy.action==="flat","correlation control");
  const binary={dimensions:2,states:[{terminal:[0,0],actions:[0,1].map(id=>({id,outcomes:[{id:0,next:0},{id:1,next:0}]}))}]};
  const big=new Atlas(), b=big.prepare(binary,0,16),count=1n<<65535n;
  invariant(b.policies===String(count)&&b.frontier_identities===b.policies&&b.work.built===17,"compressed binary count");
  for(const r of [0n,1n,count/2n,count-1n])invariant(big.select(b.version,[0,0],String(r)).id===String(r),"large ordinal");
  const mask={dimensions:1,states:[
    {terminal:[0],actions:[{id:0,outcomes:[{id:0,next:1},{id:1,next:2}]}]},
    {terminal:[0],actions:[{id:0,outcomes:[{id:0,next:3}]},{id:1,outcomes:[{id:0,next:4}]}]},
    {terminal:[0],actions:[{id:0,outcomes:[{id:0,next:5}]}]},
    ...[1,2,3].map((x,i)=>({terminal:[x],actions:[{id:0,outcomes:[{id:0,next:i+3}]}]}))
  ]};
  const masked=verify(a,mask,0,2);
  invariant(masked.frontier_identities==="2"&&masked.frontier.length===1&&masked.frontier[0].profile[0]==="3","masked dominated child identity");
  let rejected=0;
  for(const f of [()=>big.inspect(b.version,b.policies),()=>big.select(b.version,[0,0],b.policies),
    ()=>big.inspect(-1,0),()=>big.prepare({...binary,states:[{...binary.states[0],actions:[binary.states[0].actions[0],binary.states[0].actions[0]]}]},0,1),
    ()=>big.prepare({...binary,states:[{...binary.states[0],terminal:[9007199254740992,0]}]},0,1)]){
    try{f();}catch(e){rejected++;}
  }
  invariant(rejected===5,"negative controls");
  return {cases,identities,selections,edits,rejected,binary_horizon:16,binary_count_bits:65536,binary_versions:b.work.built,binary_profile_products:b.work.products,binary_comparisons:b.work.comparisons};
}

module.exports = {Atlas,selftest};
if (require.main === module) console.log(JSON.stringify(selftest()));
