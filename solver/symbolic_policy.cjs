"use strict";
// Ordered policy structure is shared; objective projections are demand-driven.
const LIMITS=Object.freeze({nodes:100000,edges:1000000,dimensions:4096,countBits:1048576,
  profiles:100000,products:2000000,comparisons:20000000,predicateNodes:4096,predicateDepth:64});
function invariant(ok,message){if(!ok)throw new Error(message);}
function nat(x){
  invariant((typeof x==="number"&&Number.isSafeInteger(x)&&x>=0)||
    (typeof x==="string"&&x.length<=400000&&/^(0|[1-9][0-9]*)$/.test(x)),"expected exact natural");
  return BigInt(x);
}
function idx(x,limit){invariant(Number.isSafeInteger(x)&&x>=0&&x<limit,"index out of range");return x;}
function identity(x){invariant((typeof x==="string"&&x.length>0&&x.length<=100000)||
  (typeof x==="number"&&Number.isSafeInteger(x)&&x>=0),"invalid action/outcome identity");return x;}
function keys(value,required,optional=[]){
  invariant(value&&typeof value==="object"&&!Array.isArray(value),"expected object");
  invariant(required.every(k=>Object.hasOwn(value,k))&&Object.keys(value).every(k=>required.includes(k)||optional.includes(k)),"unexpected or missing fields");
}
function key(p){return p.join(",");}
function join(a,b){return a.map((x,i)=>x>b[i]?x:b[i]);}
function le(a,b){return a.every((x,i)=>x<=b[i]);}
function bitLength(x){return x===0n?0:x.toString(2).length;}
function countedProduct(a,b,work){
  if(a===0n||b===0n)return 0n;
  invariant(bitLength(a)+bitLength(b)-1<=LIMITS.countBits,"policy count exceeds bit budget");
  const n=a*b;invariant(bitLength(n)<=LIMITS.countBits,"policy count exceeds bit budget");
  work.count_products++;return n;
}
function countedSum(a,b){const n=a+b;invariant(bitLength(n)<=LIMITS.countBits,"policy count exceeds bit budget");return n;}
function put(map,p,count,first){
  if(count===0n)return;
  const k=key(p),old=map.get(k);
  invariant(old!==undefined||map.size<LIMITS.profiles,"profile bucket budget exceeded");
  map.set(k,{p,count:count+(old?.count??0n),first:old&&old.first<first?old.first:first});
}
function single(p){const m=new Map();if(p!==null)put(m,p,1n,0n);return m;}
function multiply(left,right,radix,work){
  const m=new Map();
  for(const a of left.values())for(const b of right.values()){
    invariant(++work.products<=LIMITS.products,"profile product budget exceeded");
    work.profile_cells+=a.p.length;
    invariant(work.profile_cells<=LIMITS.products,"profile coordinate work budget exceeded");
    put(m,join(a.p,b.p),a.count*b.count,a.first*radix+b.first);
  }
  return m;
}
function mass(hist,weights){let n=0n;for(const [k,v]of hist)n+=v.count*(weights.get(k)??0n);return n;}
function zeroWork(){return {validated:0,reused:0,built:0,count_products:0,histograms:0,
  products:0,comparisons:0,profile_cells:0,predicate_nodes:0,predicate_reused:0,scalar_nodes:0,scalar_reused:0,rank_nodes:0};}
function width(values,d,label){invariant(Array.isArray(values)&&values.length===d,label+" width");return values;}
function model(raw,layered=false){
  invariant(raw&&Number.isSafeInteger(raw.dimensions)&&raw.dimensions>0&&raw.dimensions<=LIMITS.dimensions,"invalid dimensions");
  invariant(Array.isArray(raw.states)&&raw.states.length>0&&raw.states.length<=LIMITS.nodes,"invalid state set");
  const d=raw.dimensions;let edges=0;
  const states=raw.states.map((s,index)=>{
    invariant(s&&Array.isArray(s.actions),"invalid action menu");
    if(layered)invariant(Number.isSafeInteger(s.horizon)&&s.horizon>=0&&s.horizon<=512,"invalid node horizon");
    const leaf=layered&&s.horizon===0;
    invariant(leaf?s.actions.length===0:s.actions.length>0,"empty or nonterminal leaf action menu");
    invariant(s.terminal===null||(Array.isArray(s.terminal)&&s.terminal.length===d),"terminal width");
    if(layered&&!leaf)invariant(s.terminal===null,"internal DAG terminal must be null");
    const seen=new Set();
    const actions=s.actions.map(a=>{
      const id=identity(a.id),k=JSON.stringify(id);invariant(!seen.has(k),"duplicate action");seen.add(k);
      invariant(Array.isArray(a.outcomes)&&a.outcomes.length>0,"empty outcome menu");const out=new Set();
      return {id,outcomes:a.outcomes.map(o=>{
        invariant(++edges<=LIMITS.edges,"edge budget exceeded");
        const oid=identity(o.id),k=JSON.stringify(oid);invariant(!out.has(k),"duplicate outcome");out.add(k);
        const next=idx(o.next,raw.states.length);
        if(layered){invariant(next<index,"DAG child must precede parent");invariant(raw.states[next].horizon===s.horizon-1,"DAG horizon does not decrease by one");}
        return {id:oid,next};
      })};
    });
    return {terminal:s.terminal===null?null:s.terminal.map(nat),actions,horizon:layered?s.horizon:null};
  });
  return {d,states,layered};
}
function predicate(raw,d){
  let visited=0;
  function parse(value,depth){
    invariant(depth<=LIMITS.predicateDepth&&++visited<=LIMITS.predicateNodes,"predicate budget exceeded");
    if(value===undefined)value={op:"true"};
    invariant(value&&typeof value==="object"&&!Array.isArray(value)&&typeof value.op==="string","invalid predicate");
    switch(value.op){
      case "true":case "false":keys(value,["op"]);return {op:value.op};
      case "caps":keys(value,["op","values"]);return {op:"caps",values:width(value.values,d,"caps").map(x=>x===null?null:String(nat(x)))};
      case "linear":keys(value,["op","weights","bound"]);return {op:"linear",weights:width(value.weights,d,"weights").map(x=>String(nat(x))),bound:String(nat(value.bound))};
      case "and":case "or":keys(value,["op","args"]);invariant(Array.isArray(value.args),"predicate arguments must be an array");return {op:value.op,args:value.args.map(x=>parse(x,depth+1))};
      case "not":keys(value,["op","arg"]);return {op:"not",arg:parse(value.arg,depth+1)};
      default:throw new Error("unknown predicate operation");
    }
  }
  const normalized=parse(raw,0);
  function compile(p){
    switch(p.op){
      case "true":return ()=>true;
      case "false":return ()=>false;
      case "caps":{const values=p.values.map(x=>x===null?null:BigInt(x));return v=>values.every((b,i)=>b===null||v[i]<=b);}
      case "linear":{const w=p.weights.map(BigInt),b=BigInt(p.bound);return v=>v.reduce((s,x,i)=>s+x*w[i],0n)<=b;}
      case "and":{const fs=p.args.map(compile);return v=>fs.every(f=>f(v));}
      case "or":{const fs=p.args.map(compile);return v=>fs.some(f=>f(v));}
      case "not":{const f=compile(p.arg);return v=>!f(v);}
    }
  }
  return {value:normalized,key:JSON.stringify(normalized),test:compile(normalized)};
}
class Atlas {
  #versions=[];#index=new Map();#histories=new Map();#families=new Map();#scalars=new Map();#frontiers=[];
  #get(v){return this.#versions[idx(v,this.#versions.length)];}
  #structural(raw,state,horizon,layered,eager){
    const m=model(raw,layered),work=zeroWork(),live=new Map(),staged=[],index=new Map();
    idx(state,m.states.length);invariant(Number.isSafeInteger(horizon)&&horizon>=0&&horizon<=512,"horizon outside supported range 0..512");
    if(layered)invariant(m.states[state].horizon===horizon,"root horizon mismatch");
    const build=(s,h)=>{
      const local=s+":"+h;if(live.has(local))return live.get(local);
      invariant(++work.validated<=LIMITS.nodes,"reachable node budget exceeded");
      const input=m.states[s],p=input.terminal;
      if(layered)invariant(input.horizon===h,"node horizon mismatch");
      const actions=h===0?[]:input.actions.map(a=>({id:a.id,children:a.outcomes.map(o=>({id:o.id,node:build(o.next,h-1)}))}));
      const signature=JSON.stringify([m.d,s,h,h===0?(p===null?null:key(p)):actions.map(a=>[a.id,a.children.map(c=>[c.id,c.node.version])])]);
      const known=index.get(signature)??this.#index.get(signature);
      if(known!==undefined){work.reused++;const n=known<this.#versions.length?this.#get(known):staged[known-this.#versions.length];live.set(local,n);return n;}
      let total=1n,valid=p===null?0n:1n,uniform=h===0?p:null;
      if(h>0){
        total=0n;valid=0n;let first=true;
        for(const a of actions){
          const radices=new Array(a.children.length+1).fill(1n);let accepted=1n,u=Array(m.d).fill(0n);
          for(let i=a.children.length-1;i>=0;i--){
            const child=a.children[i].node;radices[i]=countedProduct(child.total,radices[i+1],work);
            accepted=countedProduct(accepted,child.valid,work);
            u=u===null||child.uniform===null?null:join(child.uniform,u);
          }
          a.radices=radices;a.offset=total;a.total=radices[0];
          total=countedSum(total,a.total);valid=countedSum(valid,accepted);
          if(first){uniform=u;first=false;}else if(uniform===null||u===null||key(uniform)!==key(u))uniform=null;
        }
      }
      const n={version:this.#versions.length+staged.length,state:s,h,d:m.d,actions,total,valid,uniform,p:h===0?p:null};
      staged.push(n);index.set(signature,n.version);live.set(local,n);work.built++;return n;
    };
    const root=build(state,horizon),histLocal=new Map();
    if(eager)this.#histogram(root,work,histLocal);
    for(const node of staged)this.#versions.push(node);for(const [k,v]of index)this.#index.set(k,v);
    for(const [k,v]of histLocal)this.#histories.set(k,v);
    return {...(eager?this.#summary(root,this.#histories.get(root.version)):this.#structure(root)),work,archive:this.#versions.length};
  }
  compile(raw,state,horizon){return this.#structural(raw,state,horizon,false,false);}
  prepare(raw,state,horizon){return this.#structural(raw,state,horizon,false,true);}
  compileDAG(projection){
    invariant(projection&&projection.schema===1&&Array.isArray(projection.nodes),"invalid native DAG schema");
    return this.#structural({dimensions:projection.dimensions,states:projection.nodes},projection.root,projection.horizon,true,false);
  }
  #structure(n){return {version:n.version,state:n.state,horizon:n.h,policies:String(n.total),feasible:String(n.valid),profile_materialized:this.#histories.has(n.version)};}
  structure(version){return {...this.#structure(this.#get(version)),archive:this.#versions.length};}
  #histogram(n,work,local){
    if(local.has(n.version))return local.get(n.version);
    if(this.#histories.has(n.version))return this.#histories.get(n.version);
    work.histograms++;let hist=single(n.p),actionData=[];
    if(n.h>0){hist=new Map();for(const a of n.actions){
      const suffix=new Array(a.children.length+1);suffix[a.children.length]=single(Array(n.d).fill(0n));
      for(let i=a.children.length-1;i>=0;i--)suffix[i]=multiply(this.#histogram(a.children[i].node,work,local).hist,suffix[i+1],a.radices[i+1],work);
      for(const v of suffix[0].values())put(hist,v.p,v.count,a.offset+v.first);
      actionData.push({action:a,suffix});
    }}
    const frontier=[];
    for(const v of hist.values()){
      let dominated=false;for(const u of hist.values()){
        if(u===v)continue;invariant(++work.comparisons<=LIMITS.comparisons,"dominance comparison budget exceeded");
        if(le(u.p,v.p)){dominated=true;break;}
      }if(!dominated)frontier.push(v);
    }
    frontier.sort((a,b)=>a.first<b.first?-1:a.first>b.first?1:0);
    const result={hist,frontier,actionData};local.set(n.version,result);return result;
  }
  #summary(n,h){const row=v=>({profile:v.p.map(String),count:String(v.count),first:String(v.first)});
    return {version:n.version,state:n.state,horizon:n.h,policies:String(n.total),feasible:String(n.valid),
      frontier_identities:String(h.frontier.reduce((s,v)=>s+v.count,0n)),
      profiles:[...h.hist.values()].sort((a,b)=>a.first<b.first?-1:a.first>b.first?1:0).map(row),frontier:h.frontier.map(row)};
  }
  summary(version){const n=this.#get(version),local=new Map(),h=this.#histogram(n,zeroWork(),local);for(const [k,v]of local)this.#histories.set(k,v);return this.#summary(n,h);}
  #split(n,rank){
    invariant(rank>=0n&&rank<n.total,"policy rank out of range");if(n.h===0)return null;
    const a=n.actions.find(a=>rank<a.offset+a.total);let r=rank-a.offset;
    return {a,children:a.children.map((c,i)=>{const digit=r/a.radices[i+1];r%=a.radices[i+1];return {id:c.id,node:c.node,rank:digit};})};
  }
  #policy(n,rank){const step=this.#split(n,rank);return {version:n.version,id:String(rank),state:n.state,horizon:n.h,
    action:step===null?null:step.a.id,after:step===null?[]:step.children.map(c=>({outcome:c.id,version:c.node.version,id:String(c.rank)}))};}
  follow(version,id){return this.#policy(this.#get(version),nat(id));}
  #profile(n,rank,memo){
    invariant(rank>=0n&&rank<n.total,"policy rank out of range");if(n.valid===0n)return null;if(n.uniform!==null)return n.uniform;
    const k=n.version+":"+rank;if(memo.has(k))return memo.get(k);
    if(n.h===0)return n.p;let p=Array(n.d).fill(0n);
    for(const c of this.#split(n,rank).children){const v=this.#profile(c.node,c.rank,memo);if(v===null){p=null;break;}p=join(p,v);}
    memo.set(k,p);return p;
  }
  inspect(version,id){
    const n=this.#get(version),rank=nat(id),policy=this.#policy(n,rank),local=new Map(),h=this.#histogram(n,zeroWork(),local),p=this.#profile(n,rank,new Map());
    for(const [k,v]of local)this.#histories.set(k,v);
    return {...policy,profile:p===null?null:p.map(String),frontier:p!==null&&h.frontier.some(v=>key(v.p)===key(p))};
  }
  #weighted(n,weights,ordinal){
    const h=this.#histories.get(n.version);invariant(h!==undefined,"histogram was not prepared");
    invariant(ordinal>=0n&&ordinal<mass(h.hist,weights),"weighted ordinal out of range");
    if(n.valid===n.total&&h.hist.size===1){const v=h.hist.values().next().value,w=weights.get(key(v.p));return {rank:ordinal/w,p:v.p,rest:ordinal%w};}
    if(n.h===0)return {rank:0n,p:n.p,rest:ordinal};let chosen;
    for(const a of h.actionData){const count=mass(a.suffix[0],weights);if(ordinal<count){chosen=a;break;}ordinal-=count;}
    invariant(chosen!==undefined,"missing weighted action");const action=chosen.action;let prefix=Array(n.d).fill(0n),rank=action.offset;
    for(let i=0;i<action.children.length;i++){
      const child=action.children[i].node,suffix=chosen.suffix[i+1],weightsChild=new Map();
      for(const [k,v]of this.#histories.get(child.version).hist){let w=0n;for(const z of suffix.values())w+=z.count*(weights.get(key(join(join(prefix,v.p),z.p)))??0n);if(w>0n)weightsChild.set(k,w);}
      const picked=this.#weighted(child,weightsChild,ordinal);rank+=picked.rank*action.radices[i+1];prefix=join(prefix,picked.p);ordinal=picked.rest;
    }return {rank,p:prefix,rest:ordinal};
  }
  select(version,profile,ordinal){
    const n=this.#get(version),p=width(profile,n.d,"profile").map(nat),r=nat(ordinal),k=key(p),local=new Map();
    const h=this.#histogram(n,zeroWork(),local),v=h.hist.get(k);invariant(v&&r<v.count,"profile ordinal out of range");
    for(const [id,value]of local)this.#histories.set(id,value);
    const chosen=this.#weighted(n,new Map([[k,1n]]),r);invariant(chosen.rest===0n&&key(chosen.p)===k,"weighted selection invariant");
    return this.inspect(version,String(chosen.rank));
  }
  #context(n,raw,work=zeroWork()){return {predicate:predicate(raw,n.d),local:new Map(),factors:new Map(),selects:new Map(),ranks:new Map(),work};}
  #family(n,ctx){
    const k=n.version+":"+ctx.predicate.key;
    if(ctx.local.has(k))return ctx.local.get(k);
    if(this.#families.has(k)){ctx.work.predicate_reused++;return this.#families.get(k);}
    ctx.work.predicate_nodes++;let count;
    if(n.valid===0n||ctx.predicate.value.op==="false")count=0n;
    else if(ctx.predicate.value.op==="true")count=n.valid;
    else if(n.h===0)count=n.p!==null&&ctx.predicate.test(n.p)?1n:0n;
    else {count=0n;for(const a of n.actions){let product=1n;for(const c of a.children)product=countedProduct(product,this.#family(c.node,ctx),ctx.work);count=countedSum(count,product);}}
    invariant(count<=n.total,"qualified count exceeds catalogue");ctx.local.set(k,count);return count;
  }
  #factors(a,ctx){if(ctx.factors.has(a))return ctx.factors.get(a);const suffix=new Array(a.children.length+1).fill(1n);for(let i=a.children.length-1;i>=0;i--)suffix[i]=countedProduct(this.#family(a.children[i].node,ctx),suffix[i+1],ctx.work);ctx.factors.set(a,suffix);return suffix;}
  #selectFamily(n,ordinal,ctx){
    let memo=ctx.selects.get(n.version);if(memo?.has(ordinal))return memo.get(ordinal);if(!memo){memo=new Map();ctx.selects.set(n.version,memo);}const original=ordinal;
    ctx.work.rank_nodes++;const count=this.#family(n,ctx);invariant(ordinal>=0n&&ordinal<count,"qualified ordinal out of range");
    if(count===n.total){memo.set(original,ordinal);return ordinal;}if(n.h===0){memo.set(original,0n);return 0n;}
    for(const a of n.actions){const suffix=this.#factors(a,ctx);if(ordinal>=suffix[0]){ordinal-=suffix[0];continue;}
      let rank=a.offset;for(let i=0;i<a.children.length;i++){const childOrdinal=ordinal/suffix[i+1];ordinal%=suffix[i+1];rank+=this.#selectFamily(a.children[i].node,childOrdinal,ctx)*a.radices[i+1];}memo.set(original,rank);return rank;
    }throw new Error("qualified selection invariant");
  }
  #rankFamily(n,rank,ctx){
    let memo=ctx.ranks.get(n.version);if(memo?.has(rank))return memo.get(rank);if(!memo){memo=new Map();ctx.ranks.set(n.version,memo);}
    ctx.work.rank_nodes++;invariant(rank>=0n&&rank<n.total,"policy rank out of range");const count=this.#family(n,ctx);
    if(count===0n){memo.set(rank,null);return null;}if(count===n.total){memo.set(rank,rank);return rank;}if(n.h===0){memo.set(rank,0n);return 0n;}
    const step=this.#split(n,rank);let ordinal=0n;
    for(const a of n.actions){const suffix=this.#factors(a,ctx);if(a!==step.a){ordinal+=suffix[0];continue;}
      for(let i=0;i<step.children.length;i++){const child=step.children[i],r=this.#rankFamily(child.node,child.rank,ctx);if(r===null){memo.set(rank,null);return null;}ordinal+=r*suffix[i+1];}memo.set(rank,ordinal);return ordinal;
    }throw new Error("qualified rank invariant");
  }
  #publishFamily(ctx){for(const [k,v]of ctx.local)this.#families.set(k,v);}
  qualify(version,raw,bounds=false){
    invariant(typeof bounds==="boolean","bounds must be boolean");
    const n=this.#get(version),ctx=this.#context(n,raw),count=this.#family(n,ctx);
    const result={version,predicate:ctx.predicate.value,policies:String(n.total),count:String(count),work:ctx.work};
    if(bounds){result.first=count===0n?null:String(this.#selectFamily(n,0n,ctx));result.last=count===0n?null:String(this.#selectFamily(n,count-1n,ctx));}
    this.#publishFamily(ctx);return result;
  }
  selectQualified(version,raw,ordinal){
    const n=this.#get(version),r=nat(ordinal),ctx=this.#context(n,raw),count=this.#family(n,ctx),rank=this.#selectFamily(n,r,ctx);
    const result={...this.#policy(n,rank),qualified:true,ordinal:String(r),count:String(count),work:ctx.work};this.#publishFamily(ctx);return result;
  }
  rankQualified(version,raw,id){
    const n=this.#get(version),rank=nat(id);invariant(rank<n.total,"policy rank out of range");
    const ctx=this.#context(n,raw),count=this.#family(n,ctx),ordinal=this.#rankFamily(n,rank,ctx);
    const result={...this.#policy(n,rank),qualified:ordinal!==null,ordinal:ordinal===null?null:String(ordinal),count:String(count),work:ctx.work};this.#publishFamily(ctx);return result;
  }
  // Frontier pages reuse the existing universal-terminal family algebra.
  // A box is a vector of indices into sorted reachable terminal domains.
  // All mutable search state is local until the complete page succeeds.
  #frontierDomain(n,work){
    const seen=new Set(),domains=Array.from({length:n.d},()=>new Set());
    let cells=0,edges=0;const stack=[n];
    while(stack.length){
      const v=stack.pop();if(seen.has(v.version))continue;seen.add(v.version);
      if(v.valid===0n)continue;
      if(v.h===0){
        for(let i=0;i<n.d;i++){invariant(++cells<=LIMITS.products,"frontier domain budget exceeded");domains[i].add(v.p[i]);}
      }else for(const a of v.actions)for(const c of a.children){invariant(++edges<=LIMITS.edges,"frontier domain edge budget exceeded");stack.push(c.node);}
    }
    work.domain_nodes=seen.size;work.domain_cells=cells;work.domain_edges=edges;
    return domains.map(s=>[...s].sort((a,b)=>a<b?-1:a>b?1:0));
  }
  #frontierPage(n,base,domains,initial,limit,work){
    invariant(Number.isSafeInteger(limit)&&limit>0&&limit<=1000,"invalid frontier page size");
    let boxes=initial.map(b=>b.slice()),local=new Map(),queries=new Map(),points=[];
    const compare=(a,b)=>{work.box_comparisons++;invariant(work.box_comparisons<=LIMITS.comparisons,"frontier box comparison budget exceeded");return a.every((x,i)=>x<=b[i]);};
    const context=b=>{
      const k=b.join(",");
      if(queries.has(k))return queries.get(k);
      invariant(++work.threshold_queries<=100000,"frontier threshold query budget exceeded");
      invariant(work.threshold_queries*n.d<=LIMITS.products,"frontier threshold coordinate budget exceeded");
      const caps={op:"caps",values:b.map((x,i)=>String(domains[i][x]))};
      const raw=base.value.op==="true"?caps:{op:"and",args:[base.value,caps]};
      const ctx=this.#context(n,raw,work);ctx.local=local;
      const count=this.#family(n,ctx);
      invariant(local.size<=LIMITS.nodes&&work.predicate_nodes<=LIMITS.products&&work.count_products<=LIMITS.products,"frontier family work budget exceeded");
      const v={ctx,count};queries.set(k,v);return v;
    };
    const feasible=b=>context(b).count>0n;
    const insert=(next,b)=>{
      if(!feasible(b))return;
      if(next.some(c=>compare(b,c)))return;
      for(let i=next.length-1;i>=0;i--)if(compare(next[i],b))next.splice(i,1);
      invariant(next.length<LIMITS.nodes,"frontier box budget exceeded");next.push(b);
    };
    if(boxes.length&&!feasible(boxes[0])&&boxes.length===1)boxes=[];
    while(boxes.length&&points.length<limit){
      const p=boxes[0].slice();
      for(let i=0;i<n.d;i++){
        let lo=0,hi=p[i];
        while(lo<hi){const mid=Math.floor((lo+hi)/2);p[i]=mid;work.bisections++;if(feasible(p))hi=mid;else lo=mid+1;}
        p[i]=lo;
      }
      const {ctx,count}=context(p);invariant(count>0n,"frontier point not feasible");
      const first=this.#selectFamily(n,0n,ctx);
      const last=this.#selectFamily(n,count-1n,ctx);
      invariant(work.rank_nodes<=LIMITS.products,"frontier rank work budget exceeded");
      points.push({profile:p.map((x,i)=>String(domains[i][x])),count:String(count),first:String(first),last:String(last),predicate:ctx.predicate.value});
      // Subtract the upward orthant globally, not just from the chosen box.
      // Every remaining maximal box has at least one qualifying policy.
      const next=[];
      for(const b of boxes)for(let i=0;i<n.d;i++)if(p[i]>0){
        invariant(++work.box_splits<=LIMITS.products,"frontier box split budget exceeded");
        const c=b.slice();c[i]=Math.min(c[i],p[i]-1);insert(next,c);
      }
      boxes=next;
    }
    return {points,boxes,local};
  }
  #frontierResult(n,base,domains,boxes,limit,prior,work){
    work.threshold_queries=0;work.bisections=0;work.box_splits=0;work.box_comparisons=0;
    const result=this.#frontierPage(n,base,domains,boxes,limit,work);
    const count=prior+BigInt(result.points.length);
    let cursor=null;
    if(result.boxes.length){
      invariant(this.#frontiers.length<LIMITS.nodes,"frontier cursor budget exceeded");
      cursor=this.#frontiers.length;
      this.#frontiers.push({version:n.version,base,domains,boxes:result.boxes,prior:count});
    }
    // Frontier-specific threshold caches are request-local; do not fill the
    // persistent family archive with every coordinate bisection.
    return {version:n.version,points:result.points,complete:result.boxes.length===0,cursor,distinct_emitted:String(count),
      remaining_boxes:result.boxes.length,work};
  }
  frontier(version,raw,limit=100){
    const n=this.#get(version),base=predicate(raw,n.d),work=zeroWork(),domains=this.#frontierDomain(n,work);
    const boxes=n.valid===0n?[]:[domains.map(a=>a.length-1)];
    return this.#frontierResult(n,base,domains,boxes,limit,0n,work);
  }
  frontierNext(cursor,limit=100){
    const c=this.#frontiers[idx(cursor,this.#frontiers.length)],work=zeroWork();
    return this.#frontierResult(this.#get(c.version),c.base,c.domains,c.boxes,limit,c.prior,work);
  }
  optimal(version,weights,options={}){
    const n=this.#get(version),w=width(weights,n.d,"weights").map(nat);keys(options,[],["predicate","ordinal","preferred"]);
    const base=predicate(options.predicate,n.d),ordinal=nat(options.ordinal??0),preferred=options.preferred==null?null:nat(options.preferred);
    invariant(!(Object.hasOwn(options,"ordinal")&&preferred!==null),"ordinal and preferred are mutually exclusive");
    if(preferred!==null)invariant(preferred<n.total,"preferred policy rank out of range");
    const work=zeroWork(),scalarLocal=new Map(),objective=JSON.stringify([w.map(String),base.value]);
    const solve=node=>{
      const k=node.version+":"+objective;if(scalarLocal.has(k))return scalarLocal.get(k);
      if(this.#scalars.has(k)){work.scalar_reused++;return this.#scalars.get(k);}
      work.scalar_nodes++;let best=null;
      if(node.h===0){if(node.p!==null&&base.test(node.p))best=node.p.reduce((s,x,i)=>s+x*w[i],0n);}
      else for(const a of node.actions){let score=0n,ok=true;for(const c of a.children){const v=solve(c.node);if(v===null){ok=false;break;}if(v>score)score=v;}if(ok&&(best===null||score<best))best=score;}
      scalarLocal.set(k,best);return best;
    };
    const score=solve(n);if(score===null){for(const [k,v]of scalarLocal)this.#scalars.set(k,v);return null;}
    const threshold={op:"linear",weights:w.map(String),bound:String(score)};
    const family=base.value.op==="true"?threshold:{op:"and",args:[base.value,threshold]},ctx=this.#context(n,family,work),count=this.#family(n,ctx);
    let rank=this.#selectFamily(n,ordinal,ctx),chosenOrdinal=ordinal,honored=false;
    if(preferred!==null){const position=this.#rankFamily(n,preferred,ctx);if(position!==null){rank=preferred;chosenOrdinal=position;honored=true;}}
    const result={objective:"scalar",score:String(score),optimal_identities:String(count),ordinal:String(chosenOrdinal),
      first:String(this.#selectFamily(n,0n,ctx)),predicate:ctx.predicate.value,preferred_honored:honored,policy:this.#policy(n,rank),work};
    this.#publishFamily(ctx);for(const [k,v]of scalarLocal)this.#scalars.set(k,v);return result;
  }
  optimize(version,weights,kind="envelope",preferred=null){
    const n=this.#get(version),w=width(weights,n.d,"weights").map(nat);invariant(kind==="envelope"||kind==="scalar","unknown objective");
    if(kind==="scalar"){const best=this.optimal(version,w.map(String),{preferred});return best===null?null:{objective:kind,score:best.score,policy:this.inspect(version,best.policy.id)};}
    if(n.valid===0n)return null;this.summary(version);const h=this.#histories.get(version),dot=p=>p.reduce((s,x,i)=>s+x*w[i],0n);let best=null;
    for(const v of h.frontier){const score=dot(v.p);if(!best||score<best.score||(score===best.score&&v.first<best.rank))best={score,rank:v.first};}
    if(preferred!==null){const rank=nat(preferred),p=this.#profile(n,rank,new Map());if(p!==null&&h.frontier.some(v=>key(v.p)===key(p))&&dot(p)===best.score)best.rank=rank;}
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
