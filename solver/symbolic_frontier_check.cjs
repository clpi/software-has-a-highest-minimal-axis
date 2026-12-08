"use strict";
const {Atlas}=require("./symbolic_policy.cjs");
function test(){
 const assert=(b,msg)=>{if(!b)throw Error(msg)};
 const a=new Atlas();
 let seed=0x1302ca,random=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const oracle=(m,s,h)=>{
   if(h===0)return [[m.states[s].terminal]];
   const out=[];
   for(const action of m.states[s].actions){
     let rows=[[]];
     for(const o of action.outcomes){
       const next=[];for(const x of rows)for(const y of oracle(m,o.next,h-1))next.push(x.concat(y));
       rows=next;
     }out.push(...rows);
   }return out;
 };
 let cases=0,identities=0,points=0,queries=0,pages=0;
 for(let t=0;t<160;t++){
   const d=1+random(4),n=2+random(4),m={dimensions:d,states:Array.from({length:n},()=>({terminal:random(7)===0?null:Array.from({length:d},()=>random(15)),actions:Array.from({length:1+random(2)},(_,id)=>({id,outcomes:Array.from({length:1+random(2)},(_,id)=>({id,next:random(n)}))}))}))};
   const s=random(n),h=random(4),c=a.compile(m,s,h),rows=oracle(m,s,h);
   const cap=Array.from({length:d},()=>random(2)?null:random(15));
   const p={op:"caps",values:cap};
   const valid=rows.map((leaves,id)=>({id,profile:leaves.some(l=>l===null||l.some((v,i)=>cap[i]!==null&&v>cap[i]))?null:Array.from({length:d},(_,i)=>Math.max(...leaves.map(l=>l[i])))})).filter(r=>r.profile!==null);
   const frontier=valid.filter(r=>!valid.some(u=>u.profile.every((x,i)=>x<=r.profile[i])&&u.profile.some((x,i)=>x<r.profile[i])));
   const expected=new Map();for(const r of frontier){const k=r.profile.join(",");if(!expected.has(k))expected.set(k,[]);expected.get(k).push(r.id);}
   let q=a.frontier(c.version,p,1),got=new Map(),prior=0;
   for(;;){
     pages++;queries+=q.work.threshold_queries;
     assert(q.work.histograms===0&&q.work.products===0&&q.work.comparisons===0,"unexpected histogram");
     for(const point of q.points){const k=point.profile.join(","),ids=expected.get(k);
       assert(ids&&!got.has(k)&&point.count===String(ids.length)&&point.first===String(ids[0])&&point.last===String(ids.at(-1)),"incorrect point/count/rank");
       for(let i=0;i<ids.length;i++)assert(a.selectQualified(c.version,point.predicate,i).id===String(ids[i]),"rank identity");
       got.set(k,point);points++;
     }
     prior+=q.points.length;assert(q.distinct_emitted===String(prior),"page count");
     if(q.complete){assert(q.cursor===null&&q.remaining_boxes===0,"completion");break;}
     assert(q.cursor!==null,"cursor");const replay=a.frontierNext(q.cursor,1);q=a.frontierNext(q.cursor,1);
     assert(JSON.stringify(replay.points)===JSON.stringify(q.points)&&replay.complete===q.complete,"cursor replay");
   }
   assert(got.size===expected.size,"missing frontier");assert(!a.structure(c.version).profile_materialized,"histogram materialized");
   cases++;identities+=rows.length;
 }
 const d=32,z=Array(d).fill(0),m={dimensions:d,states:[{terminal:z,actions:[{id:0,outcomes:Array.from({length:d},(_,i)=>({id:i,next:i+1}))}]},...Array.from({length:d},(_,i)=>({terminal:z,actions:[{id:0,outcomes:[{id:0,next:d+1}]},{id:1,outcomes:[{id:0,next:d+2+i}]}]})),{terminal:z,actions:[{id:0,outcomes:[{id:0,next:0}]}]},...Array.from({length:d},(_,i)=>({terminal:z.map((_,j)=>i===j?1:0),actions:[{id:0,outcomes:[{id:0,next:0}]}]}))]};
 const c=a.compile(m,0,2),q=a.frontier(c.version);
 assert(c.policies==="4294967296"&&q.complete&&q.points.length===1&&q.points[0].profile.every(x=>x==="0")&&q.points[0].count==="1","wide adversary");
 // Every independent choice trades off disjoint axes; all 32 profiles are
 // incomparable. This adversary exercises overlapping residual boxes,
 // pagination, old-cursor replay after a source revision, and all ties.
 const k=5,dd=2*k,z2=Array(dd).fill(0);
 const many={dimensions:dd,states:[{terminal:z2,actions:[{id:0,outcomes:Array.from({length:k},(_,i)=>({id:i,next:i+1}))}]},
 ...Array.from({length:k},(_,i)=>({terminal:z2,actions:[0,1].map(id=>({id,outcomes:[{id:0,next:k+1+2*i+id}]}))})),
 ...Array.from({length:dd},(_,i)=>({terminal:z2.map((_,j)=>i===j?1:0),actions:[{id:0,outcomes:[{id:0,next:0}]}]}))]};
 const manyRoot=a.compile(many,0,2);
 let page=a.frontier(manyRoot.version,undefined,7),got=new Set(),manyPages=0,oldCursor=page.cursor;
 for(;;){
   manyPages++;
   for(const pt of page.points){
     assert(!got.has(pt.first)&&pt.count==="1"&&pt.first===pt.last,"incomparable identity");
     assert(pt.profile.filter(x=>x==="1").length===k,"incomparable profile");
     got.add(pt.first);
   }
   if(page.complete)break;
   page=a.frontierNext(page.cursor,7);
 }
 assert(got.size===2**k&&manyPages===5,"complete incomparable pagination");
 const changed=JSON.parse(JSON.stringify(many));changed.states[k+1].terminal=z2;
 const revised=a.compile(changed,0,2);
 assert(revised.version!==manyRoot.version,"revision must change frontier source");
 const replay=a.frontierNext(oldCursor,7);assert(replay.version===manyRoot.version&&replay.distinct_emitted==="14","retained cursor after revision");
 const disjunction={op:"or",args:[{op:"caps",values:[0,null]},{op:"caps",values:[null,0]}]};
 const correlated={dimensions:2,states:[{terminal:[0,0],actions:[{id:"cross",outcomes:[{id:0,next:1},{id:1,next:2}]},{id:"flat",outcomes:[{id:0,next:3}]}]},
 ...[[0,10],[10,0],[6,6]].map(p=>({terminal:p,actions:[{id:0,outcomes:[{id:0,next:0}]}]}))]};
 const cr=a.compile(correlated,0,1),cf=a.frontier(cr.version,disjunction);
 assert(cf.complete&&cf.points.length===1&&cf.points[0].first==="0"&&cf.points[0].profile.join(",")==="10,10","predicate on leaves not envelope");
 return {cases,identities,points,queries,pages,incomparable:{points:got.size,pages:manyPages},wide:{policies:c.policies,nodes:c.work.built,frontier:q.points.length,work:q.work}};
}
console.log(JSON.stringify(test()));
