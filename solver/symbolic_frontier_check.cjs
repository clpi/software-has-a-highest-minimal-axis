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
 return {cases,identities,points,queries,pages,wide:{policies:c.policies,nodes:c.work.built,frontier:q.points.length,work:q.work}};
}
console.log(JSON.stringify(test()));
