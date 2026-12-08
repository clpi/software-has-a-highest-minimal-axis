'use strict';
const {Atlas}=require('./symbolic_policy.cjs');
const readline=require('node:readline');
const {once}=require('node:events');
const atlas=new Atlas();
const rl=readline.createInterface({input:process.stdin,crlfDelay:Infinity});

// JSON.parse supplies grammar/escape correctness; this pass preserves duplicate-key refusal.
function strictParse(line){
  if(Buffer.byteLength(line,'utf8')>16*1024*1024)throw new Error('request byte budget exceeded');
  const parsed=JSON.parse(line);let at=0;
  const space=()=>{while(/[ \r\n\t]/.test(line[at]??'!'))at++;};
  const string=()=>{const start=at++;while(at<line.length){const c=line[at++];if(c==='\\')at++;else if(c==='"')return JSON.parse(line.slice(start,at));}throw new Error('invalid string');};
  function value(depth){
    if(depth>128)throw new Error('JSON nesting budget exceeded');space();
    if(line[at]==='"'){string();return;}
    if(line[at]==='{'){
      at++;space();const seen=new Set();if(line[at]==='}'){at++;return;}
      for(;;){space();const name=string();if(seen.has(name))throw new Error('duplicate JSON key');seen.add(name);space();at++;value(depth+1);space();if(line[at++]==='}')return;}
    }
    if(line[at]==='['){at++;space();if(line[at]===']'){at++;return;}for(;;){value(depth+1);space();if(line[at++]===']')return;}}
    const start=at;while(at<line.length&&!/[\s,}\]]/.test(line[at]))at++;
    const token=line.slice(start,at);
    if(!['true','false','null'].includes(token)&&
      (!/^(0|[1-9][0-9]*)$/.test(token)||!Number.isSafeInteger(Number(token))))
      throw new Error('JSON numbers must be canonical safe naturals; use decimal strings for larger values');
  }
  value(0);space();if(at!==line.length)throw new Error('trailing JSON content');return parsed;
}
function fields(q,required,optional=[]){
  if(!q||typeof q!=='object'||Array.isArray(q)||!required.every(k=>Object.hasOwn(q,k))||
    !Object.keys(q).every(k=>required.includes(k)||optional.includes(k)))throw new Error('unexpected or missing request fields');
}
function dispatch(q){
  fields(q,['op'],['model','state','horizon','projection','version','id','profile','ordinal','weights','kind','preferred','predicate','bounds','limit','cursor']);
  switch(q.op){
    case 'prepare':fields(q,['op','model','state','horizon']);return atlas.prepare(q.model,q.state,q.horizon);
    case 'compile':fields(q,['op','model','state','horizon']);return atlas.compile(q.model,q.state,q.horizon);
    case 'compile_dag':fields(q,['op','projection']);return atlas.compileDAG(q.projection);
    case 'structure':fields(q,['op','version']);return atlas.structure(q.version);
    case 'summary':fields(q,['op','version']);return atlas.summary(q.version);
    case 'follow':fields(q,['op','version','id']);return atlas.follow(q.version,q.id);
    case 'inspect':fields(q,['op','version','id']);return atlas.inspect(q.version,q.id);
    case 'select':fields(q,['op','version','profile','ordinal']);return atlas.select(q.version,q.profile,q.ordinal);
    case 'optimize':fields(q,['op','version','weights'],['kind','preferred']);return atlas.optimize(q.version,q.weights,q.kind,q.preferred);
    case 'qualify':fields(q,['op','version'],['predicate','bounds']);return atlas.qualify(q.version,q.predicate,q.bounds);
    case 'select_qualified':fields(q,['op','version','ordinal'],['predicate']);return atlas.selectQualified(q.version,q.predicate,q.ordinal);
    case 'rank_qualified':fields(q,['op','version','id'],['predicate']);return atlas.rankQualified(q.version,q.predicate,q.id);
    case 'frontier':fields(q,['op','version'],['predicate','limit']);return atlas.frontier(q.version,q.predicate,q.limit);
    case 'frontier_next':fields(q,['op','cursor'],['limit']);return atlas.frontierNext(q.cursor,q.limit);
    case 'optimal':{
      fields(q,['op','version','weights'],['predicate','ordinal','preferred']);const options={};
      for(const k of ['predicate','ordinal','preferred'])if(Object.hasOwn(q,k))options[k]=q[k];
      return atlas.optimal(q.version,q.weights,options);
    }
    default:throw new Error('unknown operation');
  }
}
async function main(){
  for await(const line of rl){
    let result;try{result={ok:true,result:dispatch(strictParse(line))};}catch(e){result={ok:false,error:String(e.message)};}
    if(!process.stdout.write(JSON.stringify(result)+'\n'))await once(process.stdout,'drain');
  }
}
main().catch(error=>{process.stderr.write(String(error.message)+'\n');process.exitCode=1;});
