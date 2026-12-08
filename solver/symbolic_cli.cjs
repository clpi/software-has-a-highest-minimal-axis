'use strict';
const {Atlas} = require('./symbolic_policy.cjs');
const readline = require('node:readline');
const atlas = new Atlas();
const rl = readline.createInterface({input:process.stdin,crlfDelay:Infinity});
rl.on('line',line=>{
  try {
    const q=JSON.parse(line);
    let result;
    switch(q.op){
      case 'prepare': result=atlas.prepare(q.model,q.state,q.horizon);break;
      case 'summary': result=atlas.summary(q.version);break;
      case 'inspect': result=atlas.inspect(q.version,q.id);break;
      case 'select': result=atlas.select(q.version,q.profile,q.ordinal);break;
      case 'optimize': result=atlas.optimize(q.version,q.weights,q.kind,q.preferred);break;
      default: throw new Error('unknown operation');
    }
    process.stdout.write(JSON.stringify({ok:true,result})+'\n');
  } catch(e) {
    process.stdout.write(JSON.stringify({ok:false,error:String(e.message)})+'\n');
  }
});
