// A uniform lottery over rows of probes. This file does NOT optimize in floating point.
'use strict';
const fs=require('node:fs'),path=require('node:path');
const G=require('./orbit_grid.js'),sites=G.grid(10);
const by=new Map(sites.map(p=>[p.key,p]));
const lotteries=require('./orbit_lottery.js');
const table=sites.map(p=>[p.t,p.x,p.y,p.signature.toString(16).padStart(256,'0')]);
const hits=lotteries.map(test=>{
  const masks=test.map(row=>row.reduce((s,v)=>s|by.get(v.join(',')).hit,0n));
  return Array.from({length:1024},(_,r)=>masks.filter(x=>(x>>BigInt(r))&1n).length);
});
fs.writeFileSync(path.join(process.argv[2],'probes.json'),JSON.stringify({table,lotteries,hits})+'\n',{flag:'wx'});
