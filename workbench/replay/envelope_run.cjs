// Research fixture. Keep the browser solver single-sourced.
'use strict';
const {solve}=require('./envelope.js');
const {writeFileSync}=require('node:fs');
const path=require('node:path');
const output=process.argv[2];
const cuts=[];
for(const r of [9,11]) for(let a=1;a<r;a+=2){
  cuts.push(solve({mode:'split',odd:a,even:r-a}));
}
// Normalize a line in F_2^3; there are just three types on the other coset.
const line=[];
for(let c=-4;c<=4;c+=2) {
  const p=Math.abs(c+3), q=Math.abs(c-1);
  line.push({c,scaled:[4*(Math.max(p,2)+3*Math.max(q,2)),4*(Math.max(p,4)+3*q),
    4*(p+Math.max(q,4)+2*q)],cap:36+3*c*c-2*c});
}
writeFileSync(path.join(output,'cuts.json'),JSON.stringify({cuts,line},null,2)+'\n',{flag:'wx'});
