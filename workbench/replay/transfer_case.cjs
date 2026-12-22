// Fixed witnesses, not an optimization over coefficients. One table cell for each
// occurring pair of slopes; u and v run through the two conditional parity classes.
'use strict';
const fs=require('node:fs'),path=require('node:path');
function table(t, extra) {
  const m=2**t,h=m/2;
  const left=Array(m).fill(0),right=Array(m).fill(0);
  for(let i=0;i<m;i++)for(let j=0;j<m;j++){
    left[(i*i+(extra?6:0)*j*j)%m]++;
    right[((extra?1:3)*i*i+(extra?24:0)*j*j)%m]++;
  }
  let cells=[],hits=0;
  for(let A=0;A<m;A++)if(left[A])for(let B=0;B<m;B++)if(right[B]){
    let wins=0;
    for(let u=B%2;u<m;u+=2)for(let v=A%2;v<m;v+=2){
      if(((u*v ^ (A*u+B*v-A*B))&h)===0)wins++;
    }
    // Each u,v has two preimages in each noise variable.
    const size=left[A]*right[B], count=wins*4*size;
    cells.push([A,B,size,count]);hits+=count;
  }
  return {t,model:extra?'two':'one',cells,hits,total:m**6};
}
const tables=[table(6,false),table(7,false),table(7,true)];
fs.writeFileSync(path.join(process.argv[2],'witness.json'),JSON.stringify(tables)+'\n',{flag:'wx'});
