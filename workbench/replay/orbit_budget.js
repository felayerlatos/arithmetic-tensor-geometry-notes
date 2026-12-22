'use strict';
// Numbers are in sixtieths of a probe. 60 includes all knots in the tables.
// Source: Expected.frontier, Menu.hull, Menu.sharp. No floating-point fitting.
const OrbitBudget=(()=>{
  const joint=[[[8,0,5],[4,0,1]],[[10,3,4],[5,0,0]],[[8,1,1],[7,0,1]],[[4,1,1],[10,0,1],[7,0,0]],[[5,1,1],[1,0,0]],[[3,1,1],[10,0,1],[1,0,0]]];
  function rat(a,b){
    let x=a,y=b;
    while(y)[x,y]=[y,x%y];
    return [a/x,b/x];
  }
  const min=(...ps)=>rat(...ps.reduce(([x,y],[u,v])=>x*v<=y*u?[x,y]:[u,v]));
  const format=([x,y])=>y===1?String(x):x+'/'+y;
  function at(j,plane,strict){
    if(!Number.isInteger(j)||j<0||j>300)throw RangeError('expected 0..300 ticks');
    const best=!plane?(strict?rat(j,300):rat(j+300,600)):
      strict?min([1,1],[j,210],[j+60,300]):min([1,1],[j+210,420],[j+300,540]);
    const menu=plane?min(best,strict?[2*j+60,525]:[2*j+525,990]):best;
    const [a,b]=best,[c,d]=menu;
    return {cost:format(rat(j,60)),best:format(best),menu:format(menu),gap:format(rat(a*d-b*c,b*d))};
  }
  return {at,joint};
})();
if(typeof module!=='undefined')module.exports=OrbitBudget;
