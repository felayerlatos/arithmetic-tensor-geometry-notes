'use strict';
(()=>{
  deskLang.start();
  const G=OrbitGrid,$=id=>document.getElementById(id), el=name=>document.createElement(name);
  const msg=(id,zh,en)=>deskLang.set($(id),zh,en);
  const xy=(p,any)=>any?'('+p.key+')':'('+p.t+','+p.x+')';
  let isAny=false,view=5,choice=G.choices[0],selected=new Set(),suggested=[];
  const attr=(n,on)=>n.setAttribute('aria-pressed',String(on));
  const num=(s,negative)=>negative?/^-?[0-9]{1,512}$/.test(s):/^[0-9]{1,512}$/.test(s);
  function read(){
    const t=$('gen').value.trim(),x=$('axis').value.trim(),y=isAny?$('other').value.trim():x;
    $('readings').replaceChildren();
    if(!num(t,false)||!num(x,isAny)||!num(y,isAny)){
      $('farNote').className='fail';
      msg('farNote',isAny?'请输入整数坐标，代数不能为负。':'代数和对角坐标都要填非负整数。',
        isAny?'Enter integer coordinates and a nonnegative time.':'Enter nonnegative integer values for time and position.');
      return;
    }
    const target=G.read(orbitMachines[673],t,x,y);
    let score=0;
    for(const [j,r] of [673,...choice.rivals].entries()){
      const v=G.read(orbitMachines[r],t,x,y),n=el('span');
      if(v!==target){n.className='miss';score+=choice.weights[j-1]}
      n.textContent=r+' : '+v+(v!==target?' ≠':'');
      $('readings').append(n);
    }
    $('farNote').className='';
    const beyond=!isAny&&BigInt(x)>BigInt(t);
    msg('farNote',(beyond?'这格在当代显示窗口外，下界仍成立。':'')+
      (isAny?'排除权重 '+score+' / 10。任何单格的上限是 3。':'五个对手中，这一格排除 '+score+' 个。任何单格的上限是 1。'),
      (beyond?'Outside the display window. The lower bound still applies. ':'')+
      (isAny?'Weight ruled out: '+score+' of 10. No cell can exceed 3.':'Rivals ruled out: '+score+' of 5. No cell can exceed 1.'));
  }
  function step(t,x,y){
    $('gen').value=String(t);$('axis').value=String(x);$('other').value=String(y);read();
  }
  function tally(){
    const mask=G.remain(selected),ids=G.list(mask),ok=mask===G.family;
    suggested=G.finish(choice,mask);
    $('count').textContent=String(ids.length);$('used').textContent=String(selected.size);
    $('pool').replaceChildren();
    if(ids.length<=16)$('pool').textContent=ids.join(' · ');
    else $('pool').append(deskLang.set(el('em'),'目标：673、681、689、697','Target: 673, 681, 689, 697'));
    $('rivals').replaceChildren();
    for(const [j,r] of choice.rivals.entries()){
      const gone=!ids.includes(r),n=el('span');
      n.className=gone?'gone':'';
      n.textContent=(gone?'× ':'○ ')+r;
      if(isAny){const b=el('b');b.textContent=' · '+choice.weights[j];n.append(b)}
      const s=[...selected].filter(p=>G.hit(p,r)).map(p=>xy(p,isAny)).join(' ');
      const zh=gone?'已排除：'+s:'未排除',en=gone?'Ruled out at '+s:'Still possible';
      deskLang.attr(n,'title',zh,en);deskLang.attr(n,'aria-label',r+' '+zh,r+' '+en);
      $('rivals').append(n);
    }
    $('log').replaceChildren();
    for(const p of selected){
      const b=el('button'),text=xy(p,isAny)+' → '+p.v;
      b.textContent=text+' ×';b.onclick=()=>toggle(p);
      deskLang.attr(b,'aria-label','移除 '+text,'Remove '+text);
      $('log').append(b);
    }
    $('info').className=ok?'done':'';
    const best=choice.test.length;
    if(ok&&selected.size===best)msg('info','已认出，正好达到全时间下界。','Identified. You attained the all-time minimum.');
    else if(ok)msg('info','只剩目标规则。可以试着删掉一些格子。','Only the target class remains. Try removing some probes.');
    else if(selected.size===0)msg('info','点选左侧数字，或先看一组最少格。','Select a cell or start with an optimal set.');
    else msg('info','保留已选，前五代内还需至少 '+suggested.length+' 格。','Keeping these, you need '+suggested.length+' more within the first five steps.');
    $('assist').hidden=ok;
    msg('hint',selected.size?'补一格最优选择 →':'提示第一格 →', selected.size?'Add one optimal next cell →':'Suggest the first cell →');
    for(const b of $('board').querySelectorAll('button'))attr(b,[...selected].some(p=>p.key===b.dataset.cell));
  }
  function toggle(p){
    if(selected.has(p))selected.delete(p);else selected.add(p);
    tally();step(p.t,p.x,p.y);
  }
  function showBoard(){
    const g=$('board');g.replaceChildren();$('time').hidden=!isAny;
    for(const b of $('time').children)attr(b,Number(b.dataset.t)===view);
    const addRow=(label,row,offset=0)=>{
      const box=el('div');box.className='gridrow';
      const s=el('span');s.textContent=label;box.append(s);
      for(const [i,p] of row.entries()){
        if(typeof p==='string'){
          const n=el('span');n.textContent=p;box.append(n);continue;
        }
        const b=el('button');b.textContent=p.v;b.className=p.v?'cell':'cell off';
        if(i===0)b.style.gridColumn=String(2+offset);
        b.dataset.cell=p.key;attr(b,selected.has(p));
        const site=xy(p,isAny),names=choice.rivals.filter(r=>G.hit(p,r)).join(', ');
        const zh=site+' 读到 '+p.v+' · '+(names?'排除 '+names:'不排除指定对手');
        const en=site+' reads '+p.v+' · '+(names?'rules out '+names:'no named rival ruled out');
        deskLang.attr(b,'aria-label',zh,en);deskLang.attr(b,'title',zh,en);
        b.onclick=()=>toggle(p);box.append(b);
      }
      g.append(box);
    };
    if(isAny){
      addRow('y＼x',Array.from({length:view+1},(_,i)=>String(i)));
      for(let y=0;y<=view;y++)addRow(String(y),choice.sites.filter(p=>p.t===view&&p.y===y));
    }else{
      addRow('t＼i',['5','4','3','2','1','0']);
      for(let t=1;t<=5;t++)addRow(String(t),choice.sites.filter(p=>p.t===t),5-t);
    }
  }
  function loadSet(items){
    selected=new Set(items);
    const p=items.at(-1);
    if(p&&isAny)view=p.t;
    showBoard();tally();
    if(p)step(p.t,p.x,p.y);
  }
  // This panel is independent of the manual elimination game. Its larger
  // (ten-step) board is evaluated only when a visitor opens it.
  let joint=false,size=3,wide=null,plans=[],worst=0;
  function inspectTicket(){
    const field=$('challenger'),r=field.valueAsNumber;
    $('tickets').replaceChildren();
    if(!Number.isInteger(r)||r<0||r>1023){
      msg('checked','规则编号要填 0 到 1023 的整数。','Enter an integer rule from 0 to 1023.');return;
    }
    let caught=0;
    for(const [j,plan] of plans.entries()){
      const row=el('div'),ok=plan.some(p=>G.hit(p,r));
      if(ok){caught++;row.className='hit'}
      const index=el('b');index.textContent=(j+1)+(ok?' ✓':' –');row.append(index);
      for(const p of plan){
        const pill=el('span'),diff=G.hit(p,r);
        if(diff)pill.className='diff';
        pill.textContent=xy(p,isAny)+' → '+(diff?1-p.v:p.v)+(diff?' ≠ '+p.v:'');
        row.append(pill);
      }
      $('tickets').append(row);
    }
    msg('checked',!G.list(G.family).includes(r)?'规则 '+r+'：'+plans.length+' 张票中，'+caught+' 张能识破。黄色标出与 673 不同的格。':'规则 '+r+' 属于目标类，每张票都会放行。',
      !G.list(G.family).includes(r)?'Rule '+r+': '+caught+' of '+plans.length+' tickets detect it. Amber cells differ from 673.':'Rule '+r+' belongs to the target class. All tickets accept.');
  }
  function price(){
    if(!$('chance').open)return;
    size=Math.min(size,choice.test.length);
    $('budgets').replaceChildren();
    for(let k=0;k<=choice.test.length;k++){
      const b=el('button');b.textContent=k;attr(b,!joint&&k===size);
      deskLang.attr(b,'aria-label','最多 '+k+' 格','At most '+k+' probes');
      b.onclick=()=>{joint=false;size=k;price()};$('budgets').append(b);
    }
    msg('regime',(isAny?'任意格':'对角线')+' · 最多 '+size+' 格',(isAny?'Any site':'Diagonal')+' · budget '+size);
    if(joint)msg('regime','任意格 · 联合设计 · 六张票','Any site · joint design · six tickets');
    if(isAny&&!wide)wide=new Map(G.grid(10).map(p=>[p.key,p]));
    plans=joint?OrbitBudget.joint.map(row=>row.map(q=>wide.get(q.join(',')))):!size?[[]]:isAny?lotteries[size-1].map(row=>row.map(q=>wide.get(q.join(',')))):
      choice.test.map((_,j)=>Array.from({length:size},(_,i)=>choice.test[(i+j)%5]));
    const n=plans.length;let a=n+1;
    for(const r of G.list(G.all&~G.family)){
      const covered=plans.filter(plan=>plan.some(p=>G.hit(p,r))).length;
      if(covered<a){a=covered;worst=r}
    }
    const ratio=(x,y)=>{
      let a=x,b=y;while(b)[a,b]=[b,a%b];
      return y===a?String(x/a):x/a+' / '+y/a;
    };
    $('detect').textContent=ratio(a,n);
    $('accurate').textContent=ratio(n,2*n-a);
    msg('odds','从下列 '+n+' 张票随机抽一张。对任何错误规则，至少 '+a+' 张能检出，四条正确规则都不会被误判。若允许误收和误拒，加入 '+(n-a)+' 张直接拒绝票，可达到第二种保证。',
      'Draw one of '+n+' tickets uniformly. At least '+a+' detect any given outsider, and all four positives pass. If both errors are allowed, add '+(n-a)+' automatic rejections for the second guarantee.');
    if(joint)msg('odds','从六张票等概率抽一张。每条错误规则至少被四张识破，平均最多查 7/3 格；再加两张不查直接拒绝的票，双侧保证为 3/4，平均最多查 7/4 格。点上面的数字返回固定上限。','Draw one of six tickets uniformly. At least four catch any outsider at mean cost at most 7/3. Add two instant rejections to reach 3/4 two-sided accuracy at cost 7/4. Choose a number above to return to a hard cap.');
    inspectTicket();
  }
  $('chance').ontoggle=price;$('challenger').oninput=inspectTicket;
  $('hard').onclick=()=>{$('challenger').value=worst;inspectTicket()};
  // The graph shows the *difference*, not a truncated accuracy axis.
  // The height of each triangle is the corresponding proved maximum.
  let strict=true;
  function expected(){
    if(!$('expected').open)return;
    const j=Number($('limit').value),q=OrbitBudget.at(j,isAny,strict);
    $('meanCost').textContent=q.cost;
    $('limit').setAttribute('aria-valuetext',q.cost);
    $('jointScore').textContent=q.best;$('menuScore').textContent=q.menu;
    $('advantage').textContent=q.gap;
    $('cursor').style.left=(j/3)+'%';
    $('area').setAttribute('d',!isAny?'M0 100 H300':strict?'M120 100 L140 5 L180 100':'M84 100 L105 5 L150 100');
    attr($('strict'),strict);attr($('both'),!strict);
    msg('meanModel',(isAny?'任意格':'对角线')+' · '+(strict?'最坏检出率':'最坏正确率'),
      (isAny?'Any site':'Diagonal')+' · '+(strict?'Worst detection':'Worst accuracy'));
    const knot=strict?'7/3':'7/4';
    msg('peak',isAny?'最大差值 · '+knot:'换任意格看差距',isAny?'Peak gap · '+knot:'See the gap off the diagonal');
    $('jointHelp').hidden=!isAny;$('checkHull').hidden=!strict;
    if(!isAny){
      msg('meanText','没有差距。只看对角线时，按比例在零成本与查完五格之间抽签，就能达到最优。','No gap. On the diagonal, a mix of the free test and the exact five-cell test is already optimal.');
      return;
    }
    msg('meanText',strict?'只有平均上限严格介于 2 和 3 格之间时，联合设计才胜出。在 7/3 格处相差最多：2/105。':'允许两边都错后，差距出现在 7/5 到 5/2 格之间。在 7/4 格处相差最多：1/132。',
      strict?'Joint design wins exactly between 2 and 3 probes. The largest gain is 2/105 at 7/3.':'With errors on both sides the gap occurs between 7/5 and 5/2. Its maximum is 1/132 at 7/4.');
    msg('mixture',strict?'在峰值 7/3 格：四张短票各查两格，两张长票各查三格。任何错误规则都至少被四张识破。最难的对手是同一条规则 1，所以单独最优再混合也只能到 68/105。':'在峰值 7/4 格：给六张票加两张直接判为错误规则的票。八张票合计最多查十四格，任何输入都至少答对六次。单独最优再混合至多 49/66。',
      strict?'At 7/3: four two-probe tickets and two three-probe tickets. Every outsider fails at least four. Rule 1 is worst for every individually optimal test, so mixing those tests reaches only 68/105.':'At 7/4: add two immediate rejections to the six tickets. Over all eight tickets this costs at most fourteen probes, with at least six correct decisions on every input. Mixing separate optima reaches only 49/66.');
  }
  $('expected').ontoggle=expected;$('limit').oninput=expected;
  function peak(){
    if(!isAny)mode(true);
    $('limit').value=strict?140:105;
    expected();
  }
  $('peak').onclick=peak;
  $('strict').onclick=()=>{strict=true;expected()};
  $('both').onclick=()=>{strict=false;expected()};
  $('special').onclick=()=>{
    peak();joint=true;$('chance').open=true;$('challenger').value=1;price();
    $('chance').scrollIntoView({block:'start'});
  };
  function mode(any){
    joint=false;isAny=any;choice=G.choices[+any];view=5;
    attr($('diagonal'),!any);attr($('any'),any);
    $('yField').hidden=!any;
    if(any){
      msg('gridTitle','任选一格','Choose a site');
      msg('legend','代数 t · 可跨代','Generation t · mix times');
      msg('position','选上方代数，再选 (x,y)。旋转和镜像给出相同读数，只显示 0 ≤ x ≤ y ≤ t。记录格式是 (t,x,y)。','Choose a time and a cell (x,y). Symmetry reduces the display to 0 ≤ x ≤ y ≤ t. Probes are (t,x,y).');
      msg('demo','最少四格','Optimal four');msg('early','只看前三代','First 3 steps');
      msg('witness','六个对手 · 编号和权重','SIX RIVALS · RULE AND WEIGHT');
      msg('why','× 表示已排除。六个对手总重 10。每格最多排除权重 3，三格加起来最多 9，所以至少要四格。','× marks a ruled-out rival. The six weights sum to 10. Each probe removes at most 3, so three probes cannot remove all 10.');
      msg('farIntro','输入任意代数与坐标，只对照 673 和六个带权对手。黄色表示该格与 673 不同。','Compare 673 with six weighted rivals, anywhere and at any time. Amber indicates a disagreement.');
      msg('xlabel','坐标 x','Coordinate x');
    }else{
      msg('gridTitle','从角读到原点','Corner to origin');msg('legend','每行一代','One row per step');
      msg('position','每行从 (t,t) 读到 (0,0)。点数字选中，再点一次移除。记录里的 (t,i) 表示第 t 代的 (i,i) 格。','Each row runs from (t,t) to (0,0). Click again to remove. In the log, (t,i) means the cell (i,i) at time t.');
      msg('demo','最少五格','Optimal five');msg('early','前四代全看','First 4 steps');
      msg('witness','五个对手 · × 表示已排除','FIVE RIVALS · × RULED OUT');
      msg('why','每个对手都要排除。无论等到哪一代，一格最多排除其中一个，所以至少要五格。','Each rival must be ruled out. At any time, one diagonal cell can remove at most one of these five.');
      msg('farIntro','输入大整数，只对照 673 和证明用的五个对手。黄色表示该格与 673 不同。按二进制逐位读取，不逐代模拟。','Compare 673 with five selected rivals. Amber indicates a disagreement. Read the binary digits of the inputs instead of simulating each step.');
      msg('xlabel','对角坐标 i','Position i');
    }
    expected();price();loadSet([]);step('1'+'0'.repeat(20),1,1);
  }
  for(let t=1;t<=5;t++){
    const b=el('button');b.dataset.t=t;b.textContent='t='+t;
    b.onclick=()=>{view=t;showBoard()};$('time').append(b);
  }
  $('demo').onclick=()=>loadSet(choice.test);
  $('early').onclick=()=>loadSet(choice.sites.filter(p=>p.t<=(isAny?3:4)));
  $('hint').onclick=()=>loadSet([...selected,suggested[0]]);
  $('reset').onclick=()=>loadSet([]);
  $('diagonal').onclick=()=>{if(isAny)mode(false)};
  $('any').onclick=()=>{if(!isAny)mode(true)};
  $('farForm').onsubmit=e=>{e.preventDefault();read()};
  $('example').onclick=()=>isAny?step(2,0,1):step(5,1,1);
  $('big').onclick=()=>step('1'+'0'.repeat(100),0,0);
  const fromMean=location.hash==='#expected';
  mode(fromMean);
  if(fromMean){$('expected').open=true;expected()}
})();
