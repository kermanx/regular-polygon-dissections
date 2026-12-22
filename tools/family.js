// Functions here are only for rendering. The theorems quantify over real parameters.
const variableCase = cases[12];
const unitLength = (2-Math.sqrt(3))/Math.sqrt(6);
const familyData = variableCase.family;
const inPlane = ([a,b,c,d])=>[(a+b*Math.sqrt(3))/24,(c+d*Math.sqrt(3))/24];
const toMap = m=>[...m.matrix.map(([a,b])=>(a+b*Math.sqrt(3))/2),...inPlane(m.offset).map(x=>x/2)];
const familyMaps = variableCase.cert.moves.map(toMap);
const applyMap = ([a,b,c,d,u,v],[x,y])=>[a*x+b*y+u,c*x+d*y+v];
const reflect = p=>applyMap(familyMaps[12],p);
const [A0,B0,C0,D0,E0,F0] = familyData.vertices.map(inPlane);
const toward = (p,t)=>p.map((x,i)=>C0[i]+t*(x-C0[i]));
const familyRings = variableCase.rings.map(r=>r.map(inPlane));
const pathOf = p=>'M'+p.map(([x,y])=>x.toFixed(14)+','+(-y).toFixed(14)).join('L')+'Z';
const farRings = familyRings.filter((r,i)=>i!==3).map(pathOf).join('');
function cubeScales([u,v]) {
  return [(1+v)/16, (5+u)/16];
}
function newShape(scales, many, cube=false) {
  const edge=[B0,A0,D0,E0,F0,C0], chips=[];
  let last=0;
  for (const t of scales) {
    const lo=last?(cube?1/4:many?(t+last)/2:0):0;
    const p=toward(B0,t), q=toward(D0,t);
    if(lo>0) {
      const b=toward(B0,lo), d=toward(D0,lo);
      edge.push(b,d,q,p);chips.push([b,p,q,d]);
    } else {
      edge.push(q,p);chips.push([C0,p,q]);
    }
    last=t;
  }
  const transferred=chips.map(r=>r.map(reflect));
  return {shape:farRings+pathOf(edge)+transferred.map(pathOf).join(''),edge,chips,transferred};
}
function familyFocus(t) {
  const b=toward(B0,t), d=toward(D0,t);
  return C0.map((x,i)=>(x+b[i]+d[i])/3);
}
// The window theorem uses the disk of radius L/12 around the point below.
const diskCenter=reflect(C0.map((x,i)=>.6*x+.3*B0[i]+.1*D0[i]));
const partnerPoint=p=>reflect(p).map((x,i)=>C0[i]+reflect(C0)[i]-x);
const halfWidth=1/160;
const sizeN=9;
const shapeUnit=1/(32768*9);
const startPattern=['.........','.##...##.','####.####','#########','#########','.#######.','..#####..','...###...','....#....'];
function cellRings(rows){
  const half=halfWidth, n=rows.length, shapes=[];
  const point=(x,y)=>[diskCenter[0]+half*(2*x/n-1),diskCenter[1]+half*(1-2*y/n)];
  rows.forEach((row,y)=>{
    for(const {index:x,0:text} of row.matchAll(/#+/g)){
      const end=x+text.length;
      shapes.push([point(x,y),point(end,y),point(end,y+1),point(x,y+1)]);
    }
  });
  return shapes;
}
function drawDiamond(i,value){
  const s=(3*i+1+value)*shapeUnit;
  const x=diskCenter[0]+20*i/(8192*3), y=diskCenter[1];
  return [[x-s,y],[x,y-s],[x+s,y],[x,y+s]];
}
function stamped(rings){
  const transferred=[...rings,...rings.map(poly=>poly.map(partnerPoint))];
  const chips=transferred.map(poly=>poly.map(reflect));
  return {chips,transferred,inserts:transferred.map(pathOf).join(''),
    shape:familyRings.concat(chips,transferred).map(pathOf).join('')};
}

const familyBoard=byId('familyArt'),zoomNodes=[byId('zoomA'),byId('zoomB')];
let preset='single',focusMode=0,desired=[.015,.032,.048];
function svgEl(parent,name,attr) {
  const el=document.createElementNS(svgNS,name);
  for(const key in attr)el.setAttribute(key,String(attr[key]));
  parent.append(el);return el;
}
function familyLayers(parent,main) {
  return familyMaps.map((m,i)=>svgEl(parent,'path',{
    transform:svgMatrix(m), fill:variableCase.colors[i], stroke:'var(--paper)',
    'stroke-linejoin':'round','stroke-width':main ? .0017 : .00048
  }));
}
const mainLayers=familyLayers(familyBoard,true);
const smallLayers=familyLayers(byId("smallArt"),true);
const zoomLayers=zoomNodes.map(node=>familyLayers(node,false));
const pairBox=byId('pairList');
function swatch(p,i) {
  const dot=document.createElement('span');
  dot.className='swatch';dot.style.setProperty('--part',variableCase.colors[i]);p.append(dot);
}
familyData.partner.forEach((j,i)=>{
  if(j<=i)return;
  const p=document.createElement('span');pairBox.append(p);
  swatch(p,i);p.append(document.createTextNode((i+1)+' ↔ '+(j+1)));swatch(p,j);
});
document.querySelector('.s1').style.setProperty('--part',variableCase.colors[0]);
document.querySelector('.s13').style.setProperty('--part',variableCase.colors[12]);
const refRings=zoomNodes.map(node=>svgEl(node,"path",{fill:"none",stroke:"var(--ink)"}));
let optimal=true, twins=false;
const pixels=byId('pixels'),pixelButtons=[],paint=[...startPattern].map(x=>Array.from(x));
let brush=null;
const rowsOfInk=()=>paint.map(row=>row.join(''));
function pixel(x,y,next){
  if(x<0||x>=sizeN||y<0||y>=sizeN||paint[y][x]===next)return false;
  paint[y][x]=next;
  mark(pixelButtons[y*sizeN+x],next==='#');
  return true;
}
function fillInk(make){
  for(let y=0;y<sizeN;y++)for(let x=0;x<sizeN;x++)pixel(x,y,make(x,y)?'#':'.');
  familyDraw();
}
for(let y=0;y<sizeN;y++)for(let x=0;x<sizeN;x++){
  const b=document.createElement('button');
  b.type='button';b.tabIndex=x+y===0?0:-1;
  b.setAttribute('aria-label','Row '+(y+1)+', column '+(x+1));
  mark(b,paint[y][x]==='#');
  b.onkeydown=e=>{
    const step={ArrowUp:[0,-1],ArrowDown:[0,1],ArrowLeft:[-1,0],ArrowRight:[1,0]}[e.key];
    if(!step)return;
    e.preventDefault();b.tabIndex=-1;
    const next=pixelButtons[((y+step[1]+sizeN)%sizeN)*sizeN+(x+step[0]+sizeN)%sizeN];
    next.tabIndex=0;next.focus();
  };
  b.onclick=e=>{if(e.detail===0){pixel(x,y,paint[y][x]==='#'?'.':'#');familyDraw()}};
  pixels.append(b);pixelButtons.push(b);
}
function penPosition(e){
  const box=pixels.getBoundingClientRect();
  return [Math.floor((e.clientX-box.left)*sizeN/box.width),Math.floor((e.clientY-box.top)*sizeN/box.height)];
}
pixels.onpointerdown=e=>{
  if(e.button!==0||brush)return;
  const [x,y]=penPosition(e);
  if(!paint[y]?.[x])return;
  e.preventDefault();pixels.setPointerCapture(e.pointerId);
  brush={id:e.pointerId,ink:paint[y][x]==='#'?'.':'#',x,y};
  pixel(x,y,brush.ink);familyDraw();
};
pixels.onpointermove=e=>{
  if(!brush||e.pointerId!==brush.id)return;
  const [x,y]=penPosition(e);
  if(!paint[y]?.[x])return;
  let change=false;
  const dx=x-brush.x,dy=y-brush.y,n=Math.max(Math.abs(dx),Math.abs(dy));
  for(let i=1;i<=n;i++)change=pixel(Math.round(brush.x+i*dx/n),Math.round(brush.y+i*dy/n),brush.ink)||change;
  brush.x=x;brush.y=y;
  if(change)familyDraw();
};
pixels.onpointerup=pixels.onpointercancel=pixels.onlostpointercapture=()=>{brush=null};
byId('heart').onclick=()=>fillInk((x,y)=>startPattern[y][x]==='#');
byId('clearInk').onclick=()=>fillInk(()=>false);
byId('dotGrid').onclick=()=>fillInk((x,y)=>x===y||x+y===8);
byId('ring').onclick=()=>fillInk((x,y)=>[2,3].includes(Math.max(Math.abs(x-4),Math.abs(y-4))));
byId('twinView').onclick=()=>{twins=!twins;familyDraw()};
byId('saveInk').onclick=()=>{
  const url=URL.createObjectURL(new Blob([rowsOfInk().join('\n')+'\n'],{type:'text/plain;charset=utf-8'}));
  const a=document.createElement('a');a.href=url;a.download='pattern.txt';a.click();
  setTimeout(()=>URL.revokeObjectURL(url),10000);
};
byId('freeAlign').onclick=()=>{optimal=true;familyDraw()};
byId('fixedAlign').onclick=()=>{optimal=false;familyDraw()};

let referencePoint=[.25,.75];
function cubePoint(){return ['outerScale','innerScale'].map(id=>byId(id).valueAsNumber/100)}
function drawCubeReadout([u,v]){
  const [a,b]=referencePoint;
  const d=Math.max(Math.abs(u-a),Math.abs(v-b));
  byId('outerValue').textContent=u.toFixed(2);
  byId('innerValue').textContent=v.toFixed(2);
  byId('outerScale').setAttribute('aria-valuetext',u.toFixed(2));
  byId('innerScale').setAttribute('aria-valuetext',v.toFixed(2));
  byId('refPoint').textContent='Reference ('+a.toFixed(2)+', '+b.toFixed(2)+')';
  byId('refDistance').textContent=d?d.toFixed(2)+' ε ≈ '+(optimal?
    (d*shapeUnit*1e6).toFixed(3)+' × 10⁻⁶':(d*unitLength/16).toFixed(6)):'0';
  mark(byId('freeAlign'),optimal);mark(byId('fixedAlign'),!optimal);
  byId('distanceKind').textContent=optimal?'Best-fit distance':'Hausdorff distance';
  byId('labU').textContent=optimal?'Marker 1':'Outer';
  byId('labV').textContent=optimal?'Marker 2':'Inner';
}
function familyDraw(){
  const cube=preset==='cube',many=preset==='bands', t=byId('scale').valueAsNumber/100;
  const scales=cube?cubeScales(cubePoint()):many?desired.map(x=>x/unitLength):[t];
  if(cube)drawCubeReadout(cubePoint());
  const ink=preset==='pattern', marks=cube&&optimal;
  const extra=ink||marks;
  const outer=cube?3/8:scales[scales.length-1]||.4;
  const r=extra?stamped(ink?cellRings(rowsOfInk()):cubePoint().map((v,i)=>drawDiamond(i,v))):newShape(scales,many,cube);
  const whole=familyRings.map(pathOf).join('');
  let center=familyFocus(outer), points=[center,reflect(center)], magnify=points;
  if(extra){
    let q=diskCenter;
    if(ink&&twins)q=diskCenter.map((x,i)=>(x+partnerPoint(diskCenter)[i])/2);
    points=[reflect(q),q];
    magnify=marks?[reflect(diskCenter),[diskCenter[0]+20/(8192*3),diskCenter[1]]]:points;
  }
  mark(byId('twinView'),twins);
  byId('paintCount').textContent='Filled '+paint.flat().filter(x=>x==='#').length+' / 81';
  byId('aLab').textContent=marks?'Marker 1 cut':'Cut from part 1';
  byId('bLab').textContent=marks?'Marker 2 insert':'Cut from part 13';
  byId('sValue').textContent=t.toFixed(2);
  byId('diameter').textContent='≈ '+(unitLength*t).toFixed(6);
  byId('scale').setAttribute('aria-valuetext',t.toFixed(2));
  byId('oneTools').hidden=many||cube||ink;byId('stampTools').hidden=!ink;byId('manyTools').hidden=!many;byId('cubeTools').hidden=!cube;
  mark(byId('stampCut'),ink);mark(byId('oneCut'),!many&&!cube&&!ink);mark(byId('manyCuts'),many);mark(byId('cubeCut'),cube);
  mark(byId('fFocus'),focusMode===1);mark(byId('fSolo'),focusMode===2);
  byId('pointers').replaceChildren();
  mainLayers.forEach((el,i)=>{
    const visible=!focusMode||i===0||(focusMode===1&&i===12);
    el.setAttribute('fill',visible?variableCase.colors[i]:'var(--fill)');
    el.setAttribute('d',extra?whole:r.shape);
    const insert=smallLayers[i];
    insert.setAttribute('fill',visible?variableCase.colors[i]:'var(--fill)');
    insert.setAttribute('stroke','none');
    insert.setAttribute('d',r.inserts||'');
  });
  points.forEach(([x,y],idx)=>{
    const tipX=idx===0?-.985:.544,tipY=idx===0?-.906:-1.035;
    const k=.062/Math.hypot(tipX-x,tipY+y);
    const g=byId('pointers');
    const line={stroke:'var(--ink)','stroke-width':.0048,fill:'none'};
    svgEl(g,'path',{d:'M'+(x+k*(tipX-x))+','+(-y+k*(tipY+y))+'L'+tipX+','+tipY,...line});
    svgEl(g,'circle',{cx:x,cy:-y,r:.062,stroke:'var(--paper)','stroke-width':.012,fill:'none'});
    svgEl(g,'circle',{cx:x,cy:-y,r:.062,...line});
    svgEl(g,'circle',{cx:tipX,cy:tipY,r:.058,fill:'var(--ink)'});
    const text=svgEl(g,'text',{x:tipX,y:tipY+.025,'text-anchor':'middle','font-size':.069,'font-weight':600,fill:'var(--paper)'});
    text.textContent=idx?'B':'A';
    const w=ink?(twins?.061:.030):marks?(idx?20:8)*shapeUnit:
      cube?.084:many?Math.max(.00000001,outer*unitLength*2.25):.111;
    const h=w/1.55;
    const [cx,cy]=magnify[idx];
    zoomNodes[idx].setAttribute('viewBox',[cx-w/2,-cy-h/2,w,h].join(' '));
    const ring=refRings[idx];
    ring.setAttribute('d',marks?pathOf(drawDiamond(idx,referencePoint[idx]).map(p=>idx?p:reflect(p))):'');
    ring.setAttribute('stroke','var(--paper)');
    ring.setAttribute('stroke-width',w*.010);
    ring.setAttribute('stroke-dasharray',[w*.025,w*.015].join(' '));
    zoomLayers[idx].forEach((el,i)=>{
      el.setAttribute('d',r.shape);
      el.setAttribute('fill-rule','evenodd');
      el.setAttribute('stroke-width',ink?0:w*.0035);
      el.setAttribute('fill',i===0||i===12?variableCase.colors[i]:'var(--fill)');
    });
  });
  byId('fNote').textContent=ink?
    'A single edit changes four cells of area in the prototype. Holes and disconnected patterns are allowed.':marks?
    'The dashed outline marks the reference. Even after the best rigid alignment, the distance is the larger slider change times ε = 1/294912.':cube?
    'Each part has 12 components and 25 triangles. The distance is the larger slider change times ε = L/16.':many?
    (scales.length?
      'Each part has '+(10+scales.length)+' components, as many interior components and '+(17+4*scales.length)+' triangles. Each requested diameter occurs once.':
      'No extra cuts. Each part has 10 components and 17 triangles. All diameters are at least L/2.'):
    'The small triangles exchange colors at A and B. Each part has 11 components, 11 interior components and 21 triangles.';
}
byId('fFocus').onclick=()=>{focusMode=focusMode===1?0:1;familyDraw()};
byId('fSolo').onclick=()=>{focusMode=focusMode===2?0:2;familyDraw()};
byId('oneCut').onclick=()=>{preset='single';familyDraw()};
byId('manyCuts').onclick=()=>{preset='bands';familyDraw()};
byId('cubeCut').onclick=()=>{preset='cube';familyDraw()};
byId('stampCut').onclick=()=>{preset='pattern';familyDraw()};
byId('refHere').onclick=()=>{referencePoint=cubePoint();familyDraw()};
byId('outerScale').oninput=byId('innerScale').oninput=familyDraw;
byId('scale').oninput=familyDraw;
function parseSizes(str){
  if(['∅','{}','[]'].includes(str.trim()))return [];
  const parts=str.trim().split(/[\s,，、;；]+/).filter(Boolean);
  if(!parts.length)throw Error('Enter diameters or {} for the empty set.');
  const vals=parts.map(v=>/^\+?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?$/i.test(v)?Number(v):NaN);
  if(vals.some(v=>!(v>0 && v<unitLength/2)))throw Error('Use diameters strictly between 0 and L/2 ≈ 0.0546949.');
  const sizes=Array.from(new Set(vals)).sort((a,b)=>a-b);
  if(sizes.some((v,i)=>v-(i===0?0:sizes[i-1])<1e-10))throw Error('These values are too small or too close for the display precision.');
  return sizes;
}
byId('manyTools').onsubmit=event=>{
  event.preventDefault();
  try{
    desired=parseSizes(byId('sizes').value);
    byId('errors').textContent='';byId('sizes').removeAttribute('aria-invalid');
    byId('sizes').value=desired.length?desired.join(', '):'∅'; familyDraw();
  }catch(e){byId('errors').textContent=e.message;byId('sizes').setAttribute('aria-invalid','true')}
};
function view(n){
  const f=n===0;
  byId('fixedView').hidden=f;byId('family').hidden=!f;
  if(f){
    stop();
    document.querySelectorAll('[data-n]').forEach(b=>mark(b,Number(b.dataset.n)===0));
    document.title='Dodecagon families · Dissections';
    familyDraw();
  }else start(n);
}
document.querySelectorAll('[data-n]').forEach(b=>b.onclick=()=>view(Number(b.dataset.n)));
const initial=document.body.dataset.exhibit||location.hash;
if(initial==='#cube'){preset='cube';optimal=false}
if(initial==='#align')preset='cube';
if(initial==='#pattern')preset='pattern';
if(initial==='#bands')preset='bands';
view(initial==='#10'?10:initial==='#12'?12:0);
