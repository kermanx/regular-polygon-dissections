'use strict';
const cases=JSON.parse(document.getElementById('cases').textContent);
const el=id=>document.getElementById(id);
const board=el('board'), svgNS='http://www.w3.org/2000/svg';
const shortMotion=window.matchMedia('(prefers-reduced-motion: reduce)');
let d, order, picked=null, from=null, to=null, motion=0, scene=0, showingMove=false;
let zoom=1, center=[0,0], drag=null, moved=false, sample=0, nextTarget=1;
let coords, groupOf, vertexGroups, neighbors, paths, examplePairs;
const pstr=v=>v.map(n=>(+n.toFixed(10)).toString()).join(',');
const poly=p=>'M'+p.map(pstr).join('L')+'Z';
const shape=(points,mesh)=>mesh.map(t=>poly(t.map(i=>points[i]))).join('');
const centroid=v=>v.reduce(([x,y],p)=>[x+p[0]/v.length,y+p[1]/v.length],[0,0]);
const distance=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1]);
const area=([a,b],[c,e],[x,y])=>(c-a)*(y-b)-(e-b)*(x-a);
const hidden='#e1e5df';
const gray='#e9ece7';
const palette=['#1b7080','#b04450','#4d7975','#a66d2e','#765792','#216789','#c95233','#377349','#9d507a','#256361','#715c4b'];
const number=i=>String(i+1).padStart(2,'0');
function node(parent,name,attrs){
  const elem=document.createElementNS(svgNS,name);
  for(const [k,v] of Object.entries(attrs))elem.setAttribute(k,v);
  parent.appendChild(elem);return elem;
}
function status(s,active=false){
  el('status').textContent=s;el('status').dataset.active=String(active);
  el('clear').disabled=!from;
}
function note(){
  if (el('separate').checked) return status('Touching interior components have different colors. Distant ones may share a color.');
  if (el('pin').checked) return status('Dots mark shared vertices of distinct interior components. The contact itself is a single point.');
  status('Select two points of one color or try “Trace a path”. Zoom in to pan.');
}
function stop(){
  cancelAnimationFrame(motion);motion=0;scene++;
  el('actor').removeAttribute('d');
  el('actor').removeAttribute('transform');
  el('movetext').textContent='Move part';showingMove=false;
}
function clearTrack(){
  stop();from=to=null;
  for (const n of ['route','trail'])el(n).removeAttribute('d');
  el('marks').replaceChildren();
}
function animate(ms,paint,done){
  const epoch=scene;const start=performance.now();
  function frame(t){
    if(scene!==epoch)return;
    const s=shortMotion.matches ? 1:Math.max(0,Math.min(1,(t-start)/ms));
    paint(s);
    if(s<1) motion=requestAnimationFrame(frame);
    else {motion=0;if(done)done();}
  }
  frame(start);
}
// Two faces are neighbors only if they have a common integer vertex label.
// We never infer a link by comparing their rounded screen coordinates.
function graph(){
  neighbors=d.mesh.map(()=>[]);vertexGroups=coords[0].map(()=>new Set());
  groupOf=d.cert.groups.flatMap((len,i)=>Array(len).fill(i));
  d.mesh.forEach((t,i)=>{
    t.forEach(v=>vertexGroups[v].add(groupOf[i]));
    for(let j=0;j<i;j++){
      const common=t.filter(v=>d.mesh[j].includes(v));
      if(!common.length)continue;
      neighbors[i].push([j,common]);neighbors[j].push([i,common]);
    }
  });
  const contact=d.cert.groups.map(()=>new Set());
  d.touch.forEach(([i,j])=>{contact[i].add(j);contact[j].add(i);});
  const colors=Array(contact.length).fill(-1);
  [...contact.keys()].sort((i,j)=>contact[j].size-contact[i].size).forEach(i=>{
    const taken=new Set([...contact[i]].map(j=>colors[j]));
    for(let k=0;k<palette.length;k++){
      const index=(3*i+k)%palette.length;
      if(!taken.has(index)){colors[i]=index;break;}
    }
    if(colors[i]===-1)throw Error('Insufficient color palette');
  });
  d.groupColors=colors.map(k=>palette[k]);
  const pts=d.mesh.map(t=>centroid(t.map(i=>coords[0][i])));
  const areaOf=d.mesh.map(t=>Math.abs(area(...t.map(i=>coords[0][i]))));
  examplePairs=[];
  for(let a=0;a<6;a++){
    const dir=[Math.cos(Math.PI*a/6),Math.sin(Math.PI*a/6)];
    const rank=i=>pts[i][0]*dir[0]+pts[i][1]*dir[1];
    const ids=Array.from(pts.keys()).filter(i=>areaOf[i]>.15*Math.max(...areaOf));
    ids.sort((i,j)=>rank(i)-rank(j));
    examplePairs.push([ids[0],ids[ids.length-1]]);
  }
}
function buildSwatches(){
  const box=el('swatches');box.replaceChildren();box.classList.toggle('four',d.colors.length===4);
  d.colors.forEach((color,i)=>{
    const b=document.createElement('button');b.type='button';b.textContent=number(i);
    b.setAttribute('aria-label','Part '+(i+1));b.style.setProperty('--c',color);
    const channels=color.slice(1).match(/../g).map(p=>parseInt(p,16)/255);
    const L=channels.reduce((s,t,i)=>s+[.2126,.7152,.0722][i]*(t<=.04045?t/12.92:((t+.055)/1.055)**2.4),0);
    b.style.setProperty('--fg',L>.18?'#091d20':'#fff');
    b.onclick=()=>select(i);box.appendChild(b);
  });
}
function draw(){
  const pic=el('parts');pic.replaceChildren();
  const k=picked??0, split=el('separate').checked;
  for(let i=0;i<paths.length;i++)if(i!==picked)node(pic,'path',{d:paths[i],fill:picked===null?d.colors[i]:hidden});
  if(picked!==null){
    if(!split)node(pic,'path',{d:paths[k],fill:d.colors[k]});
    else{
      let j=0;
      d.cert.groups.forEach((n,g)=>{
        node(pic,'path',{d:shape(coords[k],d.mesh.slice(j,j+n)),fill:d.groupColors[g]});
        j+=n;
      });
    }
  }
  el('outer').setAttribute('d',poly(d.outline.map(([x,y])=>[x,-y])));
  el('mesh').setAttribute('d',el('net').checked?(picked===null?paths.join(''):paths[k]):'');
  const pins=el('tips');pins.replaceChildren();
  if(el('pin').checked)vertexGroups.forEach((gs,v)=>{
    if(gs.size>1)node(pins,'circle',{cx:coords[k][v][0],cy:coords[k][v][1],r:.009/zoom**.7,
      stroke:'#213b3d','stroke-width':.0026/zoom**.7,fill:'#ffe9a7'});
  });
  [...el('swatches').children].forEach((b,i)=>b.setAttribute('aria-pressed',String(i===picked)));
  el('full').setAttribute('aria-pressed',String(picked===null));
  el('label').textContent=picked===null?'Choose a part':'Part '+number(k);
}
function select(i){
  clearTrack();picked=i;
  if(i===null){el('pin').checked=el('separate').checked=false;}
  if(i!==null && i!==0)nextTarget=i;
  if(i===0)nextTarget=1;
  draw();note();
}
function init(n){
  d=cases[n];order=n;sample=0;nextTarget=1;
  coords=d.copies.map(set=>set.map(([x,y])=>[x,-y]));
  paths=coords.map(pts=>shape(pts,d.mesh));graph();buildSwatches();
  const title={5:'Pentagon in four',10:'Decagon in eight',12:'Dodecagon in sixteen'};
  document.title=title[n]+' · Dissections';
  const source={5:'PentagonExtra',10:'DecagonPath',12:'DodecagonPath'};
  const label={5:'pentagon',10:'decagon',12:'dodecagon'};
  el('tag').textContent=number([5,10,12].indexOf(n))+' / PATH CONNECTED';
  el('headline').textContent=title[n];
  el('explain').textContent='Each color is one part. Join any two points in it with at most '+d.limit+' straight segments. A path may pass through a single shared vertex.';
  el('faces').textContent=d.mesh.length;el('components').textContent=d.cert.groups.length;
  el('theorem').textContent='Dissections.'+label[n]+'_connected';
  el('source').href=(document.body.dataset.repo||'')+'Dissections/'+source[n]+'.lean';
  document.querySelectorAll('nav button').forEach(b=>b.setAttribute('aria-pressed',String(+b.dataset.n===n)));
  el('net').checked=false;
  el('caption').textContent=el('headline').textContent;
  select(null);setView(1,[0,0]);
}
function visit(n){
  if(n===order)return;
  location.hash=(document.body.dataset.prefix||'')+n;
}
function readLocation(){
  if(window.openExhibit?.(location.hash))return;
  const n=Number(location.hash.replace(/^#(?:path)?/,''));
  init(cases[n]?n:5);
}
function trace(a,b){
  const prior=new Map([[a.i,null]]),list=[a.i];
  for(let z=0;z<list.length&&!prior.has(b.i);z++){
    const i=list[z];
    for(const [j,vertices] of neighbors[i])if(!prior.has(j)){
      prior.set(j,{i,vertices});list.push(j);
    }
  }
  if(!prior.has(b.i))throw Error('Missing vertex chain');
  const chain=[b.p],groups=new Set([groupOf[b.i]]);
  let steps=1,transfers=0;
  for(let i=b.i;i!==a.i;){
    const entry=prior.get(i);
    if(groupOf[i]!==groupOf[entry.i])transfers++;
    chain.push(centroid(entry.vertices.map(v=>coords[a.k][v])));
    steps++;i=entry.i;groups.add(groupOf[i]);
  }
  chain.push(a.p);
  return {points:chain.reverse(),steps,groups:groups.size,transfers};
}
function flag(hit,text){
  const scale=1/Math.abs(board.getScreenCTM().a);
  const g=node(el('marks'),'g',{transform:'translate('+pstr(hit.p)+') scale('+scale+')'});
  node(g,'circle',{class:'flag',r:9.6});
  node(g,'text',{x:0,y:.4}).textContent=text;
}
function renderTrack(active){
  el('marks').replaceChildren();
  if(!from)return;
  flag(from,'A');
  if(!to)return;
  const t=trace(from,to),line='M'+t.points.map(pstr).join('L');
  const elems=['trail','route'].map(el);
  elems.forEach(p=>p.setAttribute('d',line));
  const length=elems[0].getTotalLength();
  const px=length*Math.abs(board.getScreenCTM().a)+1;
  const setProgress=x=>elems.forEach(p=>{
    if(x===1){p.removeAttribute('stroke-dasharray');p.removeAttribute('stroke-dashoffset');}
    else{
      p.setAttribute('stroke-dasharray',px+' '+px);
      p.setAttribute('stroke-dashoffset',px*(1-x));
    }
  });
  flag(to,'B');
  if(active && length>1e-7)animate(Math.min(3500,900+370*length),setProgress);
  else setProgress(1);
  status('Part '+number(from.k)+' · '+t.steps+(t.steps===1?' triangle':' triangles')+' across '+t.groups+
    (t.groups===1?' interior component.':' interior components.'),true);
}
function find(x,y){
  const check=i=>{
    const z=coords[i];
    for(let t=0;t<d.mesh.length;t++){
      const [a,b,c]=d.mesh[t].map(v=>z[v]);
      const h=[area(a,b,[x,y]),area(b,c,[x,y]),area(c,a,[x,y])];
      if(h.every(q=>q>=-1e-12)||h.every(q=>q<=1e-12))return {k:i,i:t,p:[x,y]};
    }
    return null;
  };
  if(picked!==null){ const match=check(picked);if(match)return match; }
  for(let i=0;i<paths.length;i++)if(i!==picked){const hit=check(i);if(hit)return hit;}
  return null;
}
function choose(hit){
  if(!hit)return;
  if(!from||to||from.k!==hit.k){
    const changed=from&&!to&&from.k!==hit.k;
    select(hit.k);from=hit;renderTrack(false);
    status((changed?'Switched to part '+number(hit.k)+'. ':'Start A selected. ')+'Choose B in the same part.',true);
  }else{
    if(distance(from.p,hit.p)<1e-5){status('Pick a different point for B.',true);return;}
    stop();to=hit;renderTrack(true);
  }
}
function example(){
  const k=picked??0;
  select(k);setView(1,[0,0]);
  [from,to]=examplePairs[sample++%examplePairs.length].map(i=>({k,i,p:centroid(d.mesh[i].map(v=>coords[k][v]))}));
  renderTrack(true);
}
function move(){
  if(showingMove){stop();draw();note();return;}
  const end=nextTarget;
  nextTarget=end%(paths.length-1)+1;
  select(null);setView(1,[0,0]);
  showingMove=true;el('movetext').textContent='Stop';
  const motion=d.cert.moves[end],r=Math.sqrt(d.cert.d);
  const sy=Math.sqrt((d.cert.h[0]+d.cert.h[1]*r)/d.cert.g);
  const decode=([a,b])=>(a+r*b)/d.cert.m;
  const [a,,c]=motion.matrix.map(decode);
  const rad=Math.atan2(-sy*c,a),det=motion.flip?-1:1;
  const offset=motion.offset,t=[decode(offset)/d.cert.den,-sy*decode(offset.slice(2))/d.cert.den];
  const actor=el('actor');actor.setAttribute('d',paths[0]);actor.setAttribute('fill',d.colors[0]);
  const original=el('parts').children;
  for(let k=0;k<original.length;k++)original[k].setAttribute('fill',k===end?d.colors[k]:gray);
  original[end].setAttribute('fill-opacity','.55');
  status('Part 01 moves onto part '+number(end)+'. '+(motion.flip?'The flip is shown in projection.':'All triangles move together.'),true);
  animate(2250,p=>{
    const v=Math.min(1,1.28*p),w=(1-Math.cos(v*Math.PI))/2;
    const flip=det===1?1:Math.cos(w*Math.PI);
    actor.setAttribute('transform','translate('+t.map(x=>x*w).join(' ')+') rotate('+(rad*180/Math.PI*w)+') scale(1 '+flip+')');
  },()=>{
    showingMove=false;el('movetext').textContent='Move part';actor.removeAttribute('d');
    picked=end;draw();
    status('Part 01 matches part '+number(end)+' exactly. Choose another color and press Move part.',true);
  });
}
function setView(value,mid){
  if(motion){const wasMove=showingMove;stop();if(wasMove)note();}
  zoom=Math.max(1,Math.min(8,value));
  const edge=1.06/zoom;
  center=mid.map(x=>Math.min(1.06-edge,Math.max(edge-1.06,x)));
  board.setAttribute('viewBox',[center[0]-edge,center[1]-edge,2*edge,2*edge].join(' '));
  board.style.touchAction=zoom>1?'none':'manipulation';
  board.style.cursor=zoom>1?'grab':'crosshair';
  el('zoom').value=zoom;el('zoom').setAttribute('aria-valuetext',zoom.toFixed(1)+'×');
  el('minus').disabled=zoom<=1;el('plus').disabled=zoom>=8;
  draw();renderTrack(false);
}
function localPoint(e){
  const p=board.createSVGPoint();p.x=e.clientX;p.y=e.clientY;
  const q=p.matrixTransform(board.getScreenCTM().inverse());return [q.x,q.y];
}
board.addEventListener('pointerdown',e=>{
  if(!e.isPrimary||e.button!==0)return;
  moved=false;drag={id:e.pointerId,x:e.clientX,y:e.clientY,mid:center.slice()};
  if(zoom>1){board.setPointerCapture(e.pointerId);board.style.cursor='grabbing';}
});
board.addEventListener('pointermove',e=>{
  if(!drag||e.pointerId!==drag.id)return;
  const dx=e.clientX-drag.x,dy=e.clientY-drag.y;
  if(Math.hypot(dx,dy)>5)moved=true;
  if(moved&&zoom>1){
    const scale=2.12/(board.getBoundingClientRect().width*zoom);
    setView(zoom,[drag.mid[0]-scale*dx,drag.mid[1]-scale*dy]);board.style.cursor='grabbing';
  }
});
board.addEventListener('pointerup',e=>{
  if(!drag||drag.id!==e.pointerId)return;
  if(!moved)choose(find(...localPoint(e)));
  drag=null;board.style.cursor=zoom>1?'grab':'crosshair';
});
board.addEventListener('pointercancel',()=>{drag=null;});
el('zoom').oninput=e=>setView(+e.target.value,center);
el('plus').onclick=()=>setView(zoom*1.6,center);
el('minus').onclick=()=>setView(zoom/1.6,center);
el('fit').onclick=()=>setView(1,[0,0]);
el('clear').onclick=()=>{clearTrack();draw();note();};
el('full').onclick=()=>select(null);
el('example').onclick=example;
el('move').onclick=move;
el('save').onclick=()=>{
  const file=URL.createObjectURL(new Blob([JSON.stringify(d.cert)+'\n'],{type:'application/json'}));
  const a=document.createElement('a');a.href=file;a.download={5:'Pentagon.json',10:'DecagonPath.json',12:'DodecagonPath.json'}[order];a.click();
  setTimeout(()=>URL.revokeObjectURL(file),3000);
};
for(const k of ['pin','separate','net'])el(k).onchange=()=>{
  stop();
  if(k!=='net'&&el(k).checked&&picked===null)picked=0;
  draw();renderTrack(false);
  if(!from)note();
};
document.querySelectorAll('nav button').forEach(b=>b.onclick=()=>visit(+b.dataset.n));
window.addEventListener('hashchange',readLocation);
window.addEventListener('resize',()=>{ if(from){stop();renderTrack(false);} });
readLocation();
