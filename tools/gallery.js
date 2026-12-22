cases => {
  const src=document.createElement('canvas'),dst=document.createElement('canvas');
  const paints=cases.map(v=>{
    function poly(poly){
      const result=new Path2D();
      for (let i=0;i<poly.length;i++) result[i===0?'moveTo':'lineTo'](...poly[i]);
      result.closePath();return result;
    }
    v.shape=v.points.map(row=>{
      const path=new Path2D();
      for(const tri of v.mesh)path.addPath(poly(tri.map(i=>row[i])));
      return path;
    });
    v.border=poly(v.hull);
    return v;
  });
  window.frame=(theta,reflect,full,width)=>{
    const height=Math.round(width*5/13);
    src.width=width*2;src.height=height*2;
    const c=src.getContext('2d');
    c.scale(src.width/1170,src.width/1170);
    c.fillStyle='#fffefb';c.fillRect(0,0,1170,452);
    c.textAlign='center';c.lineJoin='round';
    for(let i=0;i<3;i++){
      const v=paints[i],x=195+390*i,s=v.n===5?166:158;
      const mid=x-v.shift*s;
      c.save();c.translate(mid,187);c.scale(s,-s);
      c.fillStyle='#e2ebe7';c.fill(v.border);
      if (full>0){
        c.globalAlpha=full;
        for(let j=0;j<v.k;j++){c.fillStyle=v.colors[j];c.fill(v.shape[j]);}
        c.globalAlpha=1;
      }
      c.strokeStyle='#365862';c.lineWidth=.92/s;c.stroke(v.border);
      if(full<1){
        const moving=Math.sin(Math.PI*theta)**2+Math.sin(Math.PI*reflect)**2;
        if(moving>0){
          c.globalAlpha=.22*moving;
          for(const j of theta>0 && theta<1 ? [0,1] : [0,v.k/2]){
            const k=j+(theta===1?1:0)+(reflect===1?v.k/2:0);
            c.fillStyle=v.colors[k];c.fill(v.shape[k]);
          }
          c.globalAlpha=1;
        }
        // Orthographic projection of a rigid 3D flip about the reflection axis.
        c.save();c.rotate(v.axis);c.scale(1,Math.cos(reflect*Math.PI));c.rotate(-v.axis);
        c.translate(v.offset[0]*theta,v.offset[1]*theta);c.rotate(v.angle*theta);
        const color=[1,3,5].map(j=>{
          const component=k=>parseInt(v.colors[k].slice(j,j+2),16);
          const mix=k=>component(k)*(1-theta)+component(k+1)*theta;
          return Math.round(mix(0)*(1-reflect)+mix(v.k/2)*reflect);
        });
        c.fillStyle='rgb('+color.join(',')+')';c.fill(v.shape[0]);c.restore();
        if(Math.abs(Math.cos(reflect*Math.PI))<1e-8){
          const idx=theta===1?1:0,co=Math.cos(v.axis),si=Math.sin(v.axis);
          const proj=v.points[idx].map(([x,y])=>x*co+y*si);
          const lo=Math.min(...proj),hi=Math.max(...proj);
          c.beginPath();c.moveTo(co*lo,si*lo);c.lineTo(co*hi,si*hi);
          c.lineWidth=1.3/s;c.strokeStyle='#275367';c.stroke();
        }
      }
      c.restore();
      c.fillStyle='#142f39';c.font='32px Georgia,serif';c.fillText(v.name,x,397);
      c.fillStyle='#106068';c.font='500 20px Arial,sans-serif';c.fillText(v.k+' congruent parts',x,429);
    }
    dst.width=width;dst.height=height;
    const out=dst.getContext('2d');out.imageSmoothingEnabled=true;out.imageSmoothingQuality='high';
    out.drawImage(src,0,0,width,height);
    return dst.toDataURL().split(',')[1];
  };
}
