'use strict';
/* After Hours: Gorilla Tutorial. Plain WebGL2 + WebXR, no libraries.
   World position = headset (local-floor) position + rig offset. Nothing ever yaws the rig or any object. */

// ---------- math ----------
const add=(a,b)=>[a[0]+b[0],a[1]+b[1],a[2]+b[2]];
const sub=(a,b)=>[a[0]-b[0],a[1]-b[1],a[2]-b[2]];
const mul=(a,s)=>[a[0]*s,a[1]*s,a[2]*s];
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
const len=a=>Math.hypot(a[0],a[1],a[2]);
const norm=a=>{const l=len(a)||1;return mul(a,1/l)};
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const clamp=(v,a,b)=>Math.max(a,Math.min(b,v));
const basis=(x,y,z,p)=>new Float32Array([x[0],x[1],x[2],0,y[0],y[1],y[2],0,z[0],z[1],z[2],0,p[0],p[1],p[2],1]);
const trans=p=>basis([1,0,0],[0,1,0],[0,0,1],p);
const IDENT=trans([0,0,0]);
function mm(a,b){const o=new Float32Array(16);for(let c=0;c<4;c++)for(let r=0;r<4;r++)o[c*4+r]=a[r]*b[c*4]+a[4+r]*b[c*4+1]+a[8+r]*b[c*4+2]+a[12+r]*b[c*4+3];return o}

// ---------- tuning ----------
const EYE=0.8, HAND_R=0.06, ARM=1.2, GRAV=9.8, JUMP=1.05, MAXSPD=3.8;
const SL=12, DROP=3, K=DROP/SL; // ramp length, drop, gradient

// ---------- world layout (metres) ----------
// L shape: wide top section (z -3..0) plus a narrow leg on the left (z 0..2.8). The window is on the top wall.
const H=3.1, X0=-4, X1=4, XL=-1, Z0=-5, Z1=0, Z2=3.5;
const ZB=Z2+SL, Z3=ZB+3; // ramp foot, far wall
const groundY=z=>-clamp((z-Z2)*K,0,DROP);
const WIN={x0:-2.3,x1:-0.3,y0:0.9,y1:2.2};
const box=(x0,y0,z0,x1,y1,z1)=>({min:[x0,y0,z0],max:[x1,y1,z1]});
const T=0.3;
const STATIC=[
  box(X0-T,-T,Z0-T,X1+T,0,Z1),            // floor top
  box(X0-T,-T,Z1,XL+T,0,Z2),            // floor leg
  box(X0-T,H,Z0-T,X1+T,H+T,Z2+T),         // ceiling
  box(X0-T,0,Z0-T,WIN.x0,H,Z0),           // north wall around window
  box(WIN.x1,0,Z0-T,X1+T,H,Z0),
  box(WIN.x0,0,Z0-T,WIN.x1,WIN.y0,Z0),
  box(WIN.x0,WIN.y1,Z0-T,WIN.x1,H,Z0),
  box(WIN.x0,WIN.y0,Z0-0.14,WIN.x1,WIN.y1,Z0-0.1), // glass
  box(X0-T,-DROP-T,Z0,X0,H,Z3+T),               // west wall
  box(X1,0,Z0,X1+T,H,Z1+T),               // east wall
  box(XL,0,Z1,X1,H,Z1+T),                 // inner corner, south of top section
  box(XL,-DROP-T,Z1+T,XL+T,H,Z3+T),             // leg east wall
  box(X0,-DROP,Z3,XL,H,Z3+T),             // far end wall
  box(X0-T,-DROP-T,ZB,XL+T,-DROP,Z3+T),   // lower floor
  box(X0-T,H,Z2+T,XL+T,H+T,Z3+T),         // ramp ceiling
];

// ---------- geometry ----------
function Mesh(){
  const v=[];
  const tri=(p,n,c)=>{for(const q of p)v.push(...q,...n,...c)};
  const m={v};
  // square rod from point a to point b
  m.bar=(a,b,t,col)=>{
    const d=sub(b,a),f=norm(d),x=norm(cross(f,Math.abs(f[1])>.9?[1,0,0]:[0,1,0])),y=cross(f,x),h=t/2;
    const ring=p=>[[-1,-1],[1,-1],[1,1],[-1,1]].map(([i,j])=>add(p,add(mul(x,i*h),mul(y,j*h))));
    const p=ring(a),q=ring(b),ns=[mul(y,-1),x,y,mul(x,-1)];
    for(let i=0;i<4;i++){const j=(i+1)%4;tri([p[i],p[j],q[j],p[i],q[j],q[i]],ns[i],col)}
    return m};
  m.tri=tri;
  m.box=(cx,cy,cz,sx,sy,sz,col)=>{
    const h=[sx/2,sy/2,sz/2],c=[cx,cy,cz];
    for(let a=0;a<3;a++)for(const s of[-1,1]){
      const b=(a+1)%3,d=(a+2)%3,n=[0,0,0];n[a]=s;
      const q=[[-1,-1],[1,-1],[1,1],[-1,1]].map(([i,j])=>{const p=[...c];p[a]+=s*h[a];p[b]+=i*h[b];p[d]+=j*h[d];return p});
      tri([q[0],q[1],q[2],q[0],q[2],q[3]],n,col);
    }return m};
  m.cyl=(cx,cy,cz,r,hh,col,seg=14,r2=r)=>{
    for(let i=0;i<seg;i++){
      const a=i/seg*6.2832,b=(i+1)/seg*6.2832,ca=Math.cos(a),sa=Math.sin(a),cb=Math.cos(b),sb=Math.sin(b);
      const p0=[cx+ca*r,cy-hh/2,cz+sa*r],p1=[cx+cb*r,cy-hh/2,cz+sb*r],p2=[cx+cb*r2,cy+hh/2,cz+sb*r2],p3=[cx+ca*r2,cy+hh/2,cz+sa*r2];
      tri([p0,p1,p2,p0,p2,p3],norm([ca+cb,0,sa+sb]),col);
      tri([[cx,cy+hh/2,cz],p3,p2],[0,1,0],col);
      tri([[cx,cy-hh/2,cz],p0,p1],[0,-1,0],col);
    }return m};
  return m;
}

// ---------- prop definitions (origin = floor centre) ----------
const RUST=[.32,.18,.11], STEEL=[.42,.45,.5], WOOD=[.36,.24,.13], CARD=[.42,.31,.18], DARK=[.07,.07,.08];
const PROPS={
  cart:{name:'Shopping Cart',hx:.44,hz:.60,h:.62,
    // colliders: basket floor, two sides, front, low rear
    col:[[0,.28,0,.44,.04,.60],[-.42,.46,0,.025,.16,.60],[.42,.46,0,.025,.16,.60],[0,.46,-.58,.44,.16,.025],[0,.34,.58,.44,.04,.025]],
    draw(m){
      const CHROME=[.62,.66,.72],RED=[.6,.07,.05],L=(a,b,i)=>[0,1,2].map(k=>a[k]+(b[k]-a[k])*i);
      for(const s of[-1,1]){
        // tapered basket: corners are top/bottom, front/rear
        const tf=[s*.37,.66,-.68],tr=[s*.44,.62,.56],bf=[s*.3,.32,-.5],br=[s*.38,.3,.55];
        m.bar(tf,tr,.035,CHROME);m.bar(bf,br,.028,CHROME);m.bar(tf,bf,.028,CHROME);m.bar(tr,br,.028,CHROME);
        for(let i=1;i<14;i++)m.bar(L(bf,br,i/14),L(tf,tr,i/14),.009,CHROME);
        for(const h of[.34,.67])m.bar(L(bf,tf,h),L(br,tr,h),.009,CHROME);
        // chassis: low rails, splayed legs, casters
        m.bar([s*.29,.16,-.5],[s*.37,.17,.5],.034,CHROME);
        m.bar([s*.37,.17,.5],[s*.4,.64,.65],.034,CHROME);
        m.bar([s*.37,.17,.5],[s*.34,.3,.2],.03,CHROME);
        m.bar([s*.29,.16,-.5],[s*.3,.32,-.42],.03,CHROME);
        for(const[x,z]of[[.29,-.5],[.37,.48]]){
          m.box(s*x,.135,z,.05,.05,.05,CHROME);
          for(const q of[-.032,.032])m.box(s*x+q,.1,z,.012,.08,.05,STEEL);
          for(let k=0;k<3;k++){const g=k*1.0472,c=Math.cos(g)*.065,n=Math.sin(g)*.065;m.bar([s*x,.068-n,z-c],[s*x,.068+n,z+c],.04,DARK)}
        }
      }
      // wire floor and front
      for(let i=0;i<=8;i++){const k=i/8*2-1;m.bar([k*.3,.32,-.5],[k*.38,.3,.55],.012,CHROME);
        m.bar([k*.3,.32,-.5],[k*.37,.66,-.68],.009,CHROME)}
      for(let i=0;i<=8;i++){const u=i/8;m.bar(L([-.3,.32,-.5],[-.38,.3,.55],u),L([.3,.32,-.5],[.38,.3,.55],u),.01,CHROME)}
      for(const h of[.34,.67,1])m.bar(L([-.3,.32,-.5],[-.37,.66,-.68],h),L([.3,.32,-.5],[.37,.66,-.68],h),h===1?.035:.009,CHROME);
      m.box(0,.65,-.695,.5,.075,.025,RED); // front plate
      // low rear gate (hop in here)
      m.bar([-.38,.375,.56],[.38,.375,.56],.03,CHROME);
      for(let i=1;i<10;i++){const x=-.38+i*.076;m.bar([x,.3,.55],[x,.375,.56],.009,CHROME)}
      // handle with red grip
      m.bar([-.44,.64,.65],[.44,.64,.65],.03,CHROME);m.bar([-.32,.64,.65],[.32,.64,.65],.055,RED);
      for(const s of[-1,1]){m.bar([s*.4,.64,.65],[s*.44,.62,.56],.03,CHROME);m.box(s*.445,.64,.65,.03,.06,.06,RED)}
    }},
  box:{name:'Box',hx:.24,hz:.24,h:.44,col:[[0,.22,0,.24,.22,.24]],
    draw(m){m.box(0,.22,0,.48,.44,.48,CARD);m.box(0,.442,0,.09,.006,.48,[.55,.45,.28])}},
  chair:{name:'Chair',hx:.23,hz:.23,h:.86,col:[[0,.22,0,.23,.22,.23],[0,.65,.2,.23,.21,.03]],
    draw(m){for(const x of[-.19,.19]){for(const z of[-.19,.19])m.box(x,.21,z,.035,.42,.035,STEEL);m.box(x,.64,.2,.035,.44,.035,STEEL)}
      m.box(0,.43,0,.46,.035,.46,WOOD);m.box(0,.72,.2,.44,.2,.03,WOOD)}},
  barrel:{name:'Barrel',hx:.27,hz:.27,h:.74,col:[[0,.37,0,.26,.37,.26]],
    draw(m){m.cyl(0,.185,0,.24,.37,RUST,16,.28);m.cyl(0,.555,0,.28,.37,RUST,16,.24);for(const y of[.1,.37,.64])m.cyl(0,y,0,y===.37?.287:.265,.035,DARK,16)}},
  trash:{name:'Trash Can',hx:.24,hz:.24,h:.68,col:[[0,.34,0,.23,.34,.23]],
    draw(m){m.cyl(0,.31,0,.19,.62,[.2,.24,.23],12,.23);m.cyl(0,.645,0,.25,.05,[.3,.33,.33],12);m.box(0,.69,0,.12,.035,.03,DARK)}},
};
const ORDER=['cart','box','chair','barrel','trash'];

// ---------- state ----------
const S={rig:[0,0,0],vel:[0,0,0],hist:[],objs:[],started:false,
  hands:[0,1].map(()=>({p:null,anchor:null,touch:false,n:[0,1,0],prevTrig:false,prevB:false,draw:[0,-9,0],aim:[0,0,-1],rot:null})),
  menu:{open:false,pos:[0,0,0],right:[1,0,0],n:[0,0,1],hover:-1},
  step:0,yaw:0,turnReady:true,moved:0,cartDist:0,head:[0,EYE,-1.2],fwd:[0,0,-1],tut:null};
let sfx=()=>{}, haptic=()=>{}, rainVolume=()=>{};

// ---------- collision ----------
const I3=()=>[[1,0,0],[0,1,0],[0,0,1]];
const rot=(R,v)=>[0,1,2].map(i=>R[0][i]*v[0]+R[1][i]*v[1]+R[2][i]*v[2]);
const inv=(R,v)=>[dot(R[0],v),dot(R[1],v),dot(R[2],v)];
const yawM=a=>[[Math.cos(a),0,-Math.sin(a)],[0,1,0],[Math.sin(a),0,Math.cos(a)]];
const yawOf=R=>Math.atan2(R[2][0]-R[0][2],R[0][0]+R[2][2]);
function ortho(R){const x=norm(R[0]),y=norm(sub(R[1],mul(x,dot(x,R[1]))));return[x,y,cross(x,y)]}
function ori(o){o.R=o.R||I3();o.w=o.w||[0,0,0];return o}
const toLocal=(o,p)=>inv(o.R,sub(p,o.p)), toWorld=(o,q)=>add(o.p,rot(o.R,q));
function solids(){
  const list=STATIC.map(b=>({b,o:null}));
  list.push({ramp:true,o:null});
  for(const o of S.objs){
    if(S.hands.some(h=>h.held===o))continue;
    ori(o);
    for(const c of PROPS[o.type].col)list.push({o,b:box(c[0]-c[3],c[1]-c[4],c[2]-c[5],c[0]+c[3],c[1]+c[4],c[2]+c[5])});
  }
  return list;
}
// push sphere (p,r) out of box; returns the surface normal or null. Mutates p.
function pushOut(p,r,b){
  const q=[0,1,2].map(i=>clamp(p[i],b.min[i],b.max[i]));
  const d=sub(p,q),l=len(d);
  if(l>=r)return null;
  if(l>1e-6){const n=mul(d,1/l);for(let i=0;i<3;i++)p[i]=q[i]+n[i]*r;return n}
  let best=1e9,ax=0,s=1;
  for(let i=0;i<3;i++){const a=p[i]-b.min[i],c=b.max[i]-p[i];if(a<best){best=a;ax=i;s=-1}if(c<best){best=c;ax=i;s=1}}
  p[ax]=s>0?b.max[ax]+r:b.min[ax]-r;const n=[0,0,0];n[ax]=s;return n;
}
// the slope pushes straight up, so nobody creeps downhill while standing still
function pushRamp(p,r){
  if(p[2]<=Z2||p[2]>=ZB)return null;
  const ny=1/Math.hypot(1,K),gy=groundY(p[2]),d=(p[1]-gy)*ny;
  if(d>=r||d<-.6)return null;
  p[1]=gy+r/ny;return[0,ny,K*ny];
}
function hitTest(p,r,s){
  if(s.ramp)return pushRamp(p,r);
  if(!s.o)return pushOut(p,r,s.b);
  const q=toLocal(s.o,p),n=pushOut(q,r,s.b);if(!n)return null;
  const w=toWorld(s.o,q);for(let i=0;i<3;i++)p[i]=w[i];
  return rot(s.o.R,n);
}
function sweep(from,to,list){
  const d=sub(to,from),steps=Math.max(1,Math.ceil(len(d)/(HAND_R*0.5)));
  const p=[...from];
  for(let i=1;i<=steps;i++){
    for(let k=0;k<3;k++)p[k]+=d[k]/steps;
    let hit=null;
    for(const s of list){const n=hitTest(p,HAND_R,s);if(n)hit={n,o:s.o}}
    if(hit)return{p,hit};
  }
  return{p,hit:null};
}
function bodyResolve(headLocal,list){
  let grounded=false;
  for(let it=0;it<3;it++)for(const[dy,r]of[[0,.15],[-.4,.2]]){
    const c=add(add(headLocal,S.rig),[0,dy,0]);
    for(const s of list){
      const before=[...c],n=hitTest(c,r,s);
      if(!n)continue;
      for(let i=0;i<3;i++)S.rig[i]+=c[i]-before[i];
      if(n[1]>.7)grounded=true;
      const vn=dot(S.vel,n);if(vn<0)S.vel=sub(S.vel,mul(n,vn));
    }
  }
  return grounded;
}

// hard limit so no push or physical step can ever leave the room
function keepInside(headLocal){
  const h=add(headLocal,S.rig),x=clamp(h[0],X0+.15,X1-.15),y=Math.min(h[1],H-.15);
  let z=clamp(h[2],Z0+.15,Z3-.15);
  if(x>XL-.15&&z>Z1-.15)z=Z1-.15;
  S.rig=add(S.rig,[x-h[0],y-h[1],z-h[2]]);
}

// ---------- props ----------
const half=o=>{const d=PROPS[o.type];return[d.hx,d.h/2,d.hz]};
const com=o=>add(o.p,mul(o.R[1],PROPS[o.type].h/2));
const setCom=(o,c)=>{o.p=sub(c,mul(o.R[1],PROPS[o.type].h/2))};
function aabb(o){
  ori(o);const h=half(o),c=com(o),e=[0,1,2].map(i=>Math.abs(o.R[0][i])*h[0]+Math.abs(o.R[1][i])*h[1]+Math.abs(o.R[2][i])*h[2]);
  return box(c[0]-e[0],c[1]-e[1],c[2]-e[2],c[0]+e[0],c[1]+e[1],c[2]+e[2]);
}
const overlap=(a,b)=>[0,1,2].every(i=>a.min[i]<b.max[i]-1e-4&&a.max[i]>b.min[i]+1e-4);
const SOLID=STATIC.filter(b=>b.max[1]>0); // floors are handled by groundY
// sample points on each shape, relative to its centre; round things get circles so they roll
const POINTS={};
function points(type){
  if(POINTS[type])return POINTS[type];
  const d=PROPS[type],h=d.h/2,out=[];
  if(type==='barrel'||type==='trash'){
    for(const y of[-h,0,h]){const r=y===0&&type==='barrel'?d.hx+.012:d.hx-.015;for(let i=0;i<24;i++){const a=i*Math.PI/12;out.push([Math.cos(a)*r,y,Math.sin(a)*r])}}
    out.push([0,h,0],[0,-h,0]);
  }else for(const x of[-d.hx,0,d.hx])for(const y of[-h,0,h])for(const z of[-d.hz,0,d.hz])if(x||y||z)out.push([x,y,z]);
  return POINTS[type]=out;
}
// every penetration of object o: {x:point, n:normal, d:depth, q:other object}
function contacts(o){
  const list=[],c=com(o);
  const near=S.objs.filter(q=>q!==o&&len(sub(com(q),c))<1.8&&!(o.type==='cart'));
  for(const a of points(o.type)){
    const x=add(c,rot(o.R,a)),gy=groundY(x[2]);
    if(x[1]<gy){const up=x[2]>Z2&&x[2]<ZB?norm([0,1,K]):[0,1,0];list.push({x,n:up,d:(gy-x[1])*up[1]})}
    for(const b of SOLID){const p=[...x],n=pushOut(p,.001,b);if(n)list.push({x,n,d:len(sub(p,x))})}
    for(const q of near){
      const l=inv(q.R,sub(x,com(q))),h=half(q);
      if(Math.abs(l[0])>=h[0]||Math.abs(l[1])>=h[1]||Math.abs(l[2])>=h[2])continue;
      let ax=0,best=1e9;for(let i=0;i<3;i++){const m=h[i]-Math.abs(l[i]);if(m<best){best=m;ax=i}}
      list.push({x,n:mul(q.R[ax],Math.sign(l[ax])||1),d:best,q});
    }
  }
  return list;
}
const inertia=o=>{const h=half(o);return(h[0]*h[0]+h[1]*h[1]+h[2]*h[2])/3*1.3};
const wake=o=>{o.asleep=0};
function spin(R,w,dt){
  const a=len(w)*dt;if(a<1e-6)return R;
  const k=norm(w),c=Math.cos(a),s=Math.sin(a);
  return ortho(R.map(v=>add(add(mul(v,c),mul(cross(k,v),s)),mul(k,dot(k,v)*(1-c)))));
}
// push an object out of whatever it is in (positions only)
function depenetrate(o,list){
  let c=com(o);const done=[];
  for(const k of[...list].sort((a,b)=>b.d-a.d)){
    const rest=k.d-done.reduce((m,p)=>Math.max(m,p.d*dot(p.n,k.n)),0);
    if(rest>.001){const share=k.q&&k.q.type!=='cart'?.5:1;c=add(c,mul(k.n,rest*share*.8));done.push(k)}
  }
  setCom(o,c);
}
function stepBody(o,dt){
  if(o.asleep>.6)return;
  const I=inertia(o);
  o.v[1]-=GRAV*dt;
  o.R=spin(o.R,o.w,dt);const c=add(com(o),mul(o.v,dt));setCom(o,c);
  const list=contacts(o),cm=com(o);
  for(let it=0;it<3;it++)for(const k of list){
    const q=k.q,rv=sub(k.x,cm);
    let vp=add(o.v,cross(o.w,rv));
    const r2=q?sub(k.x,com(q)):null;
    if(q)vp=sub(vp,add(q.v,cross(q.w,r2)));
    const vn=dot(vp,k.n);if(vn>=0)continue;
    const share=q&&q.type!=='cart';
    const impulse=(dir,j)=>{
      o.v=add(o.v,mul(dir,j));o.w=add(o.w,mul(cross(rv,dir),j/I));
      if(share){q.v=sub(q.v,mul(dir,j*.7));q.w=sub(q.w,mul(cross(r2,dir),j*.7/inertia(q)));if(Math.abs(vn)>.3)wake(q)}
    };
    const rn=cross(rv,k.n),j=-(1+(vn<-1.2?.25:0))*vn/(1+dot(rn,rn)/I);
    impulse(k.n,j);
    const vt=sub(vp,mul(k.n,vn)),vl=len(vt);
    if(vl>1e-4){const t=mul(vt,-1/vl),rt=cross(rv,t);impulse(t,Math.min(vl/(1+dot(rt,rt)/I),j*.8))}
    if(it===0&&vn<-1.4)sfx('pat');
  }
  if(list.length){
    depenetrate(o,list);o.ground=true;
    const round=o.type==='barrel'||o.type==='trash';o.v=mul(o.v,Math.exp(-(round?.3:1.5)*dt));o.w=mul(o.w,Math.exp(-(round?.4:2.5)*dt));
    o.asleep=len(o.v)<.12&&len(o.w)<.5?(o.asleep||0)+dt:0;
    if(o.asleep>.6){o.v=[0,0,0];o.w=[0,0,0]}
  }else{o.ground=false;o.asleep=0}
  const sp=len(o.v);if(sp>7)o.v=mul(o.v,7/sp);
  const ws=len(o.w);if(ws>15)o.w=mul(o.w,15/ws);
}
// the cart rolls on casters: it stays level, can yaw, and keeps its momentum
const walls=o=>{const a=aabb(o);a.min[1]=Math.max(a.min[1],o.p[1]+.14);return SOLID.some(b=>overlap(a,b))};
function stepCart(o,dt){
  const ramp=o.ground&&o.p[2]>Z2&&o.p[2]<ZB;
  if(ramp)o.v[2]+=GRAV*K*.7*dt;
  if(o.ground){const f=Math.exp(-(ramp?.08:.6)*dt);o.v[0]*=f;o.v[2]*=f;if(!ramp&&Math.hypot(o.v[0],o.v[2])<.04)o.v[0]=o.v[2]=0}
  o.v[2]=clamp(o.v[2],-5,5);
  // settle upright after being carried around
  const yaw=yawOf(o.R),T=yawM(yaw),k=1-Math.exp(-7*dt),mid=com(o);
  o.R=ortho(o.R.map((v,i)=>add(v,mul(sub(T[i],v),k))));setCom(o,mid);
  if(Math.abs(o.w[1])>.01){
    const old=o.R,oc=com(o);o.R=spin(o.R,[0,o.w[1],0],dt);setCom(o,oc);
    if(walls(o)){o.R=old;setCom(o,oc);o.w[1]*=-.3}
  }
  o.w=[0,o.w[1]*Math.exp(-1.8*dt),0];
  o.v[1]-=GRAV*dt;o.p=[o.p[0],o.p[1]+o.v[1]*dt,o.p[2]];
  for(const i of[0,2]){
    const n=Math.max(1,Math.ceil(Math.abs(o.v[i]*dt)/.05));
    for(let j=0;j<n;j++){
      const old=[...o.p],was=walls(o);o.p[i]+=o.v[i]*dt/n;
      if(!was&&walls(o)){o.p=old;if(Math.abs(o.v[i])>.5){sfx('bump');if(inCart()===o)haptic(1,.6,50)}o.v[i]*=-.2;break}
    }
  }
  const gy=groundY(o.p[2]);
  if(o.p[1]<=gy+.001||(o.ground&&o.p[1]-gy<.08&&o.v[1]<=0)){o.p[1]=gy;o.v[1]=0;o.ground=true}else o.ground=false;
  if(walls(o)){ // turned or dropped into a wall: nudge back into the room
    const c=com(o);for(const b of SOLID)if(overlap(aabb(o),b)){const d=sub(c,mul(add(b.min,b.max),.5)),a=aabb(o);
      const push=[0,2].map(i=>({i,v:d[i]>0?b.max[i]-a.min[i]:b.min[i]-a.max[i]})).sort((x,y)=>Math.abs(x.v)-Math.abs(y.v))[0];
      o.p[push.i]+=push.v}
  }
}
// shove an object at world point x with velocity change dv
function shove(o,x,dv){
  wake(o);o.pushed=true;
  const rv=sub(x,com(o));
  if(o.type==='cart'){
    o.v[0]=clamp(dv[0],-3.5,3.5);o.v[2]=clamp(dv[2],-3.5,3.5);
    o.w[1]=clamp((rv[2]*dv[0]-rv[0]*dv[2])*1.6,-2.5,2.5);
  }else{
    o.v=add(o.v,mul(dv,.7));o.w=add(o.w,mul(cross(rv,dv),.35/inertia(o)));
  }
}
const nearest=(o,p)=>{ori(o);const h=half(o),c=com(o),l=inv(o.R,sub(p,c));return add(c,rot(o.R,l.map((v,i)=>clamp(v,-h[i],h[i]))))};
// a held object follows the hand, position and rotation
function carry(o,h,target,rotH,dt){
  const before=com(o),Rb=o.R;
  o.R=ortho(h.rel.map(v=>rot(rotH,v)));setCom(o,add(target,rot(rotH,h.off)));
  for(let i=0;i<3;i++){const l=contacts(o).filter(k=>!k.q);if(!l.length)break;depenetrate(o,l)}
  let v=mul(sub(com(o),before),1/dt),w=mul(add(add(cross(Rb[0],o.R[0]),cross(Rb[1],o.R[1])),cross(Rb[2],o.R[2])),.5/dt);
  const sp=len(v);if(sp>5)v=mul(v,5/sp);
  o.v=add(mul(o.v,.5),mul(v,.5));o.w=add(mul(o.w,.5),mul(w,.5));o.ground=false;wake(o);
  if(o.type==='cart')o.pushed=true;
}
function free(type,p){const a=aabb({type,p});
  return !SOLID.some(b=>overlap(a,b))&&!S.objs.some(q=>overlap(a,aabb(q)))}
function spawn(type){
  if(type==='cart')S.objs=S.objs.filter(o=>o.type!=='cart');
  if(S.objs.length>=10)S.objs.splice(S.objs.findIndex(o=>o.type!=='cart'),1);
  const f=norm([S.fwd[0],0,S.fwd[2]]),d=PROPS[type];
  const want=add(S.head,mul(f,0.55+d.hz));
  let best=null,bd=1e9;
  for(let x=X0+.1;x<X1;x+=.12)for(let z=Z0+.1;z<Z3;z+=.12){
    const reach=Math.hypot(x-want[0],z-want[2]);if(reach>=bd)continue;
    if(Math.abs(x-S.head[0])<d.hx+.22&&Math.abs(z-S.head[2])<d.hz+.22)continue;
    // rest on the highest ground under the footprint
    const p=[x,groundY(z-d.hz)+.02,z];
    if(free(type,p)){bd=reach;best=p}
  }
  if(!best)return false;
  S.objs.push(ori({type,p:best,v:[0,0,0]}));sfx('spawn');return true;
}

// ---------- menu ----------
const MW=.6,MH=.62;
const rowY=i=>MH/2-.15-i*.095;
function openMenu(){
  const f=norm([S.fwd[0],0,S.fwd[2]]),m=S.menu;
  m.open=true;m.pos=sub(add(add(S.head,mul(f,.75)),[0,-.08,0]),S.rig); // kept relative to rig
  m.n=mul(f,-1);m.right=cross([0,1,0],m.n);sfx('click');
}
function menuRay(origin,dir){
  const m=S.menu,c=add(m.pos,S.rig),den=dot(dir,m.n);
  if(den>-.05)return-1;
  const t=dot(sub(c,origin),m.n)/den;if(t<0)return-1;
  const q=sub(add(origin,mul(dir,t)),c),x=dot(q,m.right),y=q[1];
  if(Math.abs(x)>MW/2)return-1;
  for(let i=0;i<5;i++)if(Math.abs(y-rowY(i))<.045)return i;
  return-1;
}

// ---------- tutorial ----------
const STEPS=[
  ['MOVE LIKE A GORILLA','Plant a hand on the floor or a wall','and push your body with your arm.','Right stick: snap turn.'],
  ['OPEN THE ITEM MENU','Press the B button','on your right controller.'],
  ['SPAWN A SHOPPING CART','Point your right hand at','Shopping Cart and pull the trigger.'],
  ['PUSH THE CART','Shove it with your hands, or hold','GRIP to grab it. Take it to the ramp','at the end of the hallway.'],
  ['GET INSIDE THE CART','Hop in over the low end','with the red handle.'],
  ['RIDE DOWN','Roll down the ramp. Seated, shove','off a wall or the floor to get going.'],
  ['TUTORIAL COMPLETE','GRIP grabs any item.','Press B to spawn more.'],
];
function inCart(){
  const c=S.objs.find(o=>o.type==='cart');if(!c)return null;
  const[dx,,dz]=toLocal(ori(c),S.head),feet=S.head[1]-.6-c.p[1];
  return Math.abs(dx)<.4&&Math.abs(dz)<.56&&feet>.2&&feet<.9?c:null;
}
function tutorial(){
  const has=S.objs.some(o=>o.type==='cart'),old=S.step;
  if(S.step===0&&(S.moved>1||S.menu.open||has))S.step=1;
  if(S.step===1&&(S.menu.open||has))S.step=2;
  if(S.step===2&&has)S.step=3;
  if(S.step===3&&(S.cartDist>.6||inCart()))S.step=4;
  if(S.step===4&&inCart())S.step=5;
  if(S.step===5&&inCart()&&S.head[2]>Z2+6)S.step=6;
  if(S.step>=3&&S.step<6&&!has)S.step=2;
  if(S.step!==old)sfx('step');
}

// ---------- simulation ----------
// input: {head:[local], fwd:[dir], hands:[{pos,aim,rot,trigger,b}|null, ...]}  hands[1] = right
function update(dt,input){
  if(!S.started){S.rig=[-input.head[0],EYE-input.head[1],-1.2-input.head[2]];S.started=true}
  S.fwd=input.fwd;
  S.head=add(input.head,S.rig);
  const startRig=[...S.rig];
  const riding=inCart();
  if(riding)for(const h of S.hands)if(h.held===riding)h.held=null;
  const right=input.hands[1];

  // menu + buttons
  S.menu.hover=-1;
  if(right){
    const h=S.hands[1];
    if(right.b&&!h.prevB){if(S.menu.open){S.menu.open=false;sfx('click')}else openMenu()}
    if(S.menu.open){
      const i=menuRay(add(right.pos,S.rig),right.aim);S.menu.hover=i;
      if(right.trigger&&!h.prevTrig&&i>=0){if(spawn(ORDER[i])){S.menu.open=false;haptic(1,.5,60)}}
    }
    h.prevB=right.b;h.prevTrig=right.trigger;
  }

  // arm locomotion
  let list=solids();
  const handList=()=>list.filter(s=>!(s.o&&s.o.type==='cart'&&s.o!==riding)); // a loose cart gives way, it is not a handhold
  const yawR=norm([-input.fwd[2],0,input.fwd[0]]);
  const pushes=[];
  for(let i=0;i<2;i++){
    const h=S.hands[i],c=input.hands[i];
    if(!c){h.held=null;h.p=null;h.touch=false;h.draw=[0,-9,0];continue}
    const shoulder=add(input.head,add(mul(yawR,i?.18:-.18),[0,-.2,0]));
    const target=add(add(shoulder,mul(sub(c.pos,shoulder),ARM)),S.rig);
    h.aim=c.aim;h.rot=c.rot;h.shoulder=add(shoulder,S.rig);
    const hv=h.last?mul(sub(c.pos,h.last),1/dt):[0,0,0];h.last=[...c.pos];
    // grab with the grip button
    if(c.grip&&!h.prevGrip){
      let best=null,bd=.14;
      for(const o of S.objs){
        if(o===riding)continue;
        const d=len(sub(target,nearest(o,target)));
        if(d<bd){bd=d;best=o}
      }
      if(best){
        for(const g of S.hands)if(g.held===best)g.held=null;
        h.held=best;h.off=inv(c.rot,sub(com(best),target));h.rel=best.R.map(v=>inv(c.rot,v));h.obj=null;
        haptic(i,.6,40);sfx('pat');list=solids();
      }
    }
    h.prevGrip=!!c.grip;
    if(h.held&&(!c.grip||!S.objs.includes(h.held))){h.held=null;list=solids()}
    if(h.held){carry(h.held,h,target,c.rot,dt);h.p=[...target];h.draw=target;h.touch=false;continue}
    // hands push the cart and loose things
    for(const o of S.objs){
      if(o===riding||S.hands.some(g=>g.held===o))continue;
      const q=nearest(o,target),touching=len(sub(target,q))<HAND_R+.05;
      if(touching&&Math.hypot(hv[0],hv[1],hv[2])>.2&&dot(hv,sub(com(o),target))>0){
        if(!(h.shoving===o)){haptic(i,.4,30);sfx('pat')}
        h.shoving=o;
        shove(o,target,o.type==='cart'?mul(hv,1.5):mul(hv,h.fresh===o?.15:1));h.fresh=o;
      }else if(!touching&&h.shoving===o){h.shoving=null;h.fresh=null}
    }
    if(h.touch&&h.obj){ // contact rides with the object it is on
      if(S.objs.includes(h.obj)&&h.touchLocal)h.p=toWorld(h.obj,h.touchLocal);else h.touch=false;
    }
    if(!h.p||len(sub(h.p,target))>.9){h.p=[...target];h.touch=false}
    const was=h.touch;let res;
    if(was&&dot(sub(target,h.p),h.n)<0.002&&len(sub(h.p,target))<.6)res={p:h.p,hit:{n:h.n,o:h.obj}};
    else res=sweep(h.p,target,handList());
    h.touch=!!res.hit;h.p=res.p;h.draw=res.p;
    if(res.hit){
      const o=res.hit.o;h.n=res.hit.n;h.obj=o;if(o)h.touchLocal=toLocal(o,res.p);
      pushes.push(sub(res.p,target));
      const speed=c.lastPos?len(sub(c.pos,c.lastPos))/dt:0;
      if(!was){
        if(speed>.4){sfx('pat');haptic(i,.4,25)}
      }
    }
  }
  for(const o of S.objs){
    if(o.type!=='cart'||o===riding)continue;
    const chest=add(S.head,[0,-.3,0]),q=nearest(o,chest),d=sub(q,chest);
    const step=mul(sub(S.rig,startRig),1/dt),vx=step[0]+S.vel[0],vz=step[2]+S.vel[2];
    if(len(d)<.3&&vx*(o.p[0]-chest[0])+vz*(o.p[2]-chest[2])>.05){o.v[0]=clamp(vx*1.2,-3,3);o.v[2]=clamp(vz*1.2,-3,3);o.pushed=true}
  }
  const seatCart=riding;
  if(seatCart&&pushes.length&&S.hands.some(h=>h.touch&&!h.obj)){
    const d=mul(pushes.reduce(add,[0,0,0]),1/pushes.length/dt);
    if(Math.hypot(d[0],d[2])>.4){seatCart.v[0]=clamp(d[0],-3,3);seatCart.v[2]=clamp(d[2],-3,3)}
    pushes.length=0;
  }
  if(pushes.length){
    const d=pushes.reduce(add,[0,0,0]);
    const push=mul(d,1/pushes.length),n=Math.max(1,Math.ceil(len(push)/.05));
    for(let k=0;k<n;k++){S.rig=add(S.rig,mul(push,1/n));bodyResolve(input.head,list)}
    S.vel=[0,0,0];
  }else{
    S.vel[1]-=GRAV*dt;
    const sp=len(S.vel);if(sp>MAXSPD)S.vel=mul(S.vel,MAXSPD/sp);
    // sub-step so a fast fall cannot pass through anything
    const n=Math.max(1,Math.ceil(len(S.vel)*dt/.05));
    for(let k=0;k<n;k++){S.rig=add(S.rig,mul(S.vel,dt/n));bodyResolve(input.head,list)}
  }
  // probe slightly below the feet so resting contact still counts
  const probe=[...S.rig];probe[1]-=.02;const kept=S.rig,keptV=S.vel;
  S.rig=probe;const grounded=bodyResolve(input.head,list);S.rig=kept;S.vel=keptV;
  bodyResolve(input.head,list);
  keepInside(input.head);
  S.grounded=grounded;

  // launch velocity comes from the last few frames of arm-driven movement
  if(pushes.length){
    S.hist.push({d:sub(S.rig,startRig),dt});if(S.hist.length>12)S.hist.shift();
    S.wasPush=true;
  }else{
    if(S.wasPush&&S.hist.length){
      // fastest 3-frame stretch of the last push, so easing off at the end does not kill a jump
      let v=[0,0,0];
      for(let i=0;i<S.hist.length;i++){
        const w=S.hist.slice(i,i+3),t=w.reduce((a,q)=>a+q.dt,0),u=mul(w.reduce((a,q)=>add(a,q.d),[0,0,0]),1/Math.max(t,3*dt));
        if(len(u)>len(v))v=u;
      }
      if(len(v)>.4){S.vel=mul(v,JUMP);const sp=len(S.vel);if(sp>MAXSPD)S.vel=mul(S.vel,MAXSPD/sp)}
    }
    S.hist=[];S.wasPush=false;
    if(grounded){S.vel[0]*=Math.exp(-18*dt);S.vel[2]*=Math.exp(-18*dt);if(Math.hypot(S.vel[0],S.vel[2])<.15)S.vel[0]=S.vel[2]=0}
  }
  S.moved+=Math.hypot(S.rig[0]-startRig[0],S.rig[2]-startRig[2]);

  for(const o of[...S.objs]){
    ori(o);
    if(S.hands.some(h=>h.held===o))continue;
    const before=[...o.p],yaw=yawOf(o.R);
    if(o.type==='cart'){
      stepCart(o,dt);
      const d=sub(o.p,before),dist=Math.hypot(d[0],d[2]);
      if(o.pushed)S.cartDist+=dist;
      if(dist/dt>.4&&o.ground)sfx('roll');
      if(o===riding){ // carry the rider, including when the cart turns (the view itself never turns)
        const head=add(input.head,S.rig),off=sub(head,before),turned=rot(yawM(yawOf(o.R)-yaw),off);
        const move=sub(add(o.p,turned),head);
        S.rig=add(S.rig,move);S.vel=[0,Math.max(S.vel[1],-1),0];
        for(const h of S.hands)if(h.p&&!(h.touch&&h.obj))h.p=add(h.p,move);
      }
    }else{
      for(let k=0;k<5;k++)stepBody(o,dt/5);
      if(o.p[1]<-DROP-4||o.p.some(v=>!isFinite(v)))S.objs.splice(S.objs.indexOf(o),1);
    }
  }
  S.head=add(input.head,S.rig);
  if(S.head[1]<-DROP-3){S.started=false;S.vel=[0,0,0]} // safety respawn
  tutorial();
}

// ---------- static scenery ----------
function buildRoom(){
  const m=Mesh();
  const WALL=[.30,.33,.30],LOW=[.19,.26,.24],FLOOR=[.20,.18,.16],TRIM=[.14,.11,.08];
  for(let x=X0;x<X1-.01;x+=.5)for(let z=Z0;z<Z2-.01;z+=.4){
    const xe=Math.min(x+.5,X1),ze=Math.min(z+.4,Z2);
    if(z>=Z1-.01&&x>=XL-.01)continue;
    const k=((Math.round(x*2)+Math.round(z*2.5))&1)?1:.72;
    m.box((x+xe)/2,-.02,(z+ze)/2,xe-x-.008,.04,ze-z-.008,mul(FLOOR,k));
  }
  STATIC.forEach((b,i)=>{
    if(i<2||i===7||b.max[1]<=0)return;
    const s=sub(b.max,b.min),c=mul(add(b.min,b.max),.5);
    m.box(c[0],c[1],c[2],s[0],s[1],s[2],i===2?[.16,.17,.17]:WALL);
  });
  // two tone paint and skirting along each inner wall: [x, z, length, alongX]
  for(const[x,z,l,ax]of[[0,Z0,X1-X0,1],[X0,(Z0+Z2)/2,Z2-Z0,0],[X1,(Z0+Z1)/2,Z1-Z0,0],[(XL+X1)/2,Z1,X1-XL,1],[XL,(Z1+Z2)/2,Z2-Z1,0]]){
    const inX=ax?0:(x>X0+.1?-1:1), inZ=ax?(z<-1?1:-1):0;
    const band=(y,h,d,col)=>{
      if(ax&&z===Z0&&y+h/2>WIN.y0){return}
      m.box(x+inX*d/2,y,z+inZ*d/2,ax?l:d,h,ax?d:l,col)};
    band(.45,.9,.008,LOW);band(.05,.1,.03,TRIM);band(.9,.04,.02,TRIM);
  }
  // ramp planks and lower landing
  const up=norm([0,1,K]);
  for(let z=Z2,j=0;z<Z3-.01;z+=.5,j++){
    const e=Math.min(z+.49,Z3),a=groundY(z),b=groundY(e),col=mul(FLOOR,j&1?1:.7);
    m.tri([[X0,a,z],[XL,a,z],[XL,b,e],[X0,a,z],[XL,b,e],[X0,b,e]],z<ZB?up:[0,1,0],col);
  }
  // window frame
  const wx=(WIN.x0+WIN.x1)/2,wy=(WIN.y0+WIN.y1)/2,ww=WIN.x1-WIN.x0,wh=WIN.y1-WIN.y0;
  for(const y of[WIN.y0,wy,WIN.y1])m.box(wx,y,Z0-.06,ww,.05,.06,TRIM);
  for(const x of[WIN.x0,wx,WIN.x1])m.box(x,wy,Z0-.06,.05,wh,.06,TRIM);
  m.box(wx,WIN.y0-.02,Z0+.04,ww+.16,.05,.12,TRIM);
  // chalkboard, clock, lockers, scattered paper, ceiling beams
  m.box(X0+.02,1.45,-1.4,.03,.95,1.9,[.05,.1,.08]);
  for(const[y,z,l]of[[1.7,-1.7,.7],[1.55,-1.2,.9],[1.3,-1.5,.5]])m.box(X0+.04,y,z,.004,.012,l,[.35,.37,.36]);
  m.box(X0+.06,.94,-1.4,.1,.035,1.9,TRIM);
  m.box(X1-.03,1.95,-1.5,.05,.36,.36,TRIM);m.box(X1-.06,1.95,-1.5,.01,.29,.29,[.45,.44,.38]);
  m.box(X1-.07,2.0,-1.5,.006,.11,.018,DARK);m.box(X1-.07,1.95,-1.45,.006,.018,.1,DARK);
  for(let i=0;i<5;i++){
    const x=X0+.3+i*.42,z=Z3-.14;
    m.box(x,.95-DROP,z,.4,1.9,.28,[.16,.22,.28]);
    for(let k=0;k<4;k++)m.box(x,1.65-DROP-k*.05,z-.143,.22,.012,.006,DARK);
    m.box(x+.13,1.05-DROP,z-.15,.03,.1,.02,STEEL);
  }
  let r=7;const rnd=()=>(r=(r*16807)%2147483647)/2147483647;
  for(let i=0;i<55;i++){
    const x=X0+.2+rnd()*7.6,z=Z0+.2+rnd()*(x<XL-.2?8:4.6);
    m.box(x,.003+rnd()*.003,z,.08+rnd()*.14,.002,.06+rnd()*.18,[.33,.32,.27]);
  }
  for(const x of[-2,.6,2.6])m.box(x,H-.07,-2.5,.18,.14,5,TRIM);
  return m;
}

// ---------- rendering ----------
let gl,prog={},room,propMesh={},handMesh,armMesh,torsoMesh,outside,dynBuf,rainBuf,quadBuf,hudTex,menuTex,hudKey='',menuKey='';
const COMMON=`#version 300 es
precision highp float;`;
function shader(vs,fs){
  const p=gl.createProgram();
  for(const[t,s]of[[gl.VERTEX_SHADER,vs],[gl.FRAGMENT_SHADER,fs]]){
    const h=gl.createShader(t);gl.shaderSource(h,COMMON+s);gl.compileShader(h);
    if(!gl.getShaderParameter(h,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(h));
    gl.attachShader(p,h);
  }
  gl.linkProgram(p);
  const u={};for(const n of['vp','m','eye','t','tex'])u[n]=gl.getUniformLocation(p,n);
  return{p,u};
}
function vao(data,sizes,usage){
  const a=gl.createVertexArray(),b=gl.createBuffer(),stride=sizes.reduce((x,y)=>x+y)*4;
  gl.bindVertexArray(a);gl.bindBuffer(gl.ARRAY_BUFFER,b);
  gl.bufferData(gl.ARRAY_BUFFER,data instanceof Float32Array?data:new Float32Array(data),usage||gl.STATIC_DRAW);
  let off=0;sizes.forEach((s,i)=>{gl.enableVertexAttribArray(i);gl.vertexAttribPointer(i,s,gl.FLOAT,false,stride,off);off+=s*4});
  gl.bindVertexArray(null);
  return{a,b,n:data.length/(stride/4)};
}
const meshVao=m=>vao(m.v,[3,3,3]);
function initGL(context){
  gl=context;
  prog.lit=shader(`
layout(location=0)in vec3 p;layout(location=1)in vec3 n;layout(location=2)in vec3 c;
uniform mat4 vp,m;out vec3 wp,wn,col,lp;
void main(){vec4 w=m*vec4(p,1.);wp=w.xyz;lp=p;wn=mat3(m)*n;col=c;gl_Position=vp*w;}`,`
in vec3 wp,wn,col,lp;uniform vec3 eye;uniform float t;out vec4 o;
float h(vec3 p){return fract(sin(dot(p,vec3(12.9898,78.233,37.719)))*43758.5453);}
float noise(vec3 p){vec3 i=floor(p),f=fract(p);f=f*f*(3.-2.*f);
 return mix(mix(mix(h(i),h(i+vec3(1,0,0)),f.x),mix(h(i+vec3(0,1,0)),h(i+vec3(1,1,0)),f.x),f.y),
            mix(mix(h(i+vec3(0,0,1)),h(i+vec3(1,0,1)),f.x),mix(h(i+vec3(0,1,1)),h(i+vec3(1,1,1)),f.x),f.y),f.z);}
void main(){
 vec3 n=normalize(wn);
 float grime=.68+.4*noise(lp*3.1)+.22*noise(lp*13.)-.12*noise(wp*1.3);
 vec3 L=vec3(-1.3,1.7,-4.7)-wp;float d=length(L);L/=d;
 float diff=max(dot(n,L),0.)*.8+.2;
 vec3 light=vec3(.052,.058,.078)+vec3(.34,.50,.95)*diff*2.3/(1.+.2*d*d);
 vec3 c=col*grime*light*1.7;
 c=mix(c,vec3(.006,.008,.015),clamp((length(wp-eye)-1.5)*.09,0.,.6));
 o=vec4(pow(c,vec3(.8)),1.);}`);
  prog.rain=shader(`
layout(location=0)in vec4 p;uniform mat4 vp;uniform float t;out float a;
void main(){float y=mod(p.y-t*(3.2+p.w),2.4)+.2;gl_Position=vp*vec4(p.x-y*.08,y+((gl_VertexID&1)==1?.13:0.),p.z,1.);a=(gl_VertexID&1)==1?.1:.55;}`,`
in float a;out vec4 o;void main(){o=vec4(.45,.58,.85,a);}`);
  prog.tex=shader(`
layout(location=0)in vec2 p;uniform mat4 vp,m;out vec2 uv;
void main(){uv=vec2(p.x+.5,.5-p.y);gl_Position=vp*m*vec4(p,0.,1.);}`,`
in vec2 uv;uniform sampler2D tex;out vec4 o;void main(){o=texture(tex,uv);}`);
  room=meshVao(buildRoom());
  for(const k of ORDER){const m=Mesh();PROPS[k].draw(m);propMesh[k]=meshVao(m)}
  const FUR=[.085,.08,.085],SKIN=[.2,.17,.17];
  const hand=Mesh().box(0,0,.02,.1,.07,.11,SKIN).box(0,.02,.04,.11,.055,.1,FUR);
  for(let i=0;i<4;i++)hand.box(-.036+i*.024,-.008,-.055,.021,.034,.06,SKIN);
  hand.box(0,0,.1,.085,.07,.07,FUR);handMesh=meshVao(hand);
  armMesh=meshVao(Mesh().cyl(0,.5,0,.065,1,FUR,8,.048));
  torsoMesh=meshVao(Mesh().box(0,-.36,.1,.36,.26,.22,FUR).box(0,-.36,-.015,.22,.19,.02,SKIN).box(0,-.53,.11,.28,.12,.2,FUR));
  // night outside the window
  outside=meshVao(Mesh().box((WIN.x0+WIN.x1)/2,1.5,Z0-1.1,4,3,.05,[.10,.16,.34]));
  const rain=[];
  for(let i=0;i<320;i++){
    const x=WIN.x0-.5+Math.random()*(WIN.x1-WIN.x0+1),y=Math.random()*2.4,z=Z0-.3-Math.random()*.7,s=Math.random();
    rain.push(x,y,z,s,x,y,z,s);
  }
  rainBuf=vao(rain,[4]);
  quadBuf=vao([-.5,-.5,.5,-.5,.5,.5,-.5,-.5,.5,.5,-.5,.5],[2]);
  hudTex=makeTex(1024,448);menuTex=makeTex(768,794);
}
function makeTex(w,h){
  const c=document.createElement('canvas');c.width=w;c.height=h;
  const t=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,t);
  gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE);
  gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE);
  return{c,g:c.getContext('2d'),t};
}
function upload(x){gl.bindTexture(gl.TEXTURE_2D,x.t);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,gl.RGBA,gl.UNSIGNED_BYTE,x.c);gl.generateMipmap(gl.TEXTURE_2D)}
function panel(g,w,h){
  g.clearRect(0,0,w,h);g.fillStyle='rgba(8,12,24,.9)';g.fillRect(0,0,w,h);
  g.strokeStyle='#40568a';g.lineWidth=6;g.strokeRect(3,3,w-6,h-6);g.textAlign='center';g.textBaseline='middle';
}
function paintUI(){
  if(hudKey!==''+S.step){
    hudKey=''+S.step;const{g}=hudTex,[title,...lines]=STEPS[S.step];
    panel(g,1024,448);g.fillStyle='#8fb0ff';g.font='bold 62px sans-serif';g.fillText(title,512,82);
    g.fillStyle='#d5dcee';g.font='46px sans-serif';lines.forEach((l,i)=>g.fillText(l,512,190+i*74));
    g.fillStyle='#66759c';g.font='32px sans-serif';if(S.step<6)g.fillText('Step '+(S.step+1)+' of 6',512,415);
    upload(hudTex);
  }
  const k=''+S.menu.hover;
  if(S.menu.open&&menuKey!==k){
    menuKey=k;const{g}=menuTex,s=768/MW;
    panel(g,768,794);g.fillStyle='#8fb0ff';g.font='bold 58px sans-serif';g.fillText('SPAWN ITEM',384,70);
    ORDER.forEach((t,i)=>{
      const y=(MH/2-rowY(i))*s;
      g.fillStyle=i===S.menu.hover?'#3d5da8':'#182444';g.fillRect(40,y-52,688,104);
      g.fillStyle='#e6ecff';g.font='52px sans-serif';g.fillText(PROPS[t].name,384,y);
    });
    upload(menuTex);
  }
}
function drawMesh(m,model){gl.uniformMatrix4fv(prog.lit.u.m,false,model);gl.bindVertexArray(m.a);gl.drawArrays(gl.TRIANGLES,0,m.n)}
function drawQuad(tex,pos,right,up,n,w,h){
  gl.uniformMatrix4fv(prog.tex.u.m,false,basis(mul(right,w),mul(up,h),n,pos));
  gl.bindTexture(gl.TEXTURE_2D,tex.t);gl.bindVertexArray(quadBuf.a);gl.drawArrays(gl.TRIANGLES,0,6);
}
function render(vp,eye,time){
  paintUI();
  gl.enable(gl.DEPTH_TEST);gl.disable(gl.BLEND);gl.disable(gl.CULL_FACE);
  let u=prog.lit.u;gl.useProgram(prog.lit.p);
  gl.uniformMatrix4fv(u.vp,false,vp);gl.uniform3fv(u.eye,eye);gl.uniform1f(u.t,time);
  drawMesh(room,IDENT);drawMesh(outside,IDENT);
  for(const o of S.objs){ori(o);drawMesh(propMesh[o.type],basis(o.R[0],o.R[1],o.R[2],o.p))}
  // gorilla body, arms and hands
  const f=norm([S.fwd[0],0,S.fwd[2]]),back=mul(f,-1),rt=cross([0,1,0],back);
  drawMesh(torsoMesh,basis(rt,[0,1,0],back,S.head));
  for(const h of S.hands){
    if(!h.p||!h.rot)continue;
    const wrist=add(h.draw,mul(h.rot[2],.1)),a=sub(wrist,h.shoulder),l=len(a)||1,y=norm(a);
    const x=norm(cross(y,Math.abs(y[1])>.9?[1,0,0]:[0,1,0])),z=cross(x,y);
    drawMesh(armMesh,basis(x,mul(y,l),z,h.shoulder));
    drawMesh(handMesh,basis(h.rot[0],h.rot[1],h.rot[2],h.draw));
  }
  gl.enable(gl.BLEND);gl.blendFunc(gl.SRC_ALPHA,gl.ONE_MINUS_SRC_ALPHA);
  gl.useProgram(prog.rain.p);gl.uniformMatrix4fv(prog.rain.u.vp,false,vp);gl.uniform1f(prog.rain.u.t,time%1000);
  gl.depthMask(false);gl.bindVertexArray(rainBuf.a);gl.drawArrays(gl.LINES,0,rainBuf.n);
  // UI on top so walls never hide it
  gl.disable(gl.DEPTH_TEST);gl.useProgram(prog.tex.p);gl.uniformMatrix4fv(prog.tex.u.vp,false,vp);gl.uniform1i(prog.tex.u.tex,0);
  if(S.tut&&!S.menu.open){
    const n=norm(sub(S.head,add(S.tut,S.rig))),r=norm(cross([0,1,0],n));
    drawQuad(hudTex,add(S.tut,S.rig),r,cross(n,r),n,.56,.245);
  }
  if(S.menu.open){
    const m=S.menu,c=add(m.pos,S.rig);drawQuad(menuTex,c,m.right,[0,1,0],m.n,MW,MH);
    const h=S.hands[1];
    if(h.p&&S.lastRight){ // aim beam
      const o=S.lastRight,den=dot(h.aim,m.n),t=den<-.05?Math.min(2,dot(sub(c,o),m.n)/den):.6;
      if(t>0){
        const pts=[];const e=add(o,mul(h.aim,t));
        for(const q of[o,e])pts.push(q[0],q[1],q[2],0,.7,.8,1,0,0);
        gl.useProgram(prog.lit.p);gl.uniformMatrix4fv(prog.lit.u.m,false,IDENT);
        if(!dynBuf)dynBuf=vao(pts,[3,3,3],gl.DYNAMIC_DRAW);
        gl.bindBuffer(gl.ARRAY_BUFFER,dynBuf.b);gl.bufferSubData(gl.ARRAY_BUFFER,0,new Float32Array(pts));
        gl.bindVertexArray(dynBuf.a);gl.drawArrays(gl.LINES,0,2);
        const s=Mesh().box(e[0],e[1],e[2],.014,.014,.014,[9,9,9]).v;
        const dot_=vao(s,[3,3,3]);gl.bindVertexArray(dot_.a);gl.drawArrays(gl.TRIANGLES,0,dot_.n);
        gl.deleteVertexArray(dot_.a);gl.deleteBuffer(dot_.b);
      }
    }
  }
  gl.depthMask(true);gl.bindVertexArray(null);
}
// tutorial panel drifts to sit just above the line of sight
function followHud(dt){
  const f=norm([S.fwd[0],0,S.fwd[2]]);
  const want=sub(add(add(S.head,mul(f,1.05)),[0,.22,0]),S.rig);
  if(!S.tut)S.tut=want;else S.tut=add(S.tut,mul(sub(want,S.tut),1-Math.exp(-3*dt)));
}

// ---------- audio (all synthesised) ----------
function startAudio(){
  const ac=new(window.AudioContext||window.webkitAudioContext)();ac.resume();
  const n=ac.createBuffer(1,ac.sampleRate*3,ac.sampleRate),d=n.getChannelData(0);
  for(let i=0,l=0;i<d.length;i++){const w=Math.random()*2-1;l=l*.86+w*.14;d[i]=l+(Math.random()<.0006?w*.7:0)}
  const noise=(type,freq,vol,dur)=>{
    const s=ac.createBufferSource(),f=ac.createBiquadFilter(),g=ac.createGain();
    s.buffer=n;f.type=type;f.frequency.value=freq;g.gain.value=vol;s.connect(f).connect(g).connect(ac.destination);
    if(dur){g.gain.setValueAtTime(vol,ac.currentTime);g.gain.exponentialRampToValueAtTime(.001,ac.currentTime+dur);s.start(0,Math.random()*2,dur)}
    else{s.loop=true;s.start()}
  };
  // rain: hiss on the glass, separate droplets, and a low rumble
  const rg=ac.createGain();rg.gain.value=.8;rg.connect(ac.destination);
  const loop=(buf,type,freq,vol)=>{
    const s=ac.createBufferSource(),f=ac.createBiquadFilter(),g=ac.createGain();
    s.buffer=buf;s.loop=true;f.type=type;f.frequency.value=freq;g.gain.value=vol;s.connect(f).connect(g).connect(rg);s.start();
  };
  const hiss=ac.createBuffer(1,ac.sampleRate*4,ac.sampleRate),drops=ac.createBuffer(1,ac.sampleRate*5,ac.sampleRate);
  const hd=hiss.getChannelData(0);for(let i=0;i<hd.length;i++)hd[i]=Math.random()*2-1;
  const dd=drops.getChannelData(0);
  for(let k=0;k<700;k++){
    const at=Math.random()*(dd.length-600)|0,fq=900+Math.random()*2600,v=.15+Math.random()**3*.8;
    for(let i=0;i<600;i++)dd[at+i]+=Math.sin(6.2832*fq*i/ac.sampleRate)*Math.exp(-i/90)*v;
  }
  loop(hiss,'bandpass',2500,.13);loop(drops,'highpass',600,.45);loop(n,'lowpass',500,.3);
  rainVolume=d=>rg.gain.setTargetAtTime(clamp(1.25-d*.07,.4,1.1),ac.currentTime,.3);
  let lastRoll=0;
  sfx=k=>{
    if(k==='pat')noise('lowpass',350,.7,.09);
    else if(k==='bump')noise('bandpass',900,.8,.2);
    else if(k==='spawn')noise('lowpass',500,.9,.3);
    else if(k==='roll'){if(ac.currentTime-lastRoll>.11){lastRoll=ac.currentTime;noise('bandpass',260+Math.random()*120,.5,.13)}}
    else{const o=ac.createOscillator(),g=ac.createGain();o.frequency.value=k==='step'?520:760;g.gain.value=.05;
      g.gain.exponentialRampToValueAtTime(.001,ac.currentTime+.18);o.connect(g).connect(ac.destination);o.start();o.stop(ac.currentTime+.2)}
  };
  return ac;
}

// ---------- WebXR ----------
const axes=m=>[[m[0],m[1],m[2]],[m[4],m[5],m[6]],[m[8],m[9],m[10]]];
let session=null,refSpace=null,lastT=0,lastLocal=[null,null],sources=[];
haptic=(i,v,ms)=>{const s=sources.find(s=>s.handedness===(i?'right':'left'));const a=s&&s.gamepad&&s.gamepad.hapticActuators&&s.gamepad.hapticActuators[0];if(a)a.pulse(v,ms)};
const TURN=Math.PI/4;
function snapTurn(dir,head){
  const old=yawM(S.yaw);S.yaw-=dir*TURN;const now=yawM(S.yaw);
  S.rig=add(S.rig,sub(rot(old,head),rot(now,head)));
  for(const h of S.hands){h.p=null;h.touch=false;h.last=null}
  lastLocal=[null,null];S.hist=[];S.wasPush=false;
}
function toPlayer(input){
  const Y=yawM(S.yaw),v=a=>rot(Y,a);
  input.head=v(input.head);input.fwd=v(input.fwd);
  for(const c of input.hands)if(c){c.pos=v(c.pos);c.aim=v(c.aim);c.rot=c.rot.map(v);if(c.lastPos)c.lastPos=v(c.lastPos)}
  return input;
}
function frame(t,f){
  session.requestAnimationFrame(frame);
  const pose=f.getViewerPose(refSpace);if(!pose)return;
  const dt=clamp((t-lastT)/1000||.014,.001,.033);lastT=t;
  const hp=pose.transform.position,vm=pose.transform.matrix;
  const input={head:[hp.x,hp.y,hp.z],fwd:[-vm[8],-vm[9],-vm[10]],hands:[null,null]};
  // if looking straight up or down, use the top of the head for a stable facing
  if(Math.hypot(vm[8],vm[10])<.3)input.fwd=vm[9]<0?[vm[4],0,vm[6]]:[-vm[4],0,-vm[6]];
  sources=Array.from(session.inputSources);
  for(const s of sources){
    const i=s.handedness==='right'?1:s.handedness==='left'?0:-1;
    if(i<0||!s.gripSpace||!s.gamepad)continue;
    const g=f.getPose(s.gripSpace,refSpace),r=f.getPose(s.targetRaySpace,refSpace);
    if(!g||!r)continue;
    const p=g.transform.position,a=r.transform.matrix,b=s.gamepad.buttons;
    const aim=[-a[8],-a[9],-a[10]];
    input.hands[i]={pos:[p.x,p.y,p.z],aim,rot:axes(a),lastPos:lastLocal[i],
      trigger:!!b[0]&&(b[0].pressed||b[0].value>.5),grip:!!b[1]&&(b[1].pressed||b[1].value>.5),b:!!b[5]&&b[5].pressed};
    lastLocal[i]=[p.x,p.y,p.z];
  }
  const pad=sources.find(s=>s.handedness==='right'&&s.gamepad),stick=pad&&pad.gamepad.axes&&pad.gamepad.axes.length>2?pad.gamepad.axes[2]:0;
  if(Math.abs(stick)<.3)S.turnReady=true;
  else if(S.turnReady&&Math.abs(stick)>.7&&S.started){S.turnReady=false;snapTurn(Math.sign(stick),rot(yawM(0),input.head));haptic(1,.2,20)}
  update(dt,toPlayer(input));
  S.lastRight=input.hands[1]?add(input.hands[1].pos,S.rig):null;
  followHud(dt);
  rainVolume(len(sub(S.head,[(WIN.x0+WIN.x1)/2,1.5,Z0])));
  const layer=session.renderState.baseLayer;
  gl.bindFramebuffer(gl.FRAMEBUFFER,layer.framebuffer);
  gl.clearColor(.004,.006,.012,1);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
  for(const view of pose.views){
    const v=layer.getViewport(view);gl.viewport(v.x,v.y,v.width,v.height);
    const e=view.transform.position;
    const Yi=yawM(-S.yaw),unturn=basis(Yi[0],Yi[1],Yi[2],[0,0,0]);
    const vp=mm(view.projectionMatrix,mm(view.transform.inverse.matrix,mm(unturn,trans(mul(S.rig,-1)))));
    render(vp,add(rot(yawM(S.yaw),[e.x,e.y,e.z]),S.rig),t/1000);
  }
}
async function main(){
  const btn=document.getElementById('enter'),msg=document.getElementById('msg');
  if('serviceWorker'in navigator&&location.protocol==='https:')navigator.serviceWorker.register('sw.js').catch(()=>{});
  const ok=navigator.xr&&await navigator.xr.isSessionSupported('immersive-vr').catch(()=>false);
  if(!ok){btn.style.display='none';msg.textContent='Open this in the Meta Quest Browser over HTTPS.';return}
  btn.textContent='Enter VR';btn.disabled=false;
  let audio;
  btn.onclick=async()=>{
    try{
      audio=audio||startAudio();audio.resume();
      const s=await navigator.xr.requestSession('immersive-vr',{requiredFeatures:['local-floor']});
      const canvas=document.getElementById('c');
      if(!gl)initGL(canvas.getContext('webgl2',{xrCompatible:true,antialias:true}));
      await gl.makeXRCompatible();
      s.updateRenderState({baseLayer:new XRWebGLLayer(s,gl),depthNear:.03,depthFar:30});
      refSpace=await s.requestReferenceSpace('local-floor');
      refSpace.addEventListener('reset',()=>{S.started=false;S.tut=null});
      session=s;S.yaw=0;S.started=false;S.tut=null;lastT=0;
      s.addEventListener('end',()=>{session=null;audio.suspend()});
      s.requestAnimationFrame(frame);
    }catch(e){msg.textContent='Could not start VR: '+e.message+' (if this page blocks VR, use the itch.io upload instead)'}
  };
}
main();
