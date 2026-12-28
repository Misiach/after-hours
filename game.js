'use strict';
/* After Hours: Gorilla School. Plain WebGL2 + WebXR, no libraries.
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
let H=3.1, X0=-4, X1=4, Z0=-5, Z2=3.5, ZB=Z2+SL, Z3=ZB+3; // ramp head, foot, far wall
const XL=-1, Z1=0;
// go-kart park ramps in the big bottom room: height goes from h0 to h1 along x or z
const ramp_=(x0,x1,z0,z1,h0,h1,axis='x')=>({x0,x1,z0,z1,h0,h1,axis});
const RAMPS=[
  ramp_(-10,-8,16.2,28,.7,0), ramp_(8,10,16.2,28,0,.7),             // banked side walls
  ramp_(-6,-4.2,18.6,20.8,0,.45), ramp_(4.2,6,23.4,25.6,.45,0),      // jumps
  ramp_(-1.5,1.5,21,22.4,0,.35,'z'), ramp_(-1.5,1.5,22.4,23.8,.35,0,'z'), // hump
  ramp_(-6,-3.4,24.8,26.8,0,.3), ramp_(-3.4,-.8,24.8,26.8,.3,0),     // little table-top
  ramp_(2,4.2,18,19.8,0,.3), ramp_(4.2,6.4,18,19.8,.3,0),
];
let parkOn=false;
function wedgeH(x,z){
  if(!parkOn)return 0;let h=0;
  for(const q of RAMPS)if(x>=q.x0&&x<=q.x1&&z>=q.z0&&z<=q.z1){
    const t=q.axis==='x'?(x-q.x0)/(q.x1-q.x0):(z-q.z0)/(q.z1-q.z0);h=Math.max(h,q.h0+(q.h1-q.h0)*t)}
  return h;
}
const groundY=(z,x=0)=>-clamp((z-Z2)*K,0,DROP)+wedgeH(x,z);
function floorNormal(x,z){
  const e=.03,slope=d=>Math.abs(d)>1.2?0:d; // a sheer edge is not a slope
  return norm([-slope((groundY(z,x+e)-groundY(z,x-e))/(2*e)),1,-slope((groundY(z+e,x)-groundY(z-e,x))/(2*e))]);
}
const box=(x0,y0,z0,x1,y1,z1)=>({min:[x0,y0,z0],max:[x1,y1,z1]});
const T=0.3;
let STATIC=[];

// ---------- geometry ----------
function Mesh(){
  const v=[];
  const tri=(p,n,c)=>{for(const q of p)v.push(...q,...n,...c)};
  const m={v};
  // smooth ellipsoid
  m.ball=(cx,cy,cz,rx,ry,rz,col,seg=16)=>{
    const P=(i,j)=>{const a=i/seg*6.2832,b=(j/(seg/2)-.5)*3.14159;return[Math.cos(b)*Math.cos(a),Math.sin(b),Math.cos(b)*Math.sin(a)]};
    const W=u=>[cx+u[0]*rx,cy+u[1]*ry,cz+u[2]*rz];
    for(let i=0;i<seg;i++)for(let j=0;j<seg/2;j++){const q=[P(i,j),P(i+1,j),P(i+1,j+1),P(i,j+1)];
      for(const t of[[0,1,2],[0,2,3]])for(const k of t)v.push(...W(q[k]),...norm([q[k][0]/rx,q[k][1]/ry,q[k][2]/rz]),...col)}
    return m};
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
    draw(m){m.box(0,.22,0,.48,.44,.48,CARD);m.box(0,.4397,0,.09,.001,.48,[.55,.45,.28])}},
  chair:{name:'Chair',hx:.23,hz:.23,h:.86,col:[[0,.22,0,.23,.22,.23],[0,.65,.2,.23,.21,.03]],
    draw(m){for(const x of[-.19,.19]){for(const z of[-.19,.19])m.box(x,.21,z,.035,.42,.035,STEEL);m.box(x,.64,.2,.035,.44,.035,STEEL)}
      m.box(0,.43,0,.46,.035,.46,WOOD);m.box(0,.72,.2,.44,.2,.03,WOOD)}},
  barrel:{name:'Barrel',hx:.27,hz:.27,h:.74,col:[[0,.37,0,.26,.37,.26]],
    draw(m){m.cyl(0,.185,0,.24,.37,RUST,16,.28);m.cyl(0,.555,0,.28,.37,RUST,16,.24);for(const y of[.1,.37,.64])m.cyl(0,y,0,y===.37?.287:.265,.035,DARK,16)}},
  trash:{name:'Trash Can',hx:.24,hz:.24,h:.68,col:[[0,.34,0,.23,.34,.23]],
    draw(m){m.cyl(0,.31,0,.19,.62,[.2,.24,.23],12,.23);m.cyl(0,.645,0,.25,.05,[.3,.33,.33],12);m.box(0,.69,0,.12,.035,.03,DARK)}},
  gun:{name:'Gun',hx:.03,hz:.15,h:.18,col:[[0,.09,0,.03,.09,.15]],grip:[0,-.04,.08],
    draw(m){m.box(0,.135,-.02,.05,.065,.28,[.16,.17,.2]).box(0,.14,-.17,.03,.03,.04,DARK).box(0,.172,-.14,.01,.012,.015,[.8,.3,.1])
      .box(0,.06,.085,.052,.1,.064,[.22,.14,.08]).box(0,.075,.02,.012,.012,.07,DARK).box(0,.095,.035,.012,.04,.012,STEEL)}},
  ammo:{name:'Gun Ammo',hx:.028,hz:.04,h:.12,col:[[0,.06,0,.028,.06,.04]],grip:[0,0,0],
    draw(m){m.box(0,.055,0,.042,.11,.06,[.13,.14,.17]).box(0,.006,0,.052,.012,.07,[.3,.32,.36]).box(0,.115,0,.02,.012,.042,[.75,.55,.15])}},
  sword:{name:'Sword',hx:.11,hz:.48,h:.05,col:[[0,.025,0,.11,.025,.48]],
    draw(m){m.box(0,.025,-.12,.055,.012,.66,[.7,.74,.82]).box(0,.033,-.12,.01,.006,.62,[.45,.48,.55]).box(0,.025,-.465,.03,.012,.03,[.7,.74,.82])
      .box(0,.025,.23,.22,.035,.04,[.55,.42,.12]).box(0,.025,.36,.032,.032,.22,[.2,.1,.06]).ball(0,.025,.475,.03,.025,.03,[.55,.42,.12])}},
  pillow:{name:'Pillow',hx:.27,hz:.18,h:.13,col:[[0,.065,0,.27,.065,.18]],
    draw(m){m.ball(0,.065,0,.25,.065,.17,[.55,.56,.62]);for(const x of[-.22,.22])for(const z of[-.14,.14])m.ball(x,.055,z,.06,.03,.05,[.5,.51,.57])}},
  cushion:{name:'Round Pillow',hx:.23,hz:.23,h:.18,round:true,col:[[0,.09,0,.23,.09,.23]],
    draw(m){m.ball(0,.09,0,.23,.09,.23,[.4,.12,.16],24);m.ball(0,.17,0,.035,.015,.035,[.25,.06,.09])}},
  book:{name:'Book',hx:.11,hz:.15,h:.06,col:[[0,.03,0,.11,.03,.15]],
    draw(m){m.box(0,.03,0,.2,.042,.28,[.6,.57,.45]).box(0,.055,0,.22,.01,.3,[.1,.18,.4]).box(0,.005,0,.22,.01,.3,[.1,.18,.4]).box(-.105,.03,0,.012,.06,.3,[.1,.18,.4]).box(.02,.061,-.06,.12,.002,.04,[.55,.45,.2])}},
  flashlight:{name:'Flashlight',hx:.04,hz:.12,h:.08,col:[[0,.04,0,.04,.04,.12]],grip:[0,-.04,.04],
    draw(m){const ring=(z,r_,i)=>[Math.cos(i*Math.PI/6)*r_,.04+Math.sin(i*Math.PI/6)*r_,z];
      const tube=(z0,z1,r_,col)=>{for(let i=0;i<12;i++){const n=norm([Math.cos((i+.5)*Math.PI/6),Math.sin((i+.5)*Math.PI/6),0]);
        m.tri([ring(z0,r_,i),ring(z1,r_,i),ring(z1,r_,i+1),ring(z0,r_,i),ring(z1,r_,i+1),ring(z0,r_,i+1)],n,col);
        m.tri([[0,.04,z0],ring(z0,r_,i),ring(z0,r_,i+1)],[0,0,-1],col);m.tri([[0,.04,z1],ring(z1,r_,i),ring(z1,r_,i+1)],[0,0,1],col)}};
      tube(-.06,.12,.026,[.12,.12,.14]);tube(-.12,-.06,.04,[.35,.36,.4]);
      m.box(0,.068,.02,.016,.008,.03,[.6,.07,.05]);
    }},
  apple:{name:'Apple',hx:.065,hz:.065,h:.13,round:true,col:[[0,.065,0,.065,.065,.065]],
    draw(m){m.ball(0,.062,0,.065,.062,.065,[.65,.07,.05]);m.box(0,.133,0,.009,.03,.009,[.2,.12,.05]);m.ball(.022,.136,0,.024,.005,.012,[.12,.35,.08])}},
  kart:{name:'Go Kart',wheel:[0,.4,-.2],hx:.42,hz:.6,h:.46,col:[[0,.08,0,.38,.04,.58],[0,.28,.42,.24,.16,.04],[-.36,.16,.04,.06,.05,.28],[.36,.16,.04,.06,.05,.28],[0,.16,-.5,.26,.06,.08]],
    draw(m){const RED=[.55,.05,.04],TYRE=[.03,.03,.035];
      m.box(0,.09,0,.64,.05,1.14,[.12,.12,.14]).box(0,.17,-.47,.5,.11,.2,RED).box(0,.15,-.58,.66,.05,.06,STEEL);
      for(const s of[-1,1]){m.box(s*.36,.16,.04,.12,.1,.56,RED);
        for(const z of[-.4,.4]){
          const P=(x,i,r)=>[s*x,.12+Math.sin(i*Math.PI/8)*r,z+Math.cos(i*Math.PI/8)*r];
          for(let i=0;i<16;i++){const n=norm([0,Math.sin((i+.5)*Math.PI/8),Math.cos((i+.5)*Math.PI/8)]);
            m.tri([P(.34,i,.118),P(.46,i,.118),P(.46,i+1,.118),P(.34,i,.118),P(.46,i+1,.118),P(.34,i+1,.118)],n,TYRE);
            for(const x of[.34,.46])m.tri([[s*x,.12,z],P(x,i,.118),P(x,i+1,.118)],[s*(x>.4?1:-1),0,0],TYRE);
            m.tri([[s*.463,.12,z],P(.463,i,.05),P(.463,i+1,.05)],[s,0,0],STEEL)}
        }}
      m.box(0,.14,.24,.42,.06,.34,DARK).box(0,.3,.43,.44,.3,.07,DARK).box(0,.25,.53,.34,.16,.12,[.25,.26,.28]);
      for(const s of[-1,1])m.bar([s*.13,.2,.57],[s*.13,.34,.68],.035,STEEL);
      m.bar([0,.12,-.32],[0,.4,-.2],.03,STEEL); // steering column and wheel
      m.box(0,.232,-.47,.09,.012,.14,[.75,.75,.7]);
    }},
};
// the staff-only ride: one very large bare foot, smoothed from overlapping blobs
PROPS.foot={name:'Foot Kart',hx:.31,hz:.7,h:.66,wheel:[0,.56,-.2],
  col:[[0,.11,-.04,.26,.11,.56],[0,.42,.46,.14,.22,.14],[0,.07,-.63,.26,.07,.08]],
  draw:drawFoot};
function drawFoot(m){
  const lerp=(a,b,t)=>a+(b-a)*t, ss=(a,b,x)=>{const t=clamp((x-a)/(b-a),0,1);return t*t*(3-2*t)};
  const mix=(a,b,t)=>{const k=clamp(t,0,1);return[lerp(a[0],b[0],k),lerp(a[1],b[1],k),lerp(a[2],b[2],k)]};
  const ell=(x,y,z,cx,cy,cz,rx,ry,rz)=>{const a=(x-cx)/rx,b=(y-cy)/ry,c=(z-cz)/rz,k0=Math.sqrt(a*a+b*b+c*c),u=a/rx,v=b/ry,w=c/rz,k1=Math.sqrt(u*u+v*v+w*w);return k1?k0*(k0-1)/k1:-Math.min(rx,ry,rz)};
  const cap=(x,y,z,s)=>{const[ax,ay,az,bx,by,bz,r0,r1]=s,ux=bx-ax,uy=by-ay,uz=bz-az,t=clamp(((x-ax)*ux+(y-ay)*uy+(z-az)*uz)/(ux*ux+uy*uy+uz*uz),0,1),
    dx=x-ax-ux*t,dy=y-ay-uy*t,dz=z-az-uz*t;return Math.sqrt(dx*dx+dy*dy+dz*dz)-r0-(r1-r0)*t};
  const blend=(a,b,k)=>{const h=Math.max(k-Math.abs(a-b),0)/k;return Math.min(a,b)-h*h*k*.25};
  // toes, big one first: base x, tip x, tip z, radius. The second toe is the longest, the little one curls in.
  const TOES=[[-.135,-.165,-.655,.078],[-.028,-.045,-.675,.047],[.062,.06,-.632,.044],[.14,.147,-.585,.041],[.207,.214,-.527,.039]].map(([bx,tx,tz,r],i)=>{
    const big=i===0,z0=-.37+(i*i)*.006,zm=lerp(z0,tz,big?.55:.5),
      A=[bx,r*1.05,z0],B=[lerp(bx,tx,.5),r*(big?1.02:1.22),zm],C=[lerp(bx,tx,.85),r*(big?.98:1.02),lerp(z0,tz,.82)],D=[tx,r*(big?.92:.88),tz+r*.55];
    const seg=[[...A,...B,r*1.02,r*(big?.9:.88)],[...B,...C,r*(big?.92:.9),r*(big?.88:.78)],[...C,...D,r*(big?.9:.82),r*(big?.86:.88)]];
    // the nail: centre, half width, half length, and how it tilts down towards the tip
    const nz=lerp(z0,tz,.81),ny=C[1]+r*(big?.8:.7);
    return{x:tx,r,z0,zm,seg,A,D,nail:{x:lerp(bx,tx,.9),y:ny,z:nz,w:r*(big?.64:.56),l:r*(big?.86:.66),slope:big?.2:.34}};
  });
  const nailUV=(x,y,z,n)=>{const dz=z-n.z,u=(x-n.x)/n.w,v=dz/n.l;return[u,v,y-(n.y+dz*n.slope-(x-n.x)*(x-n.x)/n.w*.28)]}; // arched plate
  // extensor tendons running from the ankle out to each toe
  const TENDONS=[[-.035,.285,.25,-.13,.158,-.3,.03,.022],[.005,.28,.25,-.03,.15,-.33,.016,.012],[.03,.27,.25,.058,.138,-.32,.015,.011],[.05,.255,.25,.132,.122,-.31,.014,.01]];
  const sdf=(x,y,z)=>{
    let d=ell(x,y,z,.008,.128,.435,.168,.158,.185);                   // heel
    d=blend(d,ell(x,y,z,.04,.112,.19,.165,.112,.3),.11);              // outer edge
    d=blend(d,ell(x,y,z,-.02,.17,.14,.135,.125,.31),.1);              // instep, high on the inside
    d=blend(d,ell(x,y,z,-.015,.13,-.1,.19,.095,.27),.1);              // metatarsals
    d=blend(d,ell(x,y,z,-.125,.085,-.295,.115,.088,.135),.07);        // ball under the big toe
    d=blend(d,ell(x,y,z,.035,.075,-.305,.2,.072,.125),.075);          // ball under the others
    d=blend(d,cap(x,y,z,[.005,.19,.4,0,.47,.45,.122,.092]),.11);      // shin
    d=blend(d,cap(x,y,z,[0,.47,.45,0,.66,.475,.092,.112]),.06);       // calf begins
    d=blend(d,ell(x,y,z,-.096,.335,.425,.045,.064,.052),.045);        // inner ankle bone, higher
    d=blend(d,ell(x,y,z,.104,.285,.462,.042,.058,.05),.045);          // outer ankle bone, lower
    d=blend(d,cap(x,y,z,[.004,.1,.565,.002,.3,.548,.052,.036]),.05);  // achilles tendon
    d=blend(d,cap(x,y,z,[.002,.3,.548,0,.52,.525,.036,.05]),.05);
    d=-blend(-d,ell(x,y,z,-.215,-.012,.085,.14,.092,.23),.07);        // arch
    for(const s of TENDONS)d=blend(d,cap(x,y,z,s),.042);
    let toes=1;
    for(const t of TOES){
      if(z>t.z0+.16||Math.abs(x-t.A[0])>.2)continue;
      const q=blend(blend(cap(x,y,z,t.seg[0]),cap(x,y,z,t.seg[1]),.014),cap(x,y,z,t.seg[2]),.016);
      toes=blend(toes,q,.006); // nearly separate
    }
    d=blend(d,toes,.034);
    for(const{nail:n}of TOES){
      const[u,v,h]=nailUV(x,y,z,n),e=Math.hypot(u,v);
      if(e<1.5&&Math.abs(h)<.04){
        d+=.0045*Math.exp(-((e-1.08)**2)/.012)*(v<.7?1:0);             // the fold of skin around the nail
        if(e<1)d=Math.min(d,Math.max(h-.004,-h-.045)+Math.max(0,e-.8)*.02);
      }
    }
    return Math.max(d,.005-y+Math.max(0,z-.45)*.02,y-.69);
  };
  const hash=(x,y,z)=>{const s=Math.sin(x*127.1+y*311.7+z*74.7)*43758.5453;return s-Math.floor(s)};
  const noise=(x,y,z,f)=>{x*=f;y*=f;z*=f;const i=Math.floor(x),j=Math.floor(y),k=Math.floor(z),a=ss(0,1,x-i),b=ss(0,1,y-j),c=ss(0,1,z-k),h=(p,q,r)=>hash(i+p,j+q,k+r);
    return lerp(lerp(lerp(h(0,0,0),h(1,0,0),a),lerp(h(0,1,0),h(1,1,0),a),b),lerp(lerp(h(0,0,1),h(1,0,1),a),lerp(h(0,1,1),h(1,1,1),a),b),c)};
  const colour=(p,n)=>{
    const[x,y,z]=p;
    for(const t of TOES){
      const q=t.nail,[u,v,h]=nailUV(x,y,z,q),e=Math.hypot(u,v);
      if(e<1&&h>-.012&&n[1]>.3){
        let c=mix([.74,.43,.43],[.8,.52,.5],noise(x,y,z,70)); // nail bed seen through the plate
        c=mix(c,[.8,.66,.6],ss(.25,.75,v)*(1-ss(0,.7,Math.abs(u))*.3));     // half moon by the cuticle
        c=mix(c,[.82,.75,.63],ss(-.66,-.8,v+u*u*.22));                       // free edge
        c=mix(c,[.42,.2,.17],ss(.74,.98,e)*.8);
        return[c[0]+2,c[1],c[2]]; // +2 tells the shader it is glossy
      }
    }
    let c=[.62,.45,.35];
    c=mix(c,[.68,.52,.43],noise(x,y,z,11)-.35);
    c=mix(c,[.6,.32,.26],(noise(x+3,y,z,23)-.5)*1.3);                  // blotches
    c=mix(c,[.5,.29,.2],ss(.72,.86,noise(x,y+5,z,48))*.45);            // freckles
    // blood-warm toe tips, ball, heel and ankle bones
    c=mix(c,[.69,.33,.28],ss(-.48,-.65,z)*.75);
    c=mix(c,[.67,.34,.27],ss(.42,.56,z)*ss(.26,.05,y)*.7);
    c=mix(c,[.64,.34,.27],Math.max(0,1-Math.hypot(x+.1,y-.335,z-.425)/.09)*.6);
    // tough pale sole
    const sole=ss(.065,.02,y)+ss(-.2,-.7,n[1])*ss(.2,.05,y);
    c=mix(c,mix([.76,.53,.37],[.72,.42,.33],noise(x,y,z,35)),sole);
    // a couple of faint veins across the instep
    if(n[1]>.45&&z>-.28&&z<.28)for(const[x0,amp,f]of[[-.045,.028,17],[.055,.022,23]]){
      const w=Math.abs(x-x0-Math.sin(z*f)*amp-z*.08);c=mix(c,[.42,.38,.42],ss(.016,.004,w)*.42*ss(-.28,-.12,z)*ss(.28,.1,z))}
    // creases over the toe joints and in front of the ankle
    let fold=0;
    for(const t of TOES)if(Math.abs(x-lerp(t.A[0],t.D[0],.5))<t.r*.85&&n[1]>.15)
      for(const off of[-.017,0,.016]){const w=Math.abs(z-t.zm-off-Math.abs(x-t.x)*.12-noise(x,y,z,90)*.008);fold=Math.max(fold,ss(.0065,.0015,w)*(off?0.6:1))}
    if(z>.2&&z<.36&&y>.22&&n[2]<-.3)for(const at of[.305,.335])fold=Math.max(fold,ss(.008,.002,Math.abs(y-at-x*x*1.4))*.6);
    c=mix(c,[.45,.23,.18],fold*.7);
    return c;
  };
  // sample the shape on a grid, skipping blocks that are nowhere near the surface
  const S_=.0125,lo=[-.3,-.008,-.76],N=[47,59,119],W=N[0],H_=N[1],total=N[0]*N[1]*N[2];
  const F=new Float32Array(total),idx=(i,j,k)=>(k*H_+j)*W+i,at=(i,j,k)=>[lo[0]+i*S_,lo[1]+j*S_,lo[2]+k*S_];
  const B=4;
  for(let k0=0;k0<N[2];k0+=B)for(let j0=0;j0<H_;j0+=B)for(let i0=0;i0<W;i0+=B){
    const mid=sdf(...at(i0+B/2,j0+B/2,k0+B/2)),far=Math.abs(mid)>S_*B*1.7;
    for(let k=k0;k<Math.min(k0+B,N[2]);k++)for(let j=j0;j<Math.min(j0+B,H_);j++)for(let i=i0;i<Math.min(i0+B,W);i++)F[idx(i,j,k)]=far?mid:sdf(...at(i,j,k));
  }
  const cache=new Map();
  const vert=(a,b)=>{ // where the surface crosses a grid edge
    const key=a.n<b.n?a.n*total+b.n:b.n*total+a.n;let v=cache.get(key);if(v)return v;
    const t=a.f/(a.f-b.f),p=add(a.p,mul(sub(b.p,a.p),t)),e=.004,[x,y,z]=p;
    const n=norm([sdf(x+e,y,z)-sdf(x-e,y,z),sdf(x,y+e,z)-sdf(x,y-e,z),sdf(x,y,z+e)-sdf(x,y,z-e)]);
    // corners between toes and folds get less light
    let ao=0;for(const s of[.02,.05]){ao+=clamp(sdf(x+n[0]*s,y+n[1]*s,z+n[2]*s)/s,0,1)}
    const shade=.42+.29*ao,c=colour(p,n),g=c[0]>1.5?2:0;
    v=[x,y,z,...n,(c[0]-g)*shade+g,c[1]*shade,c[2]*shade];cache.set(key,v);return v;
  };
  const C=[[0,0,0],[1,0,0],[1,1,0],[0,1,0],[0,0,1],[1,0,1],[1,1,1],[0,1,1]];
  const TETS=[[0,5,1,6],[0,1,2,6],[0,2,3,6],[0,3,7,6],[0,7,4,6],[0,4,5,6]];
  const step=C.map(c=>idx(c[0],c[1],c[2]));
  for(let k=0;k<N[2]-1;k++)for(let j=0;j<H_-1;j++)for(let i=0;i<W-1;i++){
    const base=idx(i,j,k);let neg=0;for(const s of step)if(F[base+s]<0)neg++;
    if(!neg||neg===8)continue;
    const q=C.map((c,a)=>{const n=base+step[a];return{n,f:F[n],p:at(i+c[0],j+c[1],k+c[2])}});
    for(const t of TETS){
      const inn=[],out=[];for(const a of t)(q[a].f<0?inn:out).push(q[a]);
      const tri=(a,b,c)=>{const glossy=a[6]>1.5&&b[6]>1.5&&c[6]>1.5; // a triangle is all nail or all skin
        for(const x of[a,b,c])for(let r=0;r<9;r++)m.v.push(r===6&&!glossy&&x[r]>1.5?x[r]-2:x[r])};
      if(inn.length===1)tri(vert(inn[0],out[0]),vert(inn[0],out[1]),vert(inn[0],out[2]));
      else if(inn.length===3)tri(vert(inn[0],out[0]),vert(inn[1],out[0]),vert(inn[2],out[0]));
      else if(inn.length===2){const a=vert(inn[0],out[0]),b=vert(inn[0],out[1]),c=vert(inn[1],out[1]),d=vert(inn[1],out[0]);tri(a,b,c);tri(a,c,d)}
    }
  }
  // same steering wheel and column as the go kart
  m.bar([0,.22,-.3],[0,.56,-.2],.03,STEEL);
  m.clean=true;m.skin=true;
}

// staff only: it goes straight into your hand from its stand
PROPS.hammer={name:'Ban Hammer',hx:.17,hz:.46,h:.18,col:[[0,.09,0,.17,.09,.45]],grip:[0,-.09,.34],tilt:.9,
  draw(m){const BLACK=[.05,.05,.06],GOLD=[.9,.65,.08],RED=[.6,.04,.03];
    m.box(0,.09,.07,.038,.038,.74,[.3,.17,.08]).box(0,.09,.34,.048,.048,.2,BLACK).box(0,.09,.455,.06,.06,.03,GOLD)
      .box(0,.09,-.34,.3,.18,.18,RED).box(-.16,.09,-.34,.04,.2,.2,BLACK).box(.16,.09,-.34,.04,.2,.2,BLACK).box(0,.09,-.34,.07,.186,.186,GOLD)}};
PROPS.hammer.parts=[[0,.09,.07,.025,.025,.39],[0,.09,-.34,.18,.1,.1]];
// solid parts of each shape: [centre x,y,z, half x,y,z]. Gaps between them are really empty.
PROPS.chair.parts=[[0,.43,0,.23,.018,.23],...[-.19,.19].flatMap(x=>[[x,.206,-.19,.018,.206,.018],[x,.206,.19,.018,.206,.018],[x,.654,.2,.018,.206,.018]]),[0,.72,.2,.22,.1,.018]];
PROPS.sword.parts=[[0,.025,-.125,.028,.008,.355],[0,.025,.23,.11,.018,.022],[0,.025,.365,.018,.018,.113],[0,.025,.475,.03,.025,.025]];
PROPS.gun.parts=[[0,.137,-.02,.026,.034,.14],[0,.055,.085,.023,.055,.03],[0,.085,.028,.008,.022,.028]];
PROPS.pillow.round=true;PROPS.pillow.hx=.25;PROPS.pillow.hz=.17;
const partsOf=type=>PROPS[type].parts||(wheeled({type})?PROPS[type].col:[[0,PROPS[type].h/2,0,PROPS[type].hx,PROPS[type].h/2,PROPS[type].hz]]);
const ORDER=['cart','box','chair','barrel','trash','gun','sword','pillow','cushion','book','apple','kart','flashlight','ammo','foot','hammer'];
const isKart=o=>o.type==='kart'||o.type==='foot';
const wheeled=o=>o.type==='cart'||isKart(o);
// spawnable, but not a rigid item: it lives in S.npcs
PROPS.monki={name:'Monki',hx:.35,hz:.25,h:1,col:[]};
PROPS.monker={name:'Monker',hx:.35,hz:.25,h:1,col:[]};
const isNpc=t=>t==='monki'||t==='monker';
const CATS=[['Weapons',['gun','ammo','sword','pillow']],['Props',['flashlight','cushion','box','chair','book','apple','barrel','trash']],['Vehicles',['cart','kart']],['NPCs',['monki','monker']]];
// every clickable button: centre x,y and size in metres on the menu. Categories on top, items below.
function buttons(){
  if(S.menu.mode==='pc')return pcButtons();
  if(S.menu.mode==='settings')return[
    ...[['rain',.05],['vol',-.08]].flatMap(([set,y])=>[{set,d:-1,label:'-',x:.12,y,w:.11,h:.09},{set,d:1,label:'+',x:.37,y,w:.11,h:.09}]),
    {set:'gore',d:0,label:S.set.gore?'ON':'OFF',x:.245,y:-.21,w:.36,h:.09}];
  const out=CATS.map((c,i)=>({cat:i,label:c[0],x:-.36+i*.24,y:.175,w:.225,h:.09}));
  if(S.menu.page!==null)CATS[S.menu.page][1].forEach((t,i)=>out.push({item:t,label:PROPS[t].name,x:-.32+(i%3)*.32,y:.05-(i/3|0)*.125,w:.3,h:.105}));
  return out;
}

// ---------- state ----------
const S={rig:[0,0,0],vel:[0,0,0],hist:[],prevA:false,objs:[],npcs:[],shots:[],hp:100,kb:0,ko:0,bits:[],pools:[],set:{rain:10,vol:10,gore:false},prevY:false,started:false,
  hands:[0,1].map(()=>({p:null,anchor:null,touch:false,n:[0,1,0],prevTrig:false,prevB:false,draw:[0,-9,0],aim:[0,0,-1],rot:null})),
  menu:{open:false,mode:'spawn',page:null,pos:[0,0,0],right:[1,0,0],n:[0,0,1],hover:-1},
  level:'lobby',spawnAt:[0,-1.2],staff:false,hint:true,btnCool:0,lobbyFor:0,yaw:0,turnReady:true,moved:0,cartDist:0,head:[0,EYE,-1.2],fwd:[0,0,-1],tut:null};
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
  const near=b=>[0,1,2].every(i=>S.head[i]>b.min[i]-4&&S.head[i]<b.max[i]+4);
  const list=STATIC.filter(near).map(b=>({b,o:null}));
  list.push({ramp:true,o:null});
  for(const o of S.objs){
    if(!wheeled(o)||S.hands.some(h=>h.held===o))continue;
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
  const ramped=wedgeH(p[0],p[2])>0;
  if(!ramped&&(p[2]<=Z2||p[2]>=ZB))return null;
  const nf=floorNormal(p[0],p[2]),ny=nf[1],gy=groundY(p[2],p[0]),d=(p[1]-gy)*ny;
  if(d>=r||d<-.6)return null;
  p[1]=gy+r/ny;return nf;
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
let SOLID=STATIC.filter(b=>b.max[1]>0); // floors are handled by groundY
// sample points on each shape, relative to its centre; round things get circles so they roll
const POINTS={};
function points(type){
  if(POINTS[type])return POINTS[type];
  const d=PROPS[type],h=d.h/2,out=[];
  if(type==='barrel'||type==='trash'){
    for(const y of[-h,0,h]){const r=y===0&&type==='barrel'?d.hx+.012:d.hx-.015;for(let i=0;i<24;i++){const a=i*Math.PI/12;out.push([Math.cos(a)*r,y,Math.sin(a)*r])}}
    out.push([0,h,0],[0,-h,0]);
  }else if(d.round){
    for(const y of[-1,-.7,-.3,0,.3,.7,1])for(let i=0;i<(Math.abs(y)===1?1:12);i++){const a=i*Math.PI/6,q=Math.sqrt(1-y*y);out.push([Math.cos(a)*q*d.hx,y*h,Math.sin(a)*q*d.hz])}
  }else for(const[cx,cy,cz,ex,ey,ez]of partsOf(type)){ // points all over the surface of every part
    const axis=(c,e)=>{const n=Math.max(1,Math.ceil(2*e/.12));return Array.from({length:n+1},(_,i)=>c-e+2*e*i/n)};
    const X=axis(cx,ex),Y=axis(cy,ey),Z=axis(cz,ez),end=(a,i)=>i===0||i===a.length-1;
    X.forEach((x,i)=>Y.forEach((y,j)=>Z.forEach((z,k)=>{if(end(X,i)||end(Y,j)||end(Z,k))out.push([x,y-h,z])})));
  }
  return POINTS[type]=out;
}
// every penetration of object o: {x:point, n:normal, d:depth, q:other object}
function contacts(o){
  const list=[],c=com(o);
  const near=S.objs.filter(q=>q!==o&&len(sub(com(q),c))<1.8&&!wheeled(o));
  const ab=aabb(o),walls_=SOLID.filter(b=>[0,1,2].every(i=>ab.min[i]<b.max[i]+.15&&ab.max[i]>b.min[i]-.15));
  for(const a of points(o.type)){
    const x=add(c,rot(o.R,a)),gy=groundY(x[2],x[0]);
    if(x[1]<gy){const up=floorNormal(x[0],x[2]);list.push({x,n:up,d:(gy-x[1])*up[1]})}
    for(const b of walls_){const p=[...x],n=pushOut(p,.001,b);if(n)list.push({x,n,d:len(sub(p,x))})}
    for(const q of near){
      const l=inv(q.R,sub(x,com(q))),h=half(q),D=PROPS[q.type];
      if(Math.abs(l[0])>=h[0]||Math.abs(l[1])>=h[1]||Math.abs(l[2])>=h[2])continue;
      if(D.round||q.type==='barrel'||q.type==='trash'){ // curved sides, so nothing rests on invisible corners
        const ball=D.round,u=[l[0]/h[0],ball?l[1]/h[1]:0,l[2]/h[2]],k=len(u);
        if(k>=1)continue;
        const side=(1-k)*Math.min(h[0],h[2]),cap=h[1]-Math.abs(l[1]);
        if(!ball&&cap<side)list.push({x,n:mul(q.R[1],Math.sign(l[1])||1),d:cap,q});
        else list.push({x,n:norm(rot(q.R,[u[0]/h[0],ball?u[1]/h[1]:0,u[2]/h[2]])),d:Math.min(side,.05),q});
        continue;
      }
      for(const[cx,cy,cz,ex,ey,ez]of partsOf(q.type)){
        const p=[l[0]-cx,l[1]+h[1]-cy,l[2]-cz],e=[ex,ey,ez];
        if(Math.abs(p[0])>=ex||Math.abs(p[1])>=ey||Math.abs(p[2])>=ez)continue;
        let ax=0,best=1e9;for(let i=0;i<3;i++){const m=e[i]-Math.abs(p[i]);if(m<best){best=m;ax=i}}
        let side=Math.sign(p[ax])||1;
        if(e[ax]<.05){const m=inv(q.R,sub(c,com(q))),at=m[ax]+(ax===1?h[1]:0)-[cx,cy,cz][ax];side=Math.sign(at)||1;best=e[ax]-side*p[ax]} // thin part: stay on the side you came from
        list.push({x,n:mul(q.R[ax],side),d:best,q});break;
      }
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
    if(rest>.001){const share=k.q&&!wheeled(k.q)&&!(k.q.asleep>.6)?.5:1;c=add(c,mul(k.n,rest*share*.8));done.push(k)}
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
    const still=q&&!wheeled(q)&&q.asleep>.6; // something at rest counts as solid until it is hit hard
    if(q&&!still)vp=sub(vp,add(q.v,cross(q.w,r2)));
    const vn=dot(vp,k.n);if(vn>=0)continue;
    if(still&&vn<-.9){wake(q);q.v=[0,0,0];q.w=[0,0,0]}
    const share=q&&!wheeled(q)&&!(q.asleep>.6);
    const impulse=(dir,j)=>{
      o.v=add(o.v,mul(dir,j));o.w=add(o.w,mul(cross(rv,dir),j/I));
      if(share){q.v=sub(q.v,mul(dir,j*.7));q.w=sub(q.w,mul(cross(r2,dir),j*.7/inertia(q)));}
    };
    const rn=cross(rv,k.n),j=-(1+(vn<-1.2?.25:0))*vn/(1+dot(rn,rn)/I);
    impulse(k.n,j);
    const vt=sub(vp,mul(k.n,vn)),vl=len(vt);
    if(vl>1e-4){const t=mul(vt,-1/vl),rt=cross(rv,t);impulse(t,Math.min(vl/(1+dot(rt,rt)/I),j*.8))}
    if(it===0&&vn<-1.4)sfx('pat');
  }
  if(list.length){
    depenetrate(o,list);o.ground=true;
    const round=o.type==='barrel'||o.type==='trash'||o.type==='apple';o.v=mul(o.v,Math.exp(-(round?.3:1.5)*dt));o.w=mul(o.w,Math.exp(-(round?.4:2.5)*dt));
    o.asleep=len(o.v)<.12&&len(o.w)<.5?(o.asleep||0)+dt:0;
    if(o.asleep>.6){o.v=[0,0,0];o.w=[0,0,0]}
  }else{o.ground=false;o.asleep=0}
  const sp=len(o.v);if(sp>7)o.v=mul(o.v,7/sp);
  const ws=len(o.w);if(ws>15)o.w=mul(o.w,15/ws);
}
// the cart rolls on casters: it stays level, can yaw, and keeps its momentum
const walls=o=>{const a=aabb(o);a.min[1]=Math.max(a.min[1],o.p[1]+.14);return groundY(o.p[2],o.p[0])>o.p[1]+.14||SOLID.some(b=>overlap(a,b))};
function stepCart(o,dt,drive){
  const kart=isKart(o),nf=floorNormal(o.p[0],o.p[2]),sloped=nf[1]<.995,wasY=o.p[1];
  if(kart){
    const f=rot(o.R,[0,0,-1]),n=Math.hypot(f[0],f[2])||1,fx=f[0]/n,fz=f[2]/n;
    let v=o.v[0]*fx+o.v[2]*fz; // tyres grip: no sideways sliding
    if(o.ground){
      const gas=drive?drive.gas:0;
      if(gas)v+=gas*(gas*v<0?10:5)*dt;else v*=Math.exp(-1.2*dt);
      v+=GRAV*.45*(nf[0]*fx+nf[2]*fz)*dt;
      v=clamp(v,-2.8,8);if(!gas&&Math.abs(v)<.06&&!sloped)v=0;
      o.v[0]=fx*v;o.v[2]=fz*v;
      o.w[1]=drive?-drive.steer*2*clamp(v/1.2,-1,1):0;
    }
    o.speed=v;
  }
  const ramp=!kart&&o.ground&&sloped;
  if(ramp){o.v[0]+=GRAV*nf[0]*.7*dt;o.v[2]+=GRAV*nf[2]*.7*dt}
  if(o.ground&&!kart){const f=Math.exp(-(ramp?.08:.6)*dt);o.v[0]*=f;o.v[2]*=f;if(!ramp&&Math.hypot(o.v[0],o.v[2])<.04)o.v[0]=o.v[2]=0}
  o.v[2]=clamp(o.v[2],kart?-8.5:-5,kart?8.5:5);
  // settle upright after being carried around
  const yaw=yawOf(o.R),Y=yawM(yaw),k=1-Math.exp(-7*dt),pivot=[...o.p];
  const up=o.ground?nf:[0,1,0];
  const x=norm(sub(Y[0],mul(up,dot(Y[0],up)))),T=[x,up,cross(x,up)];
  o.R=ortho(o.R.map((v,i)=>add(v,mul(sub(T[i],v),k))));o.p=pivot;
  // casters: one end (whichever is closer) swings round to lead
  const speed=Math.hypot(o.v[0],o.v[2]);
  if(!kart&&o.ground&&speed>.25){
    let off=Math.atan2(o.v[0],o.v[2])-yaw;off=Math.atan2(Math.sin(off),Math.cos(off));
    if(Math.abs(off)>Math.PI/2)off-=Math.sign(off)*Math.PI;
    o.w[1]+=off*Math.min(speed,3)*2.2*dt;
    if(ramp)o.w[1]+=Math.sin(o.p[2]*2.3)*.5*dt; // wobbly wheels on the way down
  }
  if(Math.abs(o.w[1])>.01){
    const old=o.R,oc=com(o);o.R=spin(o.R,[0,o.w[1],0],dt);setCom(o,oc);
    if(walls(o)){o.R=old;setCom(o,oc);o.w[1]*=-.3}
  }
  o.w=[0,o.w[1]*(kart?1:Math.exp(-1.8*dt)),0];
  o.v[1]-=GRAV*dt;o.p=[o.p[0],o.p[1]+o.v[1]*dt,o.p[2]];
  for(const i of[0,2]){
    const n=Math.max(1,Math.ceil(Math.abs(o.v[i]*dt)/.05));
    for(let j=0;j<n;j++){
      const old=[...o.p],was=walls(o);o.p[i]+=o.v[i]*dt/n;
      if(!was&&walls(o)){o.p=old;if(Math.abs(o.v[i])>.5){sfx('bump');if((inCart()||inKart())===o)haptic(1,.6,50)}o.v[i]*=-.2;break}
    }
  }
  const gy=groundY(o.p[2],o.p[0]);
  // keeping the upward speed from a ramp is what makes it jump off the end
  if(o.p[1]<=gy+.001||(o.ground&&o.p[1]-gy<.08&&o.v[1]<=0)){o.p[1]=gy;o.v[1]=o.ground?clamp((gy-wasY)/dt,0,3):0;o.ground=true}else o.ground=false;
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
  if(wheeled(o)){
    o.v[0]=clamp(dv[0],-3.5,3.5);o.v[2]=clamp(dv[2],-3.5,3.5);
    o.w[1]=clamp((rv[2]*dv[0]-rv[0]*dv[2])*1.6,-2.5,2.5);
  }else{
    o.v=add(o.v,mul(dv,.7));o.w=add(o.w,mul(cross(rv,dv),.35/inertia(o)));
  }
}
const nearest=(o,p)=>{ori(o);const l=toLocal(o,p);let best,bd=1e9;
  for(const[x,y,z,ex,ey,ez]of partsOf(o.type)){const q=[clamp(l[0],x-ex,x+ex),clamp(l[1],y-ey,y+ey),clamp(l[2],z-ez,z+ez)],d=len(sub(q,l));if(d<bd){bd=d;best=q}}
  return toWorld(o,best)};
// a held object follows the hand, position and rotation
function carry(o,h,target,rotH,dt){
  const before=com(o),Rb=o.R;
  o.R=ortho(h.rel.map(v=>rot(rotH,v)));setCom(o,add(target,rot(rotH,h.off)));
  for(let i=0;i<3;i++){const l=contacts(o).filter(k=>!k.q);if(!l.length)break;depenetrate(o,l)}
  let v=mul(sub(com(o),before),1/dt),w=mul(add(add(cross(Rb[0],o.R[0]),cross(Rb[1],o.R[1])),cross(Rb[2],o.R[2])),.5/dt);
  const sp=len(v);if(sp>5)v=mul(v,5/sp);
  o.v=add(mul(o.v,.5),mul(v,.5));o.w=add(mul(o.w,.5),mul(w,.5));o.ground=false;wake(o);
  if(wheeled(o))o.pushed=true;
  o.trail=o.trail||[];o.trail.push(v);if(o.trail.length>14)o.trail.shift();
}
function release(o){
  const t=o.trail||[];let best=[0,0,0];
  for(let i=0;i<t.length;i++){const w=t.slice(i,i+3),v=mul(w.reduce(add,[0,0,0]),1/Math.max(3,w.length));if(len(v)>len(best))best=v}
  if(len(best)>.5){o.v=mul(best,1.35);const sp=len(o.v);if(sp>6)o.v=mul(o.v,6/sp);o.noPush=.5}
  o.trail=[];wake(o);
}
function free(type,p){const a=aabb({type,p});
  return !SOLID.some(b=>overlap(a,b))&&!S.objs.some(q=>overlap(a,aabb(q)))}
function spawn(type){
  if(type==='cart'||type==='kart')S.objs=S.objs.filter(o=>o.type!==type);
  if(!isNpc(type)&&S.objs.length>=12)S.objs.splice(S.objs.findIndex(o=>!wheeled(o)&&!o.equipped),1);
  const f=norm([S.fwd[0],0,S.fwd[2]]),d=PROPS[type];
  const want=add(S.head,mul(f,0.55+d.hz));
  let best=null,bd=1e9;
  const clear=p=>{for(let i=1;i<8;i++){const q=add(S.head,mul(sub([p[0],p[1]+d.h/2,p[2]],S.head),i/8));if(SOLID.some(b=>[0,1,2].every(k=>q[k]>b.min[k]&&q[k]<b.max[k])))return false}return true};
  for(let x=Math.max(X0+.1,want[0]-2.5);x<Math.min(X1,want[0]+2.5);x+=.12)for(let z=Math.max(Z0+.1,want[2]-2.5);z<Math.min(Z3,want[2]+2.5);z+=.12){
    const reach=Math.hypot(x-want[0],z-want[2]);if(reach>=bd)continue;
    if(Math.abs(x-S.head[0])<d.hx+.22&&Math.abs(z-S.head[2])<d.hz+.22)continue;
    // rest on the highest ground under the footprint
    const p=[x,groundY(z-d.hz,x)+.02,z];
    if(free(type,p)&&clear(p)){bd=reach;best=p}
  }
  if(!best)return false;
  if(isNpc(type)){
    if(S.npcs.length>=5)S.npcs.shift();
    const n=makeNpc(best,Math.atan2(S.head[0]-best[0],S.head[2]-best[2])+Math.PI);n.kind=type;S.npcs.push(n);
  }else S.objs.push(ori({type,p:best,v:[0,0,0],id:newId(),stamp:0}));sfx('spawn');return true;
}

// ---------- monki: the player's own body as a ragdoll ----------
// particles: 0 head, 1 chest, 2 hips, 3/4 shoulder sockets, 9/10 to 5/6 upper arms, 12/13 to 14/15 forearms, 7/8 hands
const REST=[[0,.8,0],[0,.55,.06],[0,.25,.13],[-.18,.6,0],[.18,.6,0],[-.24,.32,-.06],[.24,.32,-.06],[-.265,.045,-.145],[.265,.045,-.145],[-.18,.6,0],[.18,.6,0],[0,.67,0],
  [-.24,.32,-.06],[.24,.32,-.06],[-.255,.125,-.12],[.255,.125,-.12]];
const RADII=[.11,.12,.11,.07,.07,.055,.055,.06,.06,.055,.055,.05,.055,.055,.048,.048];
const BONES=[[0,1],[1,2],[1,3],[1,4],[3,4],[0,3],[0,4],[2,3],[2,4],[9,5],[12,14],[10,6],[13,15],[11,0]];
// places an arm can come apart: [body side, far side, bit]. 2/4 shoulder, 8/16 elbow, 32/64 wrist
const JOINTS=[[3,9,2],[4,10,4],[5,12,8],[6,13,16],[14,7,32],[15,8,64]];
// PART: the breaks that separate a particle from the body. JOINT: what tears when you pull on it
const PART=[1,0,0,0,0,2,4,42,84,2,4,1,10,20,10,20];
const JOINT=[1,0,0,0,0,2,4,32,64,2,4,1,8,16,8,16];
const LIMITS=[[0,2,.5],[5,2,.2],[6,2,.2],[7,1,.22],[8,1,.22],[5,6,.22],[0,7,.2],[0,8,.2]]; // minimum gaps stop it folding into itself
function makeNpc(at,yaw){
  const Y=yawM(yaw),p=REST.map(q=>add(at,rot(Y,q)));
  return{id:newId(),stamp:0,p,prev:p.map(q=>[...q]),limp:false,off:0,hb:rot(Y,[0,0,1]),len:BONES.map(([a,b])=>len(sub(REST[a],REST[b]))),wrist:len(sub(REST[14],REST[7]))};
}
// is particle i part of a piece that has been pulled off?
const loose=(n,i)=>!!(PART[i]&n.off);
// height of whatever is under (x,z): floor, ramp, desk, table...
function supportY(x,z,y){
  let h=groundY(z,x);
  for(const b of SOLID)if(x>b.min[0]&&x<b.max[0]&&z>b.min[2]&&z<b.max[2]&&b.max[1]<=y+.05&&b.max[1]>h)h=b.max[1];
  return h;
}
// a standing pose near where the body is lying, clear of walls
function standPose(n){
  const hips=n.p[2],side=sub(n.p[4],n.p[3]);
  const yaw=Math.hypot(side[0],side[2])>.1?Math.atan2(-side[2],side[0]):yawOf(yawM(0));
  const toward=S.head?Math.atan2(S.head[0]-hips[0],S.head[2]-hips[2])+Math.PI:yaw;
  for(const[dx,dz]of[[0,0],[.3,0],[-.3,0],[0,.3],[0,-.3],[.5,.5],[-.5,-.5],[.5,-.5],[-.5,.5]])for(const a of[yaw,toward,yaw+1.57,yaw-1.57]){
    const Y=yawM(a),x=hips[0]+dx,z=hips[2]+dz,off=rot(Y,REST[2]);
    const base=[x-off[0],supportY(x,z,hips[1]),z-off[2]],pose=REST.map(q=>add(base,rot(Y,q)));
    if(pose.every((q,i)=>!SOLID.some(b=>[0,1,2].every(k=>q[k]>b.min[k]-.02&&q[k]<b.max[k]+.02))))return{pose,hb:rot(Y,[0,0,1])};
  }
  return null;
}
// lie still for a moment, then get back up. No head, no getting up.
function recover(n,dt){
  const held=S.hands.some(h=>h.npc&&h.npc.n===n&&!loose(n,h.npc.i));
  if(!n.limp||held||(n.off&1)||headShot(n)){n.still=0;n.rise=null;return}
  if(n.rise){
    n.rise.t=Math.min(1,n.rise.t+dt/1.1);const e=n.rise.t*n.rise.t*(3-2*n.rise.t);
    n.p.forEach((q,i)=>{if(loose(n,i))return;n.p[i]=add(n.rise.from[i],mul(sub(n.rise.to[i],n.rise.from[i]),e));n.prev[i]=[...n.p[i]]});
    if(n.rise.t>=1){n.limp=false;n.rise=null;n.hb=n.hbTo;n.still=0}
    return;
  }
  // "lying still" means not getting anywhere; a joint may still be twitching against the floor
  if(!n.still||!n.mark||len(sub(n.p[2],n.mark))>.15){n.mark=[...n.p[2]];n.still=dt}else n.still+=dt;
  if(n.still>(n.angry>0||n.scared>0?.7:2.5)){
    const target=standPose(n);
    if(target){n.rise={t:0,from:n.p.map(q=>[...q]),to:target.pose};n.hbTo=target.hb;sfx('pat')}
    else n.still=0;
  }
}
// ---------- skeleton ----------
const HEAD_TURN=1.3; // about 75 degrees each way, then it sticks
function torsoFrame(n){
  const p=n.p,up=norm(sub(p[1],p[2])),raw=sub(p[4],p[3]),side=norm(sub(raw,mul(up,dot(raw,up))));
  return[side,up,cross(side,up)]; // columns: right, up, back
}
function headAxes(n){
  const gone=n.off&1,y=norm(sub(n.p[0],n.p[gone?11:1])),F=torsoFrame(n),back=gone?n.hb||F[2]:n.limp?F[2]:n.hb||F[2];
  let z=norm(sub(back,mul(y,dot(back,y))));const t=n.twist||0;
  z=add(mul(z,Math.cos(t)),mul(cross(y,z),Math.sin(t)));
  return[cross(y,z),y,z];
}
// turning the hand that holds the head turns the head, as far as a neck goes
function twistHead(g,rotH,i,dt){
  const F=torsoFrame(g.n),v=rotH[2],x=dot(v,F[0]),z=dot(v,F[2]);
  if(Math.hypot(x,z)<.3){g.ang=undefined;return}
  const a=Math.atan2(x,z);
  if(g.ang!==undefined){
    let d=a-g.ang;d=Math.atan2(Math.sin(d),Math.cos(d));
    const want=(g.n.twist||0)+d;g.n.twist=clamp(want,-HEAD_TURN,HEAD_TURN);
    if(Math.abs(want)>HEAD_TURN&&Math.abs(d)>.005)haptic(i,.5,20);
  }
  g.ang=a;
}
// swing direction d back inside a cone of half-angle max around axis
function cone(d,axis,max){
  const l=len(d),u=norm(d),c=dot(u,axis);
  if(c>=Math.cos(max)||l<1e-5)return d;
  let side=sub(u,mul(axis,c));if(len(side)<1e-4)side=cross(axis,[1,0,0]);
  return mul(add(mul(axis,Math.cos(max)),mul(norm(side),Math.sin(max))),l);
}
const TORSO=[1,2,3,4],restFrame=(()=>{const n={p:REST},F=torsoFrame(n),c=mul(TORSO.reduce((a,i)=>add(a,REST[i]),[0,0,0]),.25);
  return{off:TORSO.map(i=>inv(F,sub(REST[i],c))),neck:norm(inv(F,sub(REST[0],REST[1])))}})();
function skeleton(n,pins){
  const p=n.p;
  // corrections must not turn into speed, or a lying body creeps off on its own
  const shift=(i,d)=>{p[i]=add(p[i],d);n.prev[i]=add(n.prev[i],mul(d,.5))};
  // the ribcage is one solid piece: it can't fold, twist or turn inside out
  {const F=torsoFrame(n),w=TORSO.map(i=>pins.has(i)?20:1),sum=w.reduce((a,b)=>a+b);
    let c=[0,0,0];TORSO.forEach((i,k)=>c=add(c,mul(sub(p[i],rot(F,restFrame.off[k])),w[k]/sum)));
    TORSO.forEach((i,k)=>{if(!pins.has(i))shift(i,sub(add(c,rot(F,restFrame.off[k])),p[i]))})}
  const F=torsoFrame(n);
  // move a joint and everything below it; if a hand is holding that part, the body comes to the hand instead
  const move=(to,id,chain)=>{
    const d=mul(sub(to,p[id]),.7);if(len(d)<1e-4)return;
    // the rest of the body gives way the other way, so bending a joint never pushes the whole monki along
    const rest=[];p.forEach((q,i)=>{if(!chain.includes(i)&&!loose(n,i)&&!(i===11&&!(n.off&1)))rest.push(i)});
    const held=chain.some(i=>pins.has(i)),k=held?0:rest.length/(rest.length+chain.length);
    for(const i of chain)if(!pins.has(i))shift(i,mul(d,k));
    for(const i of rest)if(!pins.has(i))shift(i,mul(d,k-1));
  };
  if(!(n.off&1))move(add(p[1],cone(sub(p[0],p[1]),norm(rot(F,restFrame.neck)),.7)),0,[0,11]);
  for(const[s_,el,wr,socket,top,elbow,e2,wrist,hand]of[[-1,8,32,3,9,5,12,14,7],[1,16,64,4,10,6,13,15,8]]){
    const sh=s_<0?2:4;
    if(!(n.off&sh))move(add(p[top],cone(sub(p[elbow],p[top]),norm(rot(F,[s_*.45,-.35,-.8])),2.1)),elbow,
      [elbow,...(n.off&el?[]:[e2,wrist,...(n.off&wr?[]:[hand])])]);
    if(!(n.off&el)){
      const u=norm(sub(p[elbow],p[top])),d=sub(p[wrist],p[e2]),l=len(d),dn=norm(d);
      // a hinge: bends up to about 140 degrees, forwards only
      let f=mul(F[2],-1);f=sub(f,mul(u,dot(f,u)));if(len(f)<.2){f=sub(F[1],mul(u,dot(F[1],u)))}f=norm(f);
      let out;
      if(n.off&sh)out=cone(d,u,2.4);
      else{const bend=clamp(Math.atan2(dot(dn,f),dot(dn,u)),0,2.4),side=cross(u,f),lean=clamp(dot(dn,side),-.35,.35);
        out=mul(norm(add(add(mul(u,Math.cos(bend)),mul(f,Math.sin(bend))),mul(side,lean))),l)}
      move(add(p[e2],out),wrist,[wrist,...(n.off&wr?[]:[hand])]);
      if(!(n.off&wr))move(add(p[wrist],cone(sub(p[hand],p[wrist]),norm(sub(p[wrist],p[e2])),1)),hand,[hand]);
    }
  }
}

function stepNpc(n,dt){
  if(!n.limp)n.twist=(n.twist||0)*Math.exp(-3*dt);
  if(!n.limp&&!n.off)return; // standing, nothing loose
  recover(n,dt);
  // while standing or getting up, the body is posed and only pulled-off arms stay floppy
  const posed=!n.limp||!!n.rise,keep=posed?n.p.map((q,i)=>loose(n,i)?null:[...q]):null;
  if(posed&&!n.off)return;
  const pins=new Map();if(keep)keep.forEach((q,i)=>{if(q)pins.set(i,q)});for(const h of S.hands)if(h.npc&&h.npc.n===n&&!(keep&&keep[h.npc.i]))pins.set(h.npc.i,h.npc.at);
  const carts=[];for(const o of S.objs)if(o.type==='cart')for(const c of PROPS.cart.col)carts.push({o,b:box(c[0]-c[3],c[1]-c[4],c[2]-c[5],c[0]+c[3],c[1]+c[4],c[2]+c[5])});
  const lo=[0,1,2].map(k=>Math.min(...n.p.map(q=>q[k]))-.5),hi=[0,1,2].map(k=>Math.max(...n.p.map(q=>q[k]))+.5);
  const near=SOLID.filter(b=>[0,1,2].every(k=>lo[k]<b.max[k]&&hi[k]>b.min[k])).map(b=>({b,o:null})).concat(carts);
  const sub_=4,h=dt/sub_;
  if(!(n.off&1))n.p[11]=add(n.p[0],mul(norm(sub(n.p[1],n.p[0])),.13));
  for(let s_=0;s_<sub_;s_++){
    n.p.forEach((p,i)=>{
      let v=mul(sub(p,n.prev[i]),.995);const l=len(v);if(l>.1)v=mul(v,.1/l);
      n.prev[i]=[...p];n.p[i]=add(add(p,v),[0,-GRAV*h*h,0]);
    });
    for(const[i,t]of pins){const d=sub(t,n.p[i]),l=len(d);n.p[i]=add(n.p[i],mul(d,Math.min(1,.12/(l||1))))}
    for(let it=0;it<10;it++){
      const link=(a,b,d,onlyPush)=>{
        const v=sub(n.p[b],n.p[a]),l=len(v)||1e-4;if(onlyPush&&l>=d)return;
        const wa=pins.has(a)?0:1,wb=pins.has(b)?0:1;if(!wa&&!wb)return;
        const k=(l-d)/l/(wa+wb);n.p[a]=add(n.p[a],mul(v,k*wa));n.p[b]=sub(n.p[b],mul(v,k*wb));
      };
      BONES.forEach(([a,b],i)=>{
        if(n.off&1&&a===0||b===11)return;           // neck is gone
        if(a===11&&!(n.off&1))return;
        if(a===0&&(b===3||b===4))return;    // the neck is a ball joint, not a brace
        link(a,b,n.len[i]);
      });
      for(const[a,b,bit]of JOINTS)if(!(n.off&bit))link(a,b,bit>16?makeNpc([0,0,0],0).wrist:0);
      for(const[a,b,d]of LIMITS)if(!(n.off&(PART[a]|PART[b])))link(a,b,d,true);
      skeleton(n,pins);
      n.p.forEach((p,i)=>{
        const r_=RADII[i],was=[...p],gy=groundY(p[2],p[0]);
        if(p[1]<gy+r_)p[1]=gy+r_;
        for(const c of near)hitTest(p,r_,c);
        if(len(sub(p,was))>1e-5)n.prev[i]=add(n.prev[i],mul(sub(p,n.prev[i]),it===9?.12:0)); // friction
      });
    }
  }
  // a body that has come down settles instead of twitching and sliding around
  if(!posed&&!pins.size&&n.p[2][1]-groundY(n.p[2][2],n.p[2][0])<.6&&len(sub(n.p[2],n.prev[2]))*sub_/dt<1.8)
    n.p.forEach((q,i)=>{if(!loose(n,i))n.prev[i]=add(n.prev[i],mul(sub(q,n.prev[i]),.2))});
  if(keep)keep.forEach((q,i)=>{if(q){n.p[i]=q;n.prev[i]=[...q]}});
  if(!(n.off&1))n.p[11]=add(n.p[0],mul(norm(sub(n.p[1],n.p[0])),.13));
}
// knock a monki over: part i gets velocity v (m/s), nearby parts get some of it
function hitNpc(n,i,v,dt){
  if(!S.npcs.includes(n)){ // another player's monki: take it over
    if(S.npcs.length>=8)return n;
    n={id:n.id,stamp:n.stamp+1,p:n.p.map(q=>[...q]),prev:n.p.map(q=>[...q]),limp:n.limp,off:n.off,gone:n.gone,wounds:n.wounds&&[...n.wounds],hb:n.hb,kind:n.kind,len:makeNpc([0,0,0],0).len,wrist:makeNpc([0,0,0],0).wrist};S.npcs.push(n);
  }
  if(!loose(n,i)||(n.off&1)){n.limp=true;n.still=0;n.rise=null}
  if(v)provoke(n);
  if(v){const sp=len(v);if(sp>6)v=mul(v,6/sp);
    n.p.forEach((q,j)=>{const k=j===i?1:Math.max(0,.6-len(sub(q,n.p[i])));n.prev[j]=sub(n.prev[j],mul(v,k*dt/4))})}
  return n;
}
const allNpcs=()=>{const mine=new Set(S.npcs.map(n=>n.id)),out=[...S.npcs];
  if(S.level==='lobby')for(const p of NET.peers.values())for(const n of p.npcs||[])if(!mine.has(n.id)){mine.add(n.id);out.push(n)}
  return out};
// closest body part to point p, counting arms and spine along their whole length
function npcTouch(p){
  let best=null;
  for(const n of allNpcs())for(const[a,b]of[[0,0],[0,1],[1,2],[1,3],[1,4],[9,5],[12,14],[7,7],[10,6],[13,15],[8,8],[11,0]]){
    const u=sub(n.p[b],n.p[a]),t=a===b?0:clamp(dot(sub(p,n.p[a]),u)/(dot(u,u)||1),0,1),q=add(n.p[a],mul(u,t));
    const i=t<.5?a:b,d=len(sub(p,q))-RADII[i],score=d-(JOINT[i]>16?.07:JOINT[i]>1?.05:0); // arms win ties with the body, hands win over wrists
    if(!best||score<best.score)best={n,i,d,score};
  }
  return best;
}

// run over at speed: every joint breaks at once and the pieces fly apart
const PIECES=[[0,11],[1,2,3,4],[9,5],[10,6],[12,14],[13,15],[7],[8]];
function explode(n,drive,dt){
  n.off=127;n.limp=true;n.still=0;n.rise=null;n.cool=.8;
  const spread=k=>(Math.random()-.5)*k;
  for(const piece of PIECES){
    const v=[drive[0]*.6+spread(5),2+Math.random()*2.5,drive[2]*.6+spread(5)];
    for(const i of piece)n.prev[i]=sub(n.p[i],mul(v,dt/4));
  }
  for(let i=0;i<40;i++)S.bits.push({p:add(n.p[1],[spread(.2),spread(.3),spread(.2)]),v:[spread(5)+drive[0]*.3,1+Math.random()*4,spread(5)+drive[2]*.3],
    t:.6+Math.random()*.7,size:.012+Math.random()*.025,hot:i<12});
  sfx('boom');
}

// ---------- brains: monki runs away, monker fights back ----------
function provoke(n){
  if(n.kind==='monker')n.angry=20;else n.scared=7;
}
const ARMS=[{bit:2|8|32,shoulder:9,elbow:5,e2:12,wrist:14,hand:7},{bit:4|16|64,shoulder:10,elbow:6,e2:13,wrist:15,hand:8}];
function canStand(x,z,y){
  return x>X0+.3&&x<X1-.3&&z>Z0+.3&&z<Z3-.3&&!SOLID.some(b=>x>b.min[0]-.24&&x<b.max[0]+.24&&z>b.min[2]-.24&&z<b.max[2]+.24&&b.max[1]>y+.15&&b.min[1]<y+.85);
}
function hurt(from){
  S.hp=Math.max(0,S.hp-10);sfx('punch');haptic(0,1,150);haptic(1,1,150);
  const d=norm([S.head[0]-from[0],0,S.head[2]-from[2]]);
  if(!inCart()&&!inKart()){S.vel=[d[0]*3.2,2.2,d[2]*3.2];S.kb=.35;S.hist=[];S.wasPush=false;for(const h of S.hands){h.touch=false;h.p=null;h.obj=null}}
  if(S.hp<=0){ // knocked out: wake up back at the start
    S.hp=100;S.ko=3;S.started=false;S.vel=[0,0,0];S.kb=0;for(const n of S.npcs){n.angry=0;n.punch=null}sfx('boom');
  }
}
// the ban hammer sends players flying. It does no damage.
function knocked(v){
  if(inCart()||inKart())return;
  S.vel=[v[0],v[1],v[2]];S.kb=.6;S.hist=[];S.wasPush=false;for(const h of S.hands){h.touch=false;h.p=null;h.obj=null}
  sfx('boom');haptic(0,1,200);haptic(1,1,200);
}
function brain(n,dt){
  if(n.limp||(n.off&1))return void(n.punch=null);
  const monker=n.kind==='monker',hips=n.p[2];
  const dx=S.head[0]-hips[0],dz=S.head[2]-hips[2],dist=Math.hypot(dx,dz);
  if(n.angry>0){n.angry-=dt;if(dist>30)n.angry=0}
  if(n.scared>0)n.scared-=dt;
  const mood=monker?n.angry>0:n.scared>0;
  if(!mood&&!n.busy)return;
  let a=Math.atan2(n.hb[0],n.hb[2]); // the way its back points
  const Y0=yawM(a),off=rot(Y0,REST[2]);
  let x=hips[0]-off[0],z=hips[2]-off[2],y=groundY(z,x),speed=0;
  if(mood){
    let dir=monker?Math.atan2(dx,dz):Math.atan2(-dx,-dz);
    if(!monker||dist>.62){ // walk, steering round whatever is in the way
      speed=monker?1.8:2.5;
      for(const turn of[0,.6,-.6,1.2,-1.2,1.9,-1.9,2.6]){
        const t=dir+turn*(n.side||1),nx=x+Math.sin(t)*speed*dt,nz=z+Math.cos(t)*speed*dt;
        if(canStand(nx+Math.sin(t)*.2,nz+Math.cos(t)*.2,y)&&canStand(nx,nz,y)){x=nx;z=nz;dir=t;break}
        if(turn===2.6){speed=0;n.side=-(n.side||1)}
      }
    }
    let diff=dir+Math.PI-a;diff=Math.atan2(Math.sin(diff),Math.cos(diff));a+=clamp(diff,-9*dt,9*dt);
    y=groundY(z,x);
  }
  n.busy=mood; // one last frame after calming down puts it back in its resting pose
  n.walk=(n.walk||0)+speed*dt*6;
  const Y=yawM(a),base=[x,y,z],pose=REST.map(q=>add(base,rot(Y,q))),front=rot(Y,[0,0,-1]);
  if(speed){ARMS.forEach((m,k)=>{const sw=Math.sin(n.walk+k*Math.PI)*.11,up=Math.max(0,Math.cos(n.walk+k*Math.PI))*.06;
    for(const i of[m.hand,m.wrist])pose[i]=add(pose[i],add(mul(front,sw),[0,up,0]))})}
  if(monker&&mood){
    // guard up, then jab with whichever hand is still attached
    n.cool2=(n.cool2||0)-dt;
    const have=ARMS.filter(m=>!(n.off&m.bit));
    if(!n.punch&&dist<.8&&Math.abs(S.head[1]-y-.7)<.8&&n.cool2<=0&&have.length){n.turnHand=!n.turnHand;n.punch={t:0,m:have[n.turnHand&&have.length>1?1:0],done:false};sfx('pat')}
    for(const m of have){
      let hand=add(pose[m.shoulder],add(mul(front,.17),[0,-.04,0]));
      if(n.punch&&n.punch.m===m){
        const reach=sub(add(S.head,[0,-.08,0]),pose[m.shoulder]),goal=add(pose[m.shoulder],mul(norm(reach),Math.min(.62,len(reach))));
        hand=add(hand,mul(sub(goal,hand),Math.sin(Math.PI*Math.min(1,n.punch.t/.45))));
      }
      const elbow=add(mul(add(pose[m.shoulder],hand),.5),[0,-.1,0]);
      pose[m.hand]=hand;pose[m.elbow]=pose[m.e2]=elbow;pose[m.wrist]=add(elbow,mul(sub(hand,elbow),.8));
    }
    if(n.punch){
      n.punch.t+=dt;
      if(!n.punch.done&&n.punch.t>.22){n.punch.done=true;if(dist<1&&!(n.off&n.punch.m.bit)&&len(sub(pose[n.punch.m.hand],S.head))<.5)hurt(hips)}
      if(n.punch&&n.punch.t>.45){n.punch=null;n.cool2=.7}
    }
  }
  n.hb=rot(Y,[0,0,1]);
  n.p.forEach((q,i)=>{if(loose(n,i))return;n.p[i]=pose[i];n.prev[i]=[...pose[i]]});
}

// ---------- pulling pieces off ----------
function rip(n,part){
  if(n.off&part)return false;
  n.off|=part;n.limp=true;n.still=0;n.rise=null;sfx('rip');provoke(n);return true;
}
// yank a held head or arm, or hold two bits of one monki and pull them apart
function checkRip(h,i,hv,dt){
  const g=h.npc,{n,i:k}=g,part=JOINT[k];
  g.age=(g.age||0)+dt;
  g.vel=g.vel||[];g.vel.push(hv);if(g.vel.length>4)g.vel.shift();
  const speed=len(g.vel.reduce(add,[0,0,0]))/g.vel.length;
  if(part&&!loose(n,k)&&g.age>.12&&speed>(part===1?1.6:1.25)&&rip(n,part)){haptic(i,1,90);return}
  const other=S.hands[1-i].npc;
  if(!other||other.n!==n){g.gap=null;return}
  const can=p=>p&&!(n.off&p)?p:0,piece=Math.max(can(part),can(JOINT[other.i])); // the joint furthest out gives way
  if(!piece||JOINT[other.i]===part)return;
  const gap=len(sub(g.at,other.at));
  if(g.gap==null)g.gap=gap; // how far apart the hands were when both took hold
  if(gap>g.gap+.16&&rip(n,piece)){haptic(0,1,90);haptic(1,1,90)}
}

// ---------- weapons ----------
const MAG=15, MAGWELL=[0,.02,.085];
const hasMag=o=>o.mag!==false, roundsIn=o=>o.rounds===undefined?MAG:o.rounds;
// axes of one body shape: 'head', 'torso', or an arm segment [from,to]
function shapeOf(n,k){
  const p=n.p;
  if(k==='head'){const R=headAxes(n);
    return{c:add(p[0],mul(R[2],.01)),R,h:[.1,.1,.11],i:0}}
  if(k==='torso'){const up=norm(sub(p[1],p[2])),sr=sub(p[4],p[3]),side=norm(sub(sr,mul(up,dot(sr,up)))),back=cross(side,up);
    const y=norm(add(up,mul(back,.3))),z=norm(sub(back,mul(y,dot(back,y)))),x=cross(y,z);
    return{c:add(p[1],add(mul(y,-.06),mul(z,.01))),R:[x,y,z],h:[.18,.15,.11],i:1}}
  const[a,b,r_,i]=LIMB[k];
  let d=sub(p[b],p[a]);if(len(d)<.02)d=sub(p[a],p[k===2?14:15]); // the hand is just a knob
  const z=norm(d),ref=n.hb&&Math.abs(dot(n.hb,z))<.9?n.hb:Math.abs(z[1])<.9?[0,1,0]:[1,0,0],x=norm(cross(ref,z));
  return{c:mul(add(p[a],p[b]),.5),R:[x,cross(z,x),z],r:r_,half:len(sub(p[b],p[a]))/2,i};
}
// arm shapes: [from, to, radius, particle that stands for it]
const LIMB={0:[9,5,.065,5],1:[12,14,.058,14],2:[7,7,.065,7],3:[10,6,.065,6],4:[13,15,.058,15],5:[8,8,.065,8]};
const SHAPES=['head','torso',0,1,2,3,4,5];
// where a ray first meets a shape: {t, x, nrm} or null
function rayShape(o,d,s){
  if(s.h){
    const lo=inv(s.R,sub(o,s.c)),ld=inv(s.R,d);let t0=0,t1=1e9,ax=-1;
    for(let i=0;i<3;i++){
      if(Math.abs(ld[i])<1e-6){if(Math.abs(lo[i])>s.h[i])return null;continue}
      let a=(-s.h[i]-lo[i])/ld[i],b=(s.h[i]-lo[i])/ld[i];if(a>b)[a,b]=[b,a];
      if(a>t0){t0=a;ax=i}t1=Math.min(t1,b);if(t0>t1)return null;
    }
    const x=add(o,mul(d,t0));return{t:t0,x,nrm:ax<0?mul(d,-1):mul(s.R[ax],-Math.sign(ld[ax]))};
  }
  let best=null;
  for(let k=0;k<=6;k++){ // a capsule, as a row of balls
    const c=add(s.c,mul(s.R[2],(k/3-1)*s.half)),to=sub(c,o),m=dot(to,d),miss=dot(to,to)-m*m,r2=s.r*s.r;
    if(m<0||miss>r2)continue;
    const t=m-Math.sqrt(r2-miss);if(!best||t<best.t){const x=add(o,mul(d,t));best={t,x,nrm:norm(sub(x,c))}}
  }
  return best;
}
// ---------- bullet damage ----------
// Head and chest keep a big hole right through them. An arm piece that is shot is destroyed.
const HOLE_R=[.068,.082]; // head, chest
function torsoPose(n){
  const p=n.p,up=norm(sub(p[1],p[2])),sr=sub(p[4],p[3]),side=norm(sub(sr,mul(up,dot(sr,up)))),back=cross(side,up);
  const y=norm(add(up,mul(back,.3))),z=norm(sub(back,mul(y,dot(back,y))));
  return{at:add(p[1],add(mul(y,.3),mul(z,-.09))),R:[cross(y,z),y,z]};
}
const headPose=n=>({at:n.p[0],R:headAxes(n)});
const headShot=n=>!!(n.wounds&&n.wounds.some(w=>w.k===0));
function wound(n,k,at,dir){
  const P=k?torsoPose(n):headPose(n),r=v=>Math.round(v*1000)/1000;
  n.wounds=n.wounds||[];n.wounds.push({k,o:inv(P.R,sub(at,P.at)).map(r),d:inv(P.R,dir).map(r)});
  if(n.wounds.length>4)n.wounds.splice(n.wounds.findIndex((w,i)=>i&&w.k===n.wounds[i].k)||0,1);
}
function shootPiece(n,k,dir,dt,at){
  const shape=k==='head'?0:k==='torso'?1:-1;
  if(shape>=0){
    wound(n,shape,at,dir);
    hitNpc(n,shape,add(mul(dir,4),[0,1,0]),dt);
    burst(at,mul(dir,2.4),shape?30:48,shape?3:4.5);
    burst(at,mul(dir,-.8),14,2);
    sfx('boom');return;
  }
  const i=LIMB[k][3];
  n.gone=(n.gone||0)|(1<<k);
  // whatever was joined to the destroyed piece comes loose
  const side=k<3?0:1,seg=k%3,[top,mid,low]=side?[4,16,64]:[2,8,32],old=n.off;
  n.off|=seg===0?top|mid:seg===1?mid|low:low;
  n.limp=true;n.still=0;n.rise=null;
  const v=add(mul(dir,6),[0,1.8,0]);
  for(let q=0;q<n.p.length;q++)if(PART[q]&n.off&~old)n.prev[q]=sub(n.p[q],mul(v,dt/4));
  burst(n.p[i],mul(dir,2.7),30,3.5);
  sfx('rip');sfx('boom');
}
function burst(at,drift,count,spread,blood){
  const w=k=>(Math.random()-.5)*k;
  for(let i=0;i<count;i++)S.bits.push({p:add(at,[w(.1),w(.1),w(.1)]),v:[w(spread)+drift[0],w(spread)+1.2+drift[1],w(spread)+drift[2]],
    t:(blood?1.2:.6)+Math.random()*.7,size:blood?.008+Math.random()*.016:.012+Math.random()*.025,hot:!blood&&i<count*.25,blood});
  if(S.bits.length>260)S.bits.splice(0,S.bits.length-260);
}
function fire(o){
  if(!hasMag(o)||roundsIn(o)<=0){sfx('click');return false}
  o.rounds=roundsIn(o)-1;
  const dir=mul(o.R[2],-1),from=toWorld(o,[0,.14,-.17]);
  let dist=30,hit=null;
  for(const n of allNpcs())for(const k of SHAPES){
    if(n.gone&(1<<k)&&k!=='head'&&k!=='torso')continue;
    const s_=shapeOf(n,k),q=rayShape(from,dir,s_);
    if(q&&q.t<dist){dist=q.t;hit={n,k,i:s_.i,x:q.x,nrm:q.nrm}}
  }
  for(let t=.1;t<dist;t+=.1){const q=add(from,mul(dir,t));
    if(q[1]<groundY(q[2],q[0])||SOLID.some(b=>[0,1,2].every(k=>q[k]>b.min[k]&&q[k]<b.max[k]))){dist=t;hit=null;break}}
  if(hit){
    const n=hitNpc(hit.n,hit.i,null,1/72);provoke(n);
    if(S.set.gore){ // remember the hole in the shape's own axes, so it moves with it
      const s_=shapeOf(n,hit.k);
      if(typeof hit.k==='string'){n.holes=n.holes||[];n.holes.push({k:hit.k,l:inv(s_.R,sub(hit.x,s_.c)),drip:4});if(n.holes.length>12)n.holes.shift()}
      burst(hit.x,mul(dir,1.8),50,2.6,true);
    }
    shootPiece(n,hit.k,dir,1/72,hit.x);
  }
  S.shots.push({a:from,b:add(from,mul(dir,dist)),t:.07});sfx('shot');return true;
}
// taking the ammo out and putting it back
function takeMag(gun){
  const mag=ori({type:'ammo',p:[0,0,0],v:[0,0,0],id:newId(),stamp:0,rounds:roundsIn(gun),loading:false});
  gun.mag=false;gun.rounds=0;mag.R=gun.R.map(v=>[...v]);setCom(mag,toWorld(gun,[0,-.04,.085]));S.objs.push(mag);return mag;
}
function reload(){
  for(const h of S.hands){
    const a=h.held;if(!a||a.type!=='ammo')continue;
    let close=1e9,gun=null;
    for(const g of S.objs)if(g.type==='gun'){const d=len(sub(com(a),toWorld(g,MAGWELL)));if(d<close){close=d;gun=g}}
    if(close>.17)a.loading=true; // pulled clear, so it may go back in
    else if(close<.1&&a.loading!==false&&!hasMag(gun)){
      gun.mag=true;gun.rounds=roundsIn(a);S.objs.splice(S.objs.indexOf(a),1);h.held=null;sfx('step');haptic(S.hands.indexOf(h),.8,50);
    }
  }
}
// a fist: monker soaks up two before going down, monki drops at once
function punch(n,i,v,dt){
  sfx('punch');
  if(n.kind==='monker'&&!n.limp&&!(n.off&1)&&(n.hits=(n.hits||0)+1)%3){
    if(!S.npcs.includes(n))n=hitNpc(n,i,null,dt),n.limp=false;
    provoke(n);n.punch=null;n.cool2=.45;
    const d=norm([v[0],0,v[2]]);if(canStand(n.p[2][0]+d[0]*.3,n.p[2][2]+d[2]*.3,groundY(n.p[2][2],n.p[2][0])))
      n.p.forEach((q,k)=>{if(loose(n,k))return;n.p[k]=add(q,mul(d,.18));n.prev[k]=[...n.p[k]]});
    return;
  }
  hitNpc(n,i,add(mul(v,1.8),[0,.8,0]),dt);
}
// a swung sword or pillow knocks a monki over
function swing(o,dt){
  if(o.type!=='sword'&&o.type!=='pillow'&&o.type!=='hammer')return;
  if(o.type==='hammer'){
    const pts=[-.16,0,.16].map(x=>toWorld(o,[x,.09,-.34]));
    if(o.tips&&!(o.cool>0))for(let k=0;k<pts.length;k++){
      const v=mul(sub(pts[k],o.tips[k]),1/dt);if(len(v)<1.2||len(v)>25)continue;
      const t=npcTouch(pts[k]);
      if(t&&t.d<.1){hitNpc(t.n,t.i,add(mul(v,2.5),[0,2,0]),dt);burst(pts[k],mul(v,.3),24,3);o.cool=.4;sfx('boom');haptic(1,1,120);break}
    }
    if(o.tips&&!(o.cool>0))for(let k=0;k<pts.length;k++){
      const v=mul(sub(pts[k],o.tips[k]),1/dt);if(len(v)<1.2||len(v)>25)continue;
      const hit=[...NET.peers].find(([,p])=>len(sub(pts[k],p.h))<.3||len(sub(pts[k],add(p.h,[0,-.35,0])))<.32);
      if(hit){
        const d=norm([v[0],0,v[2]]);
        NET.knock={to:hit[0],v:n2([d[0]*7,4.5,d[2]*7]),n:newId(),left:4}; // sent a few times in case one is lost
        NET.clock=1;burst(pts[k],mul(v,.3),20,3);o.cool=.8;sfx('boom');haptic(1,1,150);break;
      }
    }
    o.tips=pts;return;
  }
  const pts=(o.type==='sword'?[-.46,-.3,-.14,.02]:[-.12,0,.12]).map(z=>toWorld(o,o.type==='sword'?[0,.025,z]:[z+.08,.065,0]));
  if(o.tips&&!(o.cool>0))for(let k=0;k<pts.length;k++){
    const v=mul(sub(pts[k],o.tips[k]),1/dt);if(len(v)<1.4||len(v)>25)continue;
    const t=npcTouch(pts[k]);
    if(t&&t.d<.04){hitNpc(t.n,t.i,mul(v,o.type==='pillow'?.8:1),dt);o.cool=.35;sfx('pat');break}
  }
  o.tips=pts;
}

// ---------- menu ----------
const MW=1,MH=.62;
function saveSettings(){try{localStorage.setItem('afterhours-settings',JSON.stringify(S.set))}catch(e){}}
try{const d=JSON.parse(localStorage.getItem('afterhours-settings'));if(d){for(const k of['rain','vol'])if(Number.isInteger(d[k]))S.set[k]=Math.max(0,Math.min(10,d[k]));S.set.gore=d.gore===true}}catch(e){}
function openMenu(mode='spawn'){
  const f=norm([S.fwd[0],0,S.fwd[2]]),m=S.menu;
  m.open=true;m.mode=mode;m.pos=sub(add(add(S.head,mul(f,.75)),[0,-.08,0]),S.rig); // kept relative to rig
  m.n=mul(f,-1);m.right=cross([0,1,0],m.n);sfx('click');
}
function menuRay(origin,dir){
  const m=S.menu,c=add(m.pos,S.rig),den=dot(dir,m.n);
  if(den>-.05)return-1;
  const t=dot(sub(c,origin),m.n)/den;if(t<0)return-1;
  const q=sub(add(origin,mul(dir,t)),c),x=dot(q,m.right),y=q[1];
  if(Math.abs(x)>MW/2)return-1;
  return buttons().findIndex(b=>Math.abs(x-b.x)<b.w/2&&Math.abs(y-b.y)<b.h/2);
}

// ---------- sitting in vehicles ----------
// the cart the player is sitting in, if any
function inCart(){
  return S.objs.find(c=>{
    if(c.type!=='cart')return false;
    const[dx,,dz]=toLocal(ori(c),S.head),feet=S.head[1]-.6-c.p[1];
    return Math.abs(dx)<.4&&Math.abs(dz)<.56&&feet>.2&&feet<.9;
  })||null;
}
function inKart(){
  return S.objs.find(c=>{
    if(!isKart(c)||S.hands.some(h=>h.held===c))return false;
    const[dx,,dz]=toLocal(ori(c),S.head),feet=S.head[1]-.6-c.p[1];
    return Math.abs(dx)<.36&&Math.abs(dz)<.46&&feet>-.05&&feet<.7;
  })||null;
}
// keep the driver in the seat and turn them with the kart
function ride(o,input,before,oldYaw){
  let turn=yawOf(o.R)-oldYaw;turn=Math.atan2(Math.sin(turn),Math.cos(turn));
  const head=add(input.head,S.rig),off=sub(head,before);
  let want=add(o.p,rot(yawM(turn),off));
  if(Math.abs(o.speed||0)>.3){ // settle into the seat
    const seat=toWorld(o,[0,0,.16]),d=[seat[0]-want[0],0,seat[2]-want[2]];
    if(Math.hypot(d[0],d[2])>.08)want=add(want,mul(d,.08));
  }
  const move=sub(want,head),Y=yawM(turn),newHead=add(head,move);
  S.rig=add(S.rig,move);S.vel=[0,Math.max(S.vel[1],-1),0];
  if(turn){ // rotate the view about your head, with your hands
    S.rig=add(S.rig,sub(rot(yawM(S.yaw),S.rawHead||[0,0,0]),rot(yawM(S.yaw+turn),S.rawHead||[0,0,0])));
    S.yaw+=turn;
  }
  for(const h of S.hands){if(h.p)h.p=add(newHead,rot(Y,sub(add(h.p,move),newHead)));h.last=null}
}
// hop out beside the vehicle, never into or through a wall
function eject(v){
  const c=com(v),inside=(p,pad)=>SOLID.some(b=>[0,1,2].every(k=>p[k]>b.min[k]-pad&&p[k]<b.max[k]+pad));
  for(const d of[.85,1.1,.7])for(const[x,z]of[[1,0],[-1,0],[0,1],[0,-1],[.8,.8],[-.8,.8],[.8,-.8],[-.8,-.8]]){
    const q=toWorld(v,[x*d,0,z*d*1.15]),floor=supportY(q[0],q[2],v.p[1]+.3),to=[q[0],floor+EYE+.05,q[2]];
    if(q[0]<X0+.25||q[0]>X1-.25||q[2]<Z0+.25||q[2]>Z3-.25)continue;
    let ok=!inside(to,.18)&&!inside([to[0],to[1]-.4,to[2]],.19);
    for(let k=1;ok&&k<8;k++)ok=!inside(add(S.head,mul(sub(to,S.head),k/8)),.02);
    if(!ok)continue;
    S.rig=add(S.rig,sub(to,S.head));S.head=to;S.vel=[0,1.2,0];S.hist=[];S.wasPush=false;
    for(const h of S.hands){h.p=null;h.touch=false;h.obj=null;h.wheel=null}
    sfx('pat');haptic(1,.7,60);return true;
  }
  return false;
}

// wheel position on the kart, and the angle of the hands around it
function turnWheel(k,input,free){
  let sum=0,count=0;
  S.hands.forEach((h,i)=>{
    const c=input.hands[i];
    if(!c||!c.grip||!free(i)){h.wheel=null;return}
    const shoulder=add(input.head,add(mul(norm([-input.fwd[2],0,input.fwd[0]]),i?.18:-.18),[0,-.2,0]));
    const at=add(add(shoulder,mul(sub(c.pos,shoulder),ARM)),S.rig),l=toLocal(k,at),WHEEL=PROPS[k.type].wheel,dx=l[0]-WHEEL[0],dy=l[1]-WHEEL[1];
    if(!h.wheel){
      if(h.prevGrip||len(sub(l,WHEEL))>.27)return;
      h.wheel={angle:Math.atan2(dy,dx),x:dx};haptic(i,.5,30);
    }
    const now=Math.atan2(dy,dx);
    if(Math.hypot(dx,dy)>.04){let d=now-h.wheel.angle;sum+=Math.atan2(Math.sin(d),Math.cos(d));count++}
    h.wheel.angle=now;
  });
  if(S.hands.some(h=>h.wheel))k.wheel=clamp((k.wheel||0)+(count?sum/count:0),-1.6,1.6);
  else k.wheel=(k.wheel||0)*.85; // springs back to straight
  return Math.abs(k.wheel)<.06?0:clamp(-k.wheel/1.2,-1,1);
}

// is world point p inside the body of vehicle v?
function inVehicle(v,p,pad){
  const l=toLocal(v,p),d=PROPS[v.type];
  return Math.abs(l[0])<d.hx+pad&&l[1]>-.05&&l[1]<d.h+.1&&Math.abs(l[2])<d.hz+pad;
}
function impacts(dt){
  const held=o=>S.hands.some(h=>h.held===o);
  const pts=o=>{const c=com(o);return[c,...points(o.type).map(a=>add(c,rot(o.R,a)))]};
  const rouse=o=>{for(const q of S.objs)if(!wheeled(q)&&len(sub(com(q),com(o)))<.8)wake(q)};
  for(const n of S.npcs)if(n.cool>0)n.cool-=dt;
  for(const v of S.objs){
    if(!wheeled(v))continue;
    ori(v);const s=Math.hypot(v.v[0],v.v[2]);if(s<.2)continue;
    for(const o of S.objs){
      if(o===v||held(o)||o.hit>0)continue;
      ori(o);if(len(sub(com(o),com(v)))>1.8)continue;
      if(v.type==='cart'&&!wheeled(o)){const l=toLocal(v,com(o));if(Math.abs(l[0])<.44&&Math.abs(l[2])<.6&&l[1]>.28&&l[1]<1.1){wake(o);continue}} // cargo
      if(!(wheeled(o)?pts(v).some(p=>inVehicle(o,p,0)):pts(o).some(p=>inVehicle(v,p,.03))))continue;
      const away=sub(com(o),com(v)),n=norm([away[0],0,away[2]]);
      if(dot(n,v.v)<=0)continue;
      if(wheeled(o)){o.v=[v.v[0]*.9,o.v[1],v.v[2]*.9];o.pushed=true;v.v[0]*=.5;v.v[2]*=.5}
      else{
        o.v=[v.v[0]*1.25+n[0]*.6,.6+s*.45,v.v[2]*1.25+n[2]*.6];o.w=mul(cross([0,1,0],v.v),2);
        for(let k=0;k<12&&pts(o).some(p=>inVehicle(v,p,0));k++)o.p=add(o.p,mul(n,.04));
        rouse(o);v.v[0]*=.93;v.v[2]*=.93;
      }
      o.hit=.25;sfx('bump');if((inCart()||inKart())===v)haptic(1,.5,40);
    }
    if(s>.5)for(const n of allNpcs()){
      if(n.cool>0)continue;
      const i=n.p.findIndex(p=>inVehicle(v,p,.05));if(i<0)continue;
      if(s>1.5&&n.off!==127){explode(hitNpc(n,i,null,dt),v.v,dt);if((inCart()||inKart())===v)haptic(1,1,120)}
      else{hitNpc(n,i,[v.v[0]*1.3,1+s*.4,v.v[2]*1.3],dt).cool=.5;sfx('punch')}
    }
  }
  for(const o of S.objs){
    if(o.hit>0)o.hit-=dt;
    if(wheeled(o))continue;
    const s=len(o.v);
    if(held(o)){ // waving something into a resting thing knocks it loose
      if(s>.2){const a=aabb(o);for(const q of S.objs)if(q!==o&&!wheeled(q)&&overlap(a,aabb(q)))wake(q)}
    }else if(s>2.2&&!(o.hit>0))for(const n of allNpcs()){
      const i=n.p.findIndex((p,j)=>len(sub(p,nearest(o,p)))<RADII[j]);if(i<0||n.cool>0)continue;
      hitNpc(n,i,mul(o.v,.8),dt).cool=.5;o.v=mul(o.v,.4);o.hit=.25;sfx('punch');break;
    }
  }
}

// ---------- simulation ----------
// input: {head:[local], fwd:[dir], hands:[{pos,aim,rot,trigger,b}|null, ...]}  hands[1] = right
function update(dt,input){
  if(!S.started){S.rig=[S.spawnAt[0]-input.head[0],EYE-input.head[1],S.spawnAt[1]-input.head[2]];S.started=true}
  S.fwd=input.fwd;
  S.head=add(input.head,S.rig);
  const startRig=[...S.rig];
  let riding=inCart()||inKart();
  const aDown=!!(input.hands[1]&&input.hands[1].a);
  if(aDown&&!S.prevA&&!S.menu.open){
    if(riding){if(eject(riding))riding=null}else unequip();
  }
  S.prevA=aDown;
  // go kart controls: right trigger drives, left trigger brakes and reverses, left stick steers
  let drive=null;
  if(riding&&isKart(riding)){
    const[lh,rh]=input.hands,free=i=>!S.hands[i].held&&!S.hands[i].npc&&!(i===1&&S.menu.open);
    const wheel=turnWheel(riding,input,free);
    drive={gas:(rh&&rh.trigger&&free(1)?1:0)-(lh&&lh.trigger&&free(0)?1:0),steer:Math.abs(input.steer||0)>.12?input.steer:wheel};
  }
  for(const v of S.objs)if(isKart(v)&&v!==riding)v.wheel=(v.wheel||0)*Math.exp(-6*dt);
  if(!drive)for(const h of S.hands)h.wheel=null;
  if(S.kb>0)S.kb-=dt;if(S.ko>0)S.ko-=dt;
  const seated=S.kb>0||drive&&(drive.gas||Math.abs(riding.speed||0)>.4); // hands cannot push you out while driving
  if(riding)for(const h of S.hands)if(h.held===riding)h.held=null;
  const right=input.hands[1];

  // menu + buttons
  const yDown=!!(input.hands[0]&&input.hands[0].b);
  if(yDown&&!S.prevY){if(S.menu.open&&S.menu.mode==='settings'){S.menu.open=false;sfx('click')}else openMenu('settings')}
  S.prevY=yDown;
  S.menu.hover=-1;
  if(right){
    const h=S.hands[1];
    if(right.b&&!h.prevB){if(S.menu.open&&S.menu.mode==='spawn'){S.menu.open=false;sfx('click')}else openMenu()}
    if(S.menu.open){
      const i=menuRay(add(right.pos,S.rig),right.aim);S.menu.hover=i;
      if(right.trigger&&!h.prevTrig&&i>=0){
        const b=buttons()[i];haptic(1,.3,25);
        if(S.menu.mode==='pc')pcPress(b);
        else if(b.set){
          if(b.set==='gore'){S.set.gore=!S.set.gore;if(!S.set.gore)S.pools=[]}else S.set[b.set]=clamp(S.set[b.set]+b.d,0,10);
          saveSettings();sfx('click')}
        else if(b.item){if(spawn(b.item)){S.hint=false;try{localStorage.setItem('afterhours-spawned','1')}catch(e){}S.menu.open=false;haptic(1,.5,60)}}
        else{S.menu.page=b.cat;sfx('click')}
      }
    }
    h.prevB=right.b;h.prevTrig=right.trigger;
  }

  // arm locomotion
  let list=solids();
  const handList=()=>list.filter(s=>!(s.o&&wheeled(s.o)&&s.o!==riding)); // a loose cart gives way, it is not a handhold
  const yawR=norm([-input.fwd[2],0,input.fwd[0]]);
  const pushes=[];
  for(let i=0;i<2;i++){
    const h=S.hands[i],c=input.hands[i];
    if(!c){h.npc=null;h.held=null;h.p=null;h.touch=false;h.draw=[0,-9,0];continue}
    const shoulder=add(input.head,add(mul(yawR,i?.18:-.18),[0,-.2,0]));
    const target=add(add(shoulder,mul(sub(c.pos,shoulder),ARM)),S.rig);
    h.right=i===1;h.curl=h.curl||[0,0];
    [c.trigger,c.grip].forEach((down,k)=>h.curl[k]+=((down?1:0)-h.curl[k])*Math.min(1,dt*18));
    h.aim=c.aim;h.rot=c.rot;h.shoulder=add(shoulder,S.rig);
    const hv=h.last?mul(sub(c.pos,h.last),1/dt):[0,0,0];h.last=[...c.pos];
    claim(target,(c.grip&&!h.prevGrip)||len(hv)>.25);
    if(h.wheel&&riding){h.prevGrip=true;h.p=[...target];h.draw=target;h.touch=false;h.prevFire=c.trigger;continue}
    // grab a monki by whatever part is under the hand
    if(c.grip&&!h.prevGrip&&!c.trigger&&!(h.held&&h.held.equipped)){
      const t=npcTouch(target);
      if(t&&t.d<.12&&!S.objs.some(o=>len(sub(target,nearest(o,target)))<Math.max(0,t.d))){
        const n=hitNpc(t.n,t.i,null,dt);for(const g of S.hands)if(g.npc&&g.npc.n===n&&g.npc.i===t.i)g.npc=null;
        h.npc={n,i:t.i,at:target};h.prevGrip=true;haptic(i,.6,40);sfx('pat');
      }
    }
    if(h.npc&&(!c.grip||!S.npcs.includes(h.npc.n)))h.npc=null;
    if(h.npc){h.npc.at=target;
      if(h.npc.i===0||h.npc.i===11){if(!(h.npc.n.off&1))twistHead(h.npc,c.rot,i,dt)}
      if(c.trigger&&!h.prevFire&&JOINT[h.npc.i]&&rip(h.npc.n,JOINT[h.npc.i]))haptic(i,1,90); // trigger tears it off
      else checkRip(h,i,hv,dt)}
    // punch: hold both triggers to make a fist, then swing
    h.fist=!!(c.trigger&&c.grip)&&!h.held&&!h.npc&&!(i===1&&S.menu.open);
    if(h.fist){
      const t=npcTouch(target),swing_=c.lastPos?mul(sub(c.pos,c.lastPos),1/dt):[0,0,0];
      if(t&&t.d<HAND_R+.05){
        if(!h.punching&&len(swing_)>1.1){punch(t.n,t.i,swing_,dt);haptic(i,.9,60);h.punching=true}
      }else h.punching=false;
    }else h.punching=false;
    // grab with the grip button
    if(c.grip&&!h.prevGrip&&!c.trigger&&!(h.held&&h.held.equipped)){
      let best=null,bd=.14;
      for(const o of S.objs){
        if(o===riding||o.equipped)continue;
        const d=len(sub(target,nearest(o,target)));
        if(d<bd){bd=d;best=o}
      }
      // other hand on the bottom of a held gun: pull the ammo out instead
      const gun=S.hands[1-i].held;
      if(gun&&gun.type==='gun'&&hasMag(gun)&&len(sub(target,toWorld(gun,[0,0,.085])))<.12&&(!best||best===gun)){best=takeMag(gun);sfx('click')}
      if(best){
        for(const g of S.hands)if(g.held===best)g.held=null;
        h.held=best;best.tips=null;h.off=inv(c.rot,sub(com(best),target));h.rel=best.R.map(v=>inv(c.rot,v));h.obj=null;
        const W=PROPS[best.type];
        if(W.grip){ // weapons snap into the hand, the right way round
          const a=W.tilt||0;h.rel=[[1,0,0],[0,Math.cos(a),-Math.sin(a)],[0,Math.sin(a),Math.cos(a)]];
          h.off=mul(rot(h.rel,W.grip),-1);best.tips=null;
        }
        for(const q of S.objs)if(len(sub(com(q),com(best)))<1.2)wake(q); // things stacked on it must fall
        haptic(i,.6,40);sfx('pat');list=solids();
      }
    }
    h.prevGrip=!!c.grip;
    if(h.held&&((!c.grip&&!h.held.equipped)||!S.objs.includes(h.held))){release(h.held);h.held=null;list=solids()}
    const pull=c.trigger&&!h.prevFire;h.prevFire=c.trigger;
    if(h.held&&h.held.type==='flashlight'&&pull&&!S.menu.open){h.held.dark=!h.held.dark;sfx('click')}
    if(h.held&&h.held.type==='gun'&&pull&&!S.menu.open)haptic(i,fire(h.held)?.8:.15,50);
    // hands push the cart and loose things
    for(const o of(h.held||h.npc?[]:S.objs)){
      if(o===riding||o.noPush>0||S.hands.some(g=>g.held===o))continue;
      const q=nearest(o,target),touching=len(sub(target,q))<HAND_R+.05;
      if(touching&&Math.hypot(hv[0],hv[1],hv[2])>.2&&dot(hv,sub(com(o),target))>0){
        if(!(h.shoving===o)){haptic(i,.4,30);sfx('pat')}
        h.shoving=o;
        shove(o,target,wheeled(o)?mul(hv,1.5):mul(hv,h.fresh===o?.15:1));h.fresh=o;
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
    if(seated){h.touch=false;h.p=[...target];h.draw=target;continue}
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
    if(!wheeled(o)||o===riding||o.noPush>0)continue;
    const chest=add(S.head,[0,-.3,0]),q=nearest(o,chest),d=sub(q,chest);
    const step=mul(sub(S.rig,startRig),1/dt),vx=step[0]+S.vel[0],vz=step[2]+S.vel[2];
    if(len(d)<.3&&vx*(o.p[0]-chest[0])+vz*(o.p[2]-chest[2])>.05){o.v[0]=clamp(vx*1.2,-3,3);o.v[2]=clamp(vz*1.2,-3,3);o.pushed=true}
  }
  const seatCart=riding&&riding.type==='cart'?riding:null;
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
    const sp=len(S.vel),top=S.kb>0?9:MAXSPD;if(sp>top)S.vel=mul(S.vel,top/sp);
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
    if(grounded&&!(S.kb>0)){S.vel[0]*=Math.exp(-18*dt);S.vel[2]*=Math.exp(-18*dt);if(Math.hypot(S.vel[0],S.vel[2])<.15)S.vel[0]=S.vel[2]=0}
  }
  S.moved+=Math.hypot(S.rig[0]-startRig[0],S.rig[2]-startRig[2]);
  reload();
  // held things follow the hand to where it ended up, after it pushed off whatever it touched
  S.hands.forEach((h,i)=>{
    const c=input.hands[i];if(!c||!(h.held||h.npc))return;
    const at=h.touch?[...h.p]:add(h.p,sub(S.rig,startRig));h.draw=at;
    if(h.npc)h.npc.at=at;
    if(h.held){carry(h.held,h,at,c.rot,dt);swing(h.held,dt)}
  });

  for(const o of[...S.objs]){
    ori(o);if(o.noPush>0)o.noPush-=dt;
    if(S.hands.some(h=>h.held===o))continue;
    const before=[...o.p],Rb=o.R;
    if(wheeled(o)){
      stepCart(o,dt,o===riding&&isKart(o)?drive:null);
      const d=sub(o.p,before),dist=Math.hypot(d[0],d[2]);
      if(o.pushed)S.cartDist+=dist;
      if(dist/dt>.4&&o.ground)sfx('roll');
      if(o===riding&&isKart(o)){ride(o,input,before,yawOf(Rb))}
      else if(o===riding){ // carry the rider, including when the cart turns (the view itself never turns)
        const head=add(input.head,S.rig),off=sub(head,before),turned=rot(o.R,inv(Rb,off));
        const move=sub(add(o.p,turned),head);
        S.rig=add(S.rig,move);S.vel=[0,Math.max(S.vel[1],-1),0];
        for(const h of S.hands)if(h.p&&!(h.touch&&h.obj))h.p=add(h.p,move);
      }
    }else{
      for(let k=0;k<5;k++)stepBody(o,dt/5);
      if(o.p[1]<-DROP-4||o.p.some(v=>!isFinite(v)))S.objs.splice(S.objs.indexOf(o),1);
    }
  }
  impacts(dt);
  for(const n of S.npcs)brain(n,dt);
  for(const n of S.npcs)stepNpc(n,dt);
  // in the lobby, driving into another player's item takes it over so it can be knocked about
  if(riding&&Math.hypot(riding.v[0],riding.v[2])>.5)for(const x of[-.3,0,.3])claim(toWorld(riding,[x,.2,(dot(rot(riding.R,[0,0,-1]),riding.v)>0?-1:1)*(PROPS[riding.type].hz+.05)]),true);
  for(const o of S.objs)if(o.cool>0)o.cool-=dt;
  S.shots=S.shots.filter(q=>(q.t-=dt)>0);
  S.bits=S.bits.filter(b=>(b.t-=dt)>0);
  if(S.set.gore)for(const n of S.npcs)for(const hole of n.holes||[])if(hole.drip>0){
    hole.drip-=dt;if(Math.random()<dt*9){const s_=shapeOf(n,hole.k);S.bits.push({p:add(s_.c,rot(s_.R,hole.l)),v:[0,0,0],t:1.2,size:.012,blood:true})}
  }
  for(const b of S.bits){
    b.v[1]-=GRAV*dt;b.p=add(b.p,mul(b.v,dt));
    const floor=groundY(b.p[2],b.p[0])+b.size/2;if(b.p[1]<floor){
      if(b.blood&&!b.landed){b.landed=true;b.t=Math.min(b.t,.05);S.pools.push({p:[b.p[0],groundY(b.p[2],b.p[0])+.004+Math.random()*.003,b.p[2]],r:b.size*(2+Math.random()*2.5)});if(S.pools.length>90)S.pools.shift()}
      b.p[1]=floor;b.v=[b.v[0]*.5,0,b.v[2]*.5]}
  }
  S.head=add(input.head,S.rig);
  if(S.head[1]<-DROP-3){S.started=false;S.vel=[0,0,0]} // safety respawn
  staffRoom(dt,input);
  computer(input);
}

// ---------- levels ----------
function buildLobbyData(){
  const H=3.4,D=-3,walls=[],windows=[],deco=[];
  const solid=(x0,y0,z0,x1,y1,z1,col)=>{const b=box(x0,y0,z0,x1,y1,z1);b.col=col;walls.push(b);return b};
  const WALL=[.30,.33,.30],TRIM=[.14,.11,.08],WOOD_=[.30,.2,.11],METAL=[.16,.22,.28];
  // wall along x (axis 0, at z) or along z (axis 1, at x), with door and window holes
  const wall=(axis,at,from,to,holes=[],yb=0)=>{
    const piece=(a,b,y0,y1,t=.15,col=WALL)=>{if(b-a<.01||y1-y0<.01)return;axis?solid(at-t,y0,a,at+t,y1,b,col):solid(a,y0,at-t,b,y1,at+t,col)};
    let cur=from;
    for(const h of[...holes].sort((p,q)=>p.c-q.c)){
      const a=h.c-h.w/2,b=h.c+h.w/2;
      piece(cur,a,yb,H);piece(a,b,yb,h.y0);piece(a,b,h.y1,H);
      if(h.out){piece(a,b,h.y0,h.y1,.02,null);windows.push({axis,at:at-h.out*.15,out:h.out,c:h.c,w:h.w,y0:h.y0,y1:h.y1})}
      cur=b;
    }
    piece(cur,to,yb,H);
  };
  const door=(c,w=2,y=0)=>({c,w,y0:y,y1:y+2.4}), open=(c,w,y=0)=>({c,w,y0:y,y1:H}), win=(c,out,y=.9)=>({c,w:2,y0:y,y1:y+1.3,out});
  solid(-34.3,-.3,-46.3,34.3,0,4);solid(-10.3,D-.3,16,10.3,D,28.3);
  solid(-34.3,H,-46.3,34.3,H+.3,4.3,[.14,.15,.15]);solid(-10.3,H,4.3,10.3,H+.3,28.3,[.14,.15,.15]);
  wall(1,-12.15,-22.3,4,[door(-11),door(1)]);
  wall(1,12.15,-22.3,4,[door(-6.2,1.8),door(1)]);
  wall(0,-22.15,-12,12,[door(-6.5,2.6),door(6.5,2.6)]);
  // outer walls
  const every=(from,to,step,out)=>{const l=[];for(let c=from;c<=to;c+=step)l.push(win(c,out));return l};
  wall(1,-34.15,-46.3,4,every(-40,0,8,-1));wall(1,34.15,-46.3,4,every(-40,0,8,1));
  wall(0,-46.15,-34,34,every(-27,27,9,-1));
  wall(0,4.15,-34,-12,every(-29,-17,6,1));wall(0,4.15,12,34,every(17,29,6,1));
  // long corridors with classrooms off them
  for(const s of[-1,1]){
    wall(1,s*18,-46,4,[door(-40),door(-28),door(-16),door(-3)]);
    for(const z of[-34,-22,-10])wall(0,z,s<0?-34:18,s<0?-18:34,[door(s*26,2.6)]);
    for(let z=-44;z<0;z+=6)if(![-40,-28,-16].some(d=>Math.abs(d-z-.5)<2.2)){
      const x=s*17.68;solid(x-.17,0,z,x+.17,1.9,z+1.5,METAL);
      deco.push([x-s*.172,1.5,z+.75,.006,.5,.02,DARK]);
    }
  }
  const table=(x,z,w,d,h=.72,col=WOOD_)=>{solid(x-w/2,h-.06,z-d/2,x+w/2,h,z+d/2,col);
    for(const dx of[-1,1])for(const dz of[-1,1])deco.push([x+dx*(w/2-.06),(h-.06)/2,z+dz*(d/2-.06),.05,h-.06,.05,STEEL])};
  // science labs
  for(const x of[-30,-26,-22])for(const z of[-42,-38]){table(x,z,2.2,.9,.8,[.12,.13,.14]);deco.push([x-.5,.9,z,.12,.2,.12,[.1,.35,.25]],[x+.4,.86,z+.1,.1,.12,.1,[.4,.15,.3]])}
  // computer room
  for(const x of[-31,-28,-24,-21])for(const z of[-31,-28,-25]){table(x,z,1.1,.6);deco.push([x,.98,z-.1,.5,.36,.05,DARK],[x,.98,z-.07,.44,.3,.005,[.03,.12,.14]],[x,.76,z+.1,.4,.02,.14,DARK])}
  // art room
  for(const x of[-29,-23])for(const z of[-19,-14]){table(x,z,2,1.2);for(let i=0;i<4;i++)deco.push([x-.6+i*.4,.77,z,.09,.11,.09,[[.5,.1,.08],[.1,.3,.5],[.5,.4,.1],[.15,.4,.15]][i]])}
  // nurse's office
  for(const x of[-31,-27,-23])for(const z of[-6,-.5]){solid(x-.55,0,z-1,x+.55,.45,z+1,[.3,.32,.34]);deco.push([x,.52,z-.7,.8,.13,.45,[.45,.46,.48]])}
  // music room
  for(const x of[22,25,28,31])for(const z of[-41,-38])deco.push([x,.5,z,.04,1,.04,STEEL],[x,1.05,z,.5,.35,.04,DARK]);
  solid(20,0,-45,23,1,-43.6,[.08,.05,.04]);
  for(const x of[27,29,31])solid(x-.4,0,-44.5,x+.4,.6,-43.7,[.35,.06,.05]);
  // locker room
  for(const z of[-31,-28,-25]){solid(21,0,z-.3,31,1.9,z+.3,METAL);for(let x=21.5;x<31;x+=.7)deco.push([x,1.4,z+.302,.02,.6,.006,DARK],[x,1.4,z-.302,.02,.6,.006,DARK]);
    solid(22,0,z+1,30,.4,z+1.4,WOOD_)}
  // teachers' lounge
  for(const x of[23,29]){table(x,-16,2.4,1.4);solid(x-1.2,0,-20.6,x+1.2,.5,-19.8,[.22,.1,.1]);solid(x-1.2,.5,-20.6,x+1.2,1,-20.3,[.22,.1,.1])}
  // the computer desk by the spawn
  solid(1.4,.4,-4.65,1.85,.45,-3.55,WOOD_);
  for(const z of[-4.6,-3.6])deco.push([1.45,.2,z,.05,.4,.05,STEEL],[1.8,.2,z,.05,.4,.05,STEEL]);
  deco.push([1.76,.47,-4.1,.1,.03,.2,DARK],[1.75,.56,-4.1,.04,.18,.06,DARK],[1.67,.74,-4.1,.05,.36,.54,DARK], // stand and monitor
    [1.51,.462,-4.1,.14,.022,.38,[.14,.15,.17]],[1.5,.465,-3.82,.07,.03,.045,DARK],[1.66,.54,-4.55,.24,.2,.1,[.2,.21,.23]]);
  for(let i=0;i<9;i++)for(let j=0;j<3;j++)deco.push([1.475+j*.035,.476,-4.26+i*.04,.025,.008,.03,[.55,.57,.6]]);
  // staff room: the middle classroom, straight across from the computer. One door.
  solid(-3.45,0,-7.15,-2.95,.56,-6.65,[.12,.12,.14]);                 // foot button
  deco.push([-3.2,.59,-6.9,.3,.06,.3,[.9,.04,.03]]);
  solid(-3.45,0,-3.35,-2.95,.56,-2.85,[.12,.12,.14]);                 // ban hammer stand
  deco.push([-3.2,.59,-3.1,.3,.06,.3,[.9,.65,.08]],[-3.2,1.45,-2.17,.07,.7,.03,[.3,.17,.08]],[-3.2,1.82,-2.18,.42,.2,.06,[.6,.04,.03]],[-3.2,1.82,-2.19,.09,.21,.07,[.9,.65,.08]]);
  solid(-11.95,0,-6.6,-11.15,.5,-3.4,[.22,.1,.1]);solid(-11.95,.5,-6.6,-11.65,1,-3.4,[.22,.1,.1]); // sofa
  // STAFF ONLY over the door
  {const font={S:'111100111001111',T:'111010010010010',A:'111101111101101',F:'111100111100100',O:'111101101101111',N:'110101101101101',L:'100100100100111',Y:'101101010010010'};
    deco.push([-1.83,2.73,-5,.03,.46,2.2,[.45,.03,.03]]);
    [...'STAFF ONLY'].forEach((ch,n)=>[...(font[ch]||'')].forEach((bit,i)=>{if(bit==='1')deco.push([-1.81,2.87-(i/3|0)*.07,-4.045-n*.205-(i%3)*.055,.02,.066,.052,[.95,.92,.85]])}))}
  // old classroom
  for(const x of[21,24,27,30])for(const z of[-6.5,-3.5,-.5])table(x,z,.8,.55);
  // auditorium: stage and rows of seats with an aisle
  solid(-10,0,-46,10,.7,-41,WOOD_);solid(-2,0,-41,2,.35,-40.4,WOOD_);
  deco.push([0,2.4,-45.95,14,2,.05,[.25,.03,.03]]);
  for(let z=-37;z<=-27;z+=2)for(const x of[-7,7]){solid(x-4.5,0,z-.25,x+4.5,.42,z+.25,[.2,.05,.05]);solid(x-4.5,.42,z+.17,x+4.5,.9,z+.25,[.2,.05,.05])}
  wall(0,4.15,-12,12,[open(0,4)]);
  wall(0,-14,-12,12,[door(-7),door(0,3.6),door(7)]);
  wall(1,-2,-14,4,[door(-11),door(-5),door(1)]);
  wall(1,2,-14,4,[door(-9.5),door(-.5)]);
  wall(0,-8,-12,-2);wall(0,-2,-12,-2);wall(0,-5,2,12,[door(7)]);
  wall(1,-2.15,4.3,16,[],D);wall(1,2.15,4.3,16,[],D);
  wall(0,16,-10,10,[open(0,4,D)],D);
  wall(0,28.15,-10,10,[win(-5,1,-1.6),win(5,1,-1.6)],D);
  wall(1,-10.15,16,28,[],D);wall(1,10.15,16,28,[],D);
  // classrooms: desks and a teacher's table
  for(const[a,b]of[[-14,-8],[-2,4]]){
    for(const x of[-9.5,-7,-4.8])for(const z of[a+1.5,b-1.5]){
      solid(x-.4,.66,z-.28,x+.4,.72,z+.28,WOOD_);
      for(const dx of[-.35,.35])for(const dz of[-.23,.23])deco.push([x+dx,.33,z+dz,.04,.66,.04,STEEL]);
    }
    deco.push([-4.2,1.6,a+.17,2.2,1,.04,[.05,.1,.08]]);
  }
  // library shelves with books
  for(const z of[-12,-10,-7.5]){
    solid(4,0,z-.22,10,1.9,z+.22,WOOD_);
    for(let x=4.15,i=0;x<9.9;x+=.19,i++)for(const y of[.45,1.05,1.6])if((i*7+y*10|0)%6)
      for(const f of[-.23,.23])deco.push([x,y,z+f,.12,.3,.02,[[.35,.08,.06],[.08,.2,.14],[.1,.12,.3],[.35,.28,.12]][(i+(y*3|0))%4]]);
  }
  // cafeteria tables and benches
  for(const x of[4.5,7,9.5]){solid(x-.45,.68,-3.4,x+.45,.76,2.6,[.34,.35,.34]);
    for(const dx of[-.7,.7])solid(x+dx-.14,0,-3.4,x+dx+.14,.4,2.6,WOOD_)}
  // gym: stage, climbable bleachers, hoops
  solid(-5,0,-22,5,.6,-19.5,WOOD_);
  for(let i=0;i<3;i++){solid(-12,0,-20.5,-9.2-i*.7,.35*(i+1),-15.5,METAL);solid(9.2+i*.7,0,-20.5,12,.35*(i+1),-15.5,METAL)}
  for(const x of[-8,8]){deco.push([x,2.6,-21.95,1.2,.8,.05,[.4,.4,.38]],[x,2.3,-21.7,.5,.04,.5,[.5,.16,.05]])}
  // hallway lockers between doors
  for(const x of[-1.68,1.68])for(const z of x<0?[-13.5,-8.6,-7.8,-2.8,-2]:[-13.5,-12.5,-7,-6,-3,2]){
    solid(x-.17,0,z,x+.17,1.9,z+.75,METAL);
    for(let k=0;k<4;k++)deco.push([x-Math.sign(x)*.172,1.65-k*.05,z+.37,.006,.012,.4,DARK]);
  }
  // go-kart park: tyre stacks and cones
  for(const[x,z]of[[-7.2,17],[-7.2,27.2],[7.2,17],[7.2,27.2],[1.6,26.6]]){
    solid(x-.3,D,z-.3,x+.3,D+.5,z+.3,[.035,.035,.04]);deco.push([x,D+.25,z,.62,.08,.62,[.55,.06,.05]])}
  for(const[x,z]of[[-2.6,18.2],[-2.6,19.6],[2.6,21.6],[-3,22.4],[1.8,17.6]])deco.push([x,D+.02,z,.26,.04,.26,DARK],[x,D+.14,z,.14,.2,.14,[.9,.35,.03]],[x,D+.29,z,.07,.1,.07,[.9,.35,.03]]);
  return{H,X0:-34,X1:34,Z0:-46,Z2:4,ZB:16,Z3:28,STATIC:walls,ramp:[-2,2],windows,deco};
}
const LOBBY=buildLobbyData();
let L=LOBBY;
// the staff room door is a wall for everyone except the owner
const STAFF_DOOR=Object.assign(box(-2.1,0,-6,-1.9,2.4,-4),{col:[.2,.11,.06]});
function setLevel(){
  S.level='lobby';parkOn=true;
  ({H,X0,X1,Z0,Z2,ZB,Z3,STATIC}=L);if(!S.staff)STATIC=[...STATIC,STAFF_DOOR];
  SOLID=STATIC.filter(b=>b.max[1]>0);
}
setLevel();S.spawnAt=[Math.random()*1.6-.8,-6+Math.random()*7];
try{S.hint=!localStorage.getItem('afterhours-spawned')}catch(e){}

// ---------- your name and room ----------
const cleanName=v=>String(v||'').toUpperCase().replace(/[^A-Z0-9]/g,'').slice(0,12);
const cleanRoom=v=>String(v||'').toLowerCase().replace(/[^a-z0-9]/g,'').slice(0,10);
S.name='';S.room='';
try{S.name=cleanName(localStorage.getItem('afterhours-name'));S.room=cleanRoom(localStorage.getItem('afterhours-room'))}catch(e){}
if(!S.name){S.name='GORILLA'+(100+Math.random()*900|0);try{localStorage.setItem('afterhours-name',S.name)}catch(e){}}
function setName(v){v=cleanName(v);if(!v)return;S.name=v;try{localStorage.setItem('afterhours-name',v)}catch(e){}}
function setRoom(v){
  v=cleanRoom(v);if(v===S.room)return;
  publish({bye:1});
  if(NET.ws){const w=NET.ws;NET.ws=null;w.close()}
  S.room=v;NET.peers.clear();NET.status='off';NET.retry=0;S.lobbyFor=0;netConnect();
  try{localStorage.setItem('afterhours-room',v)}catch(e){}
}

// ---------- the computer by the spawn ----------
const PC_SCREEN=[1.63,.74,-4.1];
function openPC(){openMenu('pc');S.menu.typing=null}
function pcPress(b){
  const m=S.menu;sfx('click');
  if(b.act==='name'||b.act==='room'){m.typing=b.act;m.text=b.act==='name'?S.name:S.room.toUpperCase()}
  else if(b.act==='public'){setRoom('');sfx('step')}
  else if(b.act==='close')m.open=false;
  else if(b.act==='back')m.typing=null;
  else if(b.act==='del')m.text=m.text.slice(0,-1);
  else if(b.act==='clear')m.text='';
  else if(b.act==='ok'){
    if(m.typing==='name')setName(m.text);else setRoom(m.text);
    m.typing=null;sfx('step');
  }else if(b.key&&m.text.length<(m.typing==='name'?12:10))m.text+=b.key;
}
function pcButtons(){
  if(!S.menu.typing)return[{act:'name',label:'Change name',x:0,y:-.02,w:.5,h:.09},{act:'room',label:'Join private room',x:0,y:-.13,w:.5,h:.09},
    {act:'public',label:'Public lobby',x:-.16,y:-.24,w:.3,h:.08},{act:'close',label:'Close',x:.16,y:-.24,w:.3,h:.08}];
  return[...['1234567890','QWERTYUIOP','ASDFGHJKL','ZXCVBNM'].flatMap((row,j)=>[...row].map((c,i)=>({key:c,label:c,x:(i-(row.length-1)/2)*.095,y:.07-j*.085,w:.088,h:.077}))),
    ...[['del','Delete'],['clear','Clear'],['back','Back'],['ok','OK']].map(([act,label],i)=>({act,label,x:-.3+i*.2,y:-.27,w:.18,h:.065}))];
}
// touch the desk with a hand, or point at the screen and pull the trigger
function computer(input){
  const r=input.hands[1];
  S.hands.forEach((h,i)=>{
    const d=h.p&&sub(h.p,[1.55,.6,-4.1]),on=!!d&&Math.abs(d[0])<.3&&Math.abs(d[2])<.45&&d[1]>-.2&&d[1]<.4;
    let point=false;
    if(i===1&&r&&r.trigger&&!h.prevPc&&!S.menu.open&&h.aim&&h.aim[0]>.3){
      const from=add(r.pos,S.rig),t=(PC_SCREEN[0]-from[0])/h.aim[0],q=add(from,mul(h.aim,t));
      point=t>0&&t<2.5&&Math.abs(q[2]-PC_SCREEN[2])<.26&&Math.abs(q[1]-PC_SCREEN[1])<.18;
    }
    if(!h.held&&!h.npc&&!S.menu.open&&((on&&!h.onPC)||point)){openPC();haptic(i,.6,40)}
    h.onPC=on;if(i===1)h.prevPc=!!(r&&r.trigger);
  });
}

// ---------- staff room ----------
// A browser cannot see anyone's Meta username, so the owner's headset is recognised by a secret link.
// Only the hash of the key is stored here. Open the game once with  #key=...  and it is remembered.
const STAFF_HASH='c138067539e1e2c0eee095d5b833647067045e044ac977a303cef0b86cae8375';
async function isStaffKey(k){
  if(!k||!crypto.subtle)return false;
  const d=await crypto.subtle.digest('SHA-256',new TextEncoder().encode(k));
  return[...new Uint8Array(d)].map(b=>b.toString(16).padStart(2,'0')).join('')===STAFF_HASH;
}
async function checkStaff(){
  const m=/[#&?]key=([\w-]+)/.exec(location.hash||location.search);let k=m&&m[1];
  try{if(!k)k=localStorage.getItem('afterhours-staff')}catch(e){}
  if(!await isStaffKey(k))return;
  S.staff=true;setLevel();
  try{localStorage.setItem('afterhours-staff',k)}catch(e){}
  if(m)history.replaceState(null,'',location.pathname); // keep the key off the screen
}
const FOOT_BUTTON=[-3.2,.62,-6.9];
function spawnFoot(){
  S.objs=S.objs.filter(o=>o.type!=='foot');
  S.objs.push({type:'foot',p:[-7,.02,-5],R:yawM(-Math.PI/2),w:[0,0,0],v:[0,0,0],id:newId(),stamp:0});
  sfx('spawn');
}
const HAMMER_STAND=[-3.2,.62,-3.1];
const unequip=()=>{if(!S.objs.some(o=>o.equipped))return false;S.objs=S.objs.filter(o=>!o.equipped);for(const h of S.hands)if(h.held&&h.held.equipped)h.held=null;sfx('click');return true};
function equipHammer(input){
  const c=input&&input.hands[1],h=S.hands[1];if(!c||!h.p)return;
  const W=PROPS.hammer,a=W.tilt,rel=[[1,0,0],[0,Math.cos(a),-Math.sin(a)],[0,Math.sin(a),Math.cos(a)]];
  const o={type:'hammer',p:add(h.p,[0,0,0]),R:I3(),w:[0,0,0],v:[0,0,0],id:newId(),stamp:0,equipped:true};
  h.rel=rel;h.off=mul(rot(rel,W.grip),-1);h.held=o;h.npc=null;
  o.R=ortho(rel.map(v=>rot(c.rot,v)));setCom(o,add(h.p,rot(c.rot,h.off)));
  S.objs.push(o);sfx('spawn');
}
function staffRoom(dt,input){
  if(S.btnCool>0)S.btnCool-=dt;
  if(!S.staff){ // no sneaking through the door
    const[x,,z]=S.head;
    if(x>-12&&x<-2&&z>-8&&z<-2){S.rig=add(S.rig,[-.6-x,0,-5-z]);S.head=[-.6,S.head[1],-5];S.vel=[0,0,0];for(const h of S.hands){h.p=null;h.held=null;h.touch=false}}
    return;
  }
  S.hands.forEach((h,i)=>{
    const d=h.p&&sub(h.p,FOOT_BUTTON),on=!!d&&Math.abs(d[0])<.2&&Math.abs(d[2])<.2&&d[1]>-.06&&d[1]<.16;
    if(on&&!h.onButton&&!(S.btnCool>0)){S.btnCool=1.5;spawnFoot();haptic(i,1,80)}
    h.onButton=on;
    const e=h.p&&sub(h.p,HAMMER_STAND),near=!!e&&Math.abs(e[0])<.2&&Math.abs(e[2])<.2&&e[1]>-.06&&e[1]<.16;
    if(near&&!h.onStand&&!(S.btnCool>0)){S.btnCool=1.2;haptic(i,1,80);if(!unequip())equipHammer(input)}
    h.onStand=near;
  });
  // it only exists while it is in a hand
  S.objs=S.objs.filter(o=>!o.equipped||S.hands.some(h=>h.held===o));
}

// ---------- public lobby networking ----------
// Positions are relayed through a free public MQTT broker: no accounts, no chat, no voice, no names.
const BROKERS=['wss://broker.hivemq.com:8884/mqtt','wss://broker.emqx.io:8084/mqtt'];
const TOPIC='afterhours-gorilla/lobby/v2/';
const roomTopic=()=>S.room?TOPIC+'r/'+S.room+'/':TOPIC; // private rooms sit one level down, out of the public lobby's sight
function newId(){return Math.random().toString(36).slice(2,10)}
const NET={ws:null,id:newId(),status:'off',peers:new Map(),clock:0,ping:0,broker:0,retry:0,buf:[]};
const enc=new TextEncoder(),dec=new TextDecoder();
const mstr=t=>{const b=enc.encode(t);return[b.length>>8,b.length&255,...b]};
function packet(type,body){
  const l=[];let n=body.length;do{let d=n%128;n=n/128|0;if(n)d|=128;l.push(d)}while(n);
  return new Uint8Array([type,...l,...body]);
}
function netConnect(){
  if(NET.ws||typeof WebSocket==='undefined')return;
  NET.status='connecting';let ws;
  try{ws=new WebSocket(BROKERS[NET.broker],'mqtt')}catch(e){NET.status='offline';return}
  NET.ws=ws;NET.buf=[];NET.topic=roomTopic();ws.binaryType='arraybuffer';let opened=false;
  ws.onopen=()=>ws.send(packet(0x10,[...mstr('MQTT'),4,2,0,60,...mstr('ah'+NET.id)]));
  ws.onmessage=e=>{
    NET.buf.push(...new Uint8Array(e.data));
    for(;;){
      const b=NET.buf;let n=0,mult=1,i=1;
      for(;;){if(i>=b.length||i>4)return;n+=(b[i]&127)*mult;mult*=128;if(!(b[i++]&128))break}
      if(n>20000){ws.close();return}
      if(b.length<i+n)return;
      const type=b[0]>>4,body=b.slice(i,i+n);NET.buf=b.slice(i+n);
      if(type===2){ws.send(packet(0x82,[0,1,...mstr(NET.topic+'+'),0]));opened=true;NET.status='online'}
      if(type===3){const tl=body[0]*256+body[1];netReceive(dec.decode(new Uint8Array(body.slice(2,2+tl))),dec.decode(new Uint8Array(body.slice(2+tl))))}
    }
  };
  ws.onclose=ws.onerror=()=>{if(NET.ws!==ws)return;NET.ws=null;NET.status='offline';NET.peers.clear();NET.retry=4;if(!opened)NET.broker=(NET.broker+1)%BROKERS.length};
}
function publish(data){
  if(NET.status!=='online'||NET.ws.readyState!==1)return;
  NET.ws.send(packet(0x30,[...mstr(NET.topic+NET.id),...enc.encode(JSON.stringify(data))]));
}
// everything from the network is untrusted
const vec=(a,n=3)=>Array.isArray(a)&&a.length===n&&a.every(v=>typeof v==='number'&&Math.abs(v)<100);
const unit=a=>vec(a)&&len(a)>.5&&len(a)<1.5;
function netReceive(topic,text){
  const base=NET.topic||roomTopic();if(!topic.startsWith(base))return;
  const from=topic.slice(base.length);
  if(from===NET.id||!/^[a-z0-9]{1,12}$/.test(from)||text.length>14000)return;
  let d;try{d=JSON.parse(text)}catch(e){return}
  if(!d)return;
  if(d.bye){NET.peers.delete(from);return}
  if(!vec(d.h)||!unit(d.f)||!Array.isArray(d.a)||!Array.isArray(d.o))return;
  if(!NET.peers.has(from)&&NET.peers.size>=11)return;
  const old=NET.peers.get(from);
  const hands=[0,1].map(i=>{const a=d.a[i];return a&&vec(a.p)&&unit(a.x)&&unit(a.y)?{p:a.p,R:ortho([a.x,a.y,a.x])}:null});
  const objs=[];
  for(const q of d.o.slice(0,14)){
    if(!q||!ORDER.includes(q.t)||!vec(q.p)||!unit(q.x)||!unit(q.y)||typeof q.i!=='string'||q.i.length>12||!Number.isInteger(q.s))continue;
    const prev=old&&old.objs.find(o=>o.id===q.i);
    objs.push({id:q.i,type:q.t,stamp:q.s,busy:!!q.b,dark:!!q.d,mag:q.r!==-1,rounds:Number.isInteger(q.r)?clamp(q.r,0,15):15,to:q.p,p:prev?prev.p:[...q.p],R:ortho([q.x,q.y,q.x]),w:[0,0,0]});
    // someone else took this item over
    S.objs=S.objs.filter(o=>!(o.id===q.i&&(q.s>o.stamp||(q.s===o.stamp&&from>NET.id))));
  }
  const npcs=[];
  for(const q of(Array.isArray(d.n)?d.n.slice(0,8):[])){
    if(!q||typeof q.i!=='string'||q.i.length>12||!Number.isInteger(q.s)||!Array.isArray(q.p)||q.p.length!==16||!q.p.every(v=>vec(v)))continue;
    npcs.push({twist:clamp(+q.w||0,-HEAD_TURN,HEAD_TURN),kind:q.k===1?'monker':'monki',id:q.i,stamp:q.s,p:q.p,limp:!!q.l,off:q.o&127,gone:q.g&63,wounds:(Array.isArray(q.h)?q.h.slice(0,4):[]).filter(h=>vec(h,7)).map(h=>({k:h[0]===1?1:0,o:h.slice(1,4),d:h.slice(4,7)}))});
    S.npcs=S.npcs.filter(n=>!(n.id===q.i&&(q.s>n.stamp||(q.s===n.stamp&&from>NET.id))));
  }
  const k_=d.k;let lastKnock=old&&old.lastKnock;
  if(k_&&k_.to===NET.id&&typeof k_.n==='string'&&k_.n!==lastKnock&&vec(k_.v)){
    lastKnock=k_.n;const sp=len(k_.v);knocked(sp>9?mul(k_.v,9/sp):k_.v);
  }
  NET.peers.set(from,{lastKnock,name:cleanName(d.nm),npcs,age:0,to:d.h,h:old?old.h:[...d.h],f:d.f,a:hands,objs});
}
function ghosts(){
  const mine=new Set(S.objs.map(o=>o.id)),out=[];
  for(const p of NET.peers.values())for(const o of p.objs)if(!mine.has(o.id)){mine.add(o.id);out.push(o)}
  return out;
}
function claim(target,active){
  if(!active||S.level!=='lobby')return;
  for(const o of ghosts())if(!o.busy&&((o.type!=='foot'&&o.type!=='hammer')||S.staff)&&len(sub(target,nearest(o,target)))<HAND_R+.06){
    if(S.objs.length>=14)return;
    S.objs.push({type:o.type,p:[...o.p],R:o.R,w:[0,0,0],v:[0,0,0],id:o.id,stamp:o.stamp+1,dark:o.dark,mag:o.mag,rounds:o.rounds});
  }
}
const n2=a=>a.map(v=>Math.round(v*100)/100);
function netUpdate(dt){
  if(S.level!=='lobby')return;
  S.lobbyFor+=dt;
  if(!NET.ws){NET.retry-=dt;if(NET.retry<=0){NET.retry=4;netConnect()}}
  const k=1-Math.exp(-12*dt);
  for(const[id,p]of NET.peers){
    p.age+=dt;if(p.age>5){NET.peers.delete(id);continue}
    p.h=add(p.h,mul(sub(p.to,p.h),k));
    for(const o of p.objs)o.p=add(o.p,mul(sub(o.to,o.p),k));
  }
  NET.ping+=dt;if(NET.ping>20&&NET.status==='online'){NET.ping=0;NET.ws.send(packet(0xC0,[]))}
  NET.clock+=dt;if(NET.clock<1/12)return;NET.clock=0;
  const riding=inCart()||inKart();
  const k_=NET.knock&&NET.knock.left-->0?{to:NET.knock.to,v:NET.knock.v,n:NET.knock.n}:undefined;
  publish({k:k_,nm:S.name,h:n2(S.head),f:n2(norm(S.fwd)),
    a:S.hands.map(h=>h.p&&h.rot?{p:n2(h.draw),x:n2(h.rot[0]),y:n2(h.rot[1])}:null),
    n:S.npcs.slice(0,8).map(n=>({w:+(n.twist||0).toFixed(2),g:n.gone||0,h:(n.wounds||[]).map(w=>[w.k,...w.o,...w.d]),k:n.kind==='monker'?1:0,i:n.id,s:n.stamp,l:n.limp?1:0,o:n.off,p:n.p.map(n2)})),
    o:S.objs.slice(0,14).map(o=>({i:o.id,t:o.type,s:o.stamp||0,p:n2(o.p),x:n2(o.R[0]),y:n2(o.R[1]),d:o.dark?1:0,r:o.type==='gun'&&!hasMag(o)?-1:o.type==='gun'||o.type==='ammo'?roundsIn(o):0,b:o===riding||S.hands.some(h=>h.held===o)?1:0}))});
}

// ---------- static scenery ----------
function buildLobby(){
  const m=Mesh(),LOW=[.19,.26,.24],FLOOR=[.20,.18,.16],TRIM=[.14,.11,.08];
  const tiles=(x0,x1,z0,z1,y)=>{for(let x=x0,i=0;x<x1-.01;x+=1,i++)for(let z=z0,j=0;z<z1-.01;z+=1,j++)
    m.box((x+Math.min(x+1,x1))/2,y-.02,(z+Math.min(z+1,z1))/2,Math.min(1,x1-x)-.012,.04,Math.min(1,z1-z)-.012,mul(FLOOR,(i+j)&1?1:.72))};
  tiles(-34,34,-46,4,0);tiles(-10,10,16,28,LOBBY.STATIC[1].max[1]);
  const up=norm([0,1,K]);
  for(let z=Z2,j=0;z<ZB-.01;z+=.5,j++){const a=groundY(z),b=groundY(z+.49),col=mul(FLOOR,j&1?1:.7);
    m.tri([[-2,a,z],[2,a,z],[2,b,z+.49],[-2,a,z],[2,b,z+.49],[-2,b,z+.49]],up,col)}
  for(const b of STATIC){
    if(!b.col&&b.col!==undefined)continue; // glass
    if(b.max[1]<=0&&b.min[1]<=-.29&&b.max[0]-b.min[0]>15)continue; // floors are tiled
    const d=sub(b.max,b.min),c=mul(add(b.min,b.max),.5);
    m.box(c[0],c[1],c[2],d[0],d[1],d[2],b.col||[.30,.33,.30]);
    // painted lower half and skirting on tall walls
    if(d[1]>2.5&&b.min[1]===0){const tx=d[0]<d[2]?.014:-.004,tz=d[0]<d[2]?-.004:.014;
      m.box(c[0],.45,c[2],d[0]+tx,.9,d[2]+tz,LOW);m.box(c[0],.9,c[2],d[0]+tx*2,.04,d[2]+tz*2,TRIM)}
  }
  for(const d of LOBBY.deco)m.box(...d);
  for(const q of RAMPS){
    const base=LOBBY.STATIC[1].max[1],along=q.axis==='x';
    const P=(u,v)=>{const x=along?q.x0+(q.x1-q.x0)*u:q.x0+(q.x1-q.x0)*v,z=along?q.z0+(q.z1-q.z0)*v:q.z0+(q.z1-q.z0)*u;return[x,base+q.h0+(q.h1-q.h0)*u+.004,z]};
    const G=(u,v)=>{const p=P(u,v);return[p[0],base,p[2]]},quad=(a,b,c,d,col)=>{const n=norm(cross(sub(b,a),sub(d,a)));m.tri([a,b,c,a,c,d],n[1]<0?mul(n,-1):n,col)};
    for(let i=0;i<8;i++)quad(P(i/8,0),P((i+1)/8,0),P((i+1)/8,1),P(i/8,1),i%2?[.42,.27,.12]:[.34,.21,.09]);
    for(const v of[0,1])quad(G(0,v),G(1,v),P(1,v),P(0,v),[.16,.17,.2]);
    for(const u of[0,1])quad(G(u,0),G(u,1),P(u,1),P(u,0),[.16,.17,.2]);
    const top=q.h1>q.h0?1:0;m.bar(add(P(top,0),[0,.01,0]),add(P(top,1),[0,.01,0]),.06,[.8,.6,.05]);
  }
  for(const w of L.windows){
    const b=(a,y,sa,sy,col=TRIM)=>w.axis?m.box(w.at,y,a,.07,sy,sa,col):m.box(a,y,w.at,sa,sy,.07,col);
    for(const y of[w.y0,(w.y0+w.y1)/2,w.y1])b(w.c,y,w.w,.05);
    for(const a of[w.c-w.w/2,w.c,w.c+w.w/2])b(a,(w.y0+w.y1)/2,.05,w.y1-w.y0);
  }
  let q=11;const rnd=()=>(q=(q*16807)%2147483647)/2147483647;
  for(let i=0;i<900;i++)m.box(-33.6+rnd()*67.2,.003+rnd()*.003,-45.6+rnd()*49.4,.08+rnd()*.14,.002,.06+rnd()*.18,[.33,.32,.27]);
  return m;
}
// ---------- rendering ----------
let pcTex,pcKey,boardTex,boardKey,builtStaff,jointMesh,palmMesh,fingerMesh,gloveMesh,hpTex,hpKey,lights=[],builtFor=null,wheelMesh,capMesh,lensMesh,chunkMesh,sparkMesh,bloodMesh,holeMesh,poolMesh,plateMesh,headMesh,gl,prog={},room,propMesh={},handMesh,armMesh,torsoMesh,outside,dynBuf,rainBuf,quadBuf,hudTex,menuTex,hudKey='',menuKey='';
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
  const u={};for(const n of['vp','m','eye','t','tex','Ls','nL','Fp','Fd','nF','clean','skin'])u[n]=gl.getUniformLocation(p,n);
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
const meshVao=m=>Object.assign(vao(m.v,[3,3,3]),{clean:m.clean,skin:m.skin});
function buildScenery(){
  for(const m of[room,outside,rainBuf])if(m){gl.deleteVertexArray(m.a);gl.deleteBuffer(m.b)}
  builtFor=L;builtStaff=S.staff;
  room=meshVao(buildLobby());
  const sky=Mesh(),rain=[];
  for(const w of L.windows){
    const at=w.at+w.out*1.1,cy=(w.y0+w.y1)/2;
    w.axis?sky.box(at,cy,w.c,.05,w.y1-w.y0+3,w.w+5,[.10,.16,.34]):sky.box(w.c,cy,at,w.w+5,w.y1-w.y0+3,.05,[.10,.16,.34]);
    for(let i=0;i<(L===LOBBY?70:320);i++){
      const a=w.c+(Math.random()-.5)*(w.w+1),o=w.at+w.out*(.3+Math.random()*.6),y=Math.random()*2.4,q=Math.random();
      const v=w.axis?[o,y,a,q,w.y0-.9]:[a,y,o,q,w.y0-.9];rain.push(...v,...v);
    }
  }
  outside=meshVao(sky);rainBuf=vao(rain,[4,1]);
  lights=L.windows.map(w=>{const i=w.at-w.out*.35,y=(w.y0+w.y1)/2+.15;return w.axis?[i,y,w.c]:[w.c,y,i]});
  lights.push([-6,1.9,-5],[-3,2.6,-4.5],[-10,2.6,-5]); // the staff room has its lamps on
}
function initGL(context){

  gl=context;
  prog.lit=shader(`
layout(location=0)in vec3 p;layout(location=1)in vec3 n;layout(location=2)in vec3 c;
uniform mat4 vp,m;out vec3 wp,wn,col,lp;
void main(){vec4 w=m*vec4(p,1.);wp=w.xyz;lp=p;wn=mat3(m)*n;col=c;gl_Position=vp*w;}`,`
in vec3 wp,wn,col,lp;uniform vec3 eye;uniform float t,clean,skin;uniform vec3 Ls[16];uniform int nL;uniform vec3 Fp[4],Fd[4];uniform int nF;out vec4 o;
float h(vec3 p){return fract(sin(dot(p,vec3(12.9898,78.233,37.719)))*43758.5453);}
float noise(vec3 p){vec3 i=floor(p),f=fract(p);f=f*f*(3.-2.*f);
 return mix(mix(mix(h(i),h(i+vec3(1,0,0)),f.x),mix(h(i+vec3(0,1,0)),h(i+vec3(1,1,0)),f.x),f.y),
            mix(mix(h(i+vec3(0,0,1)),h(i+vec3(1,0,1)),f.x),mix(h(i+vec3(0,1,1)),h(i+vec3(1,1,1)),f.x),f.y),f.z);}
void main(){
 vec3 n=normalize(wn);
 float grime=.68+.4*noise(lp*3.1)+.22*noise(lp*13.)-.12*noise(wp*1.3);
 vec3 light=vec3(.052,.058,.078);
 for(int i=0;i<nL;i++){vec3 L=Ls[i]-wp;float d=length(L);L/=d;
  light+=vec3(.34,.50,.95)*(max(dot(n,L),0.)*.8+.2)*2.3/(1.+.2*d*d+.004*d*d*d*d);}
 for(int i=0;i<nF;i++){vec3 L=Fp[i]-wp;float d=length(L);L/=d;
  light+=vec3(1.,.9,.68)*smoothstep(.87,.96,dot(-L,Fd[i]))*(abs(dot(n,L))*.75+.25)*3./(1.+.04*d*d);}
 vec3 base=col;float nail=step(1.5,col.r);base.r-=2.*nail;
 vec3 shine=vec3(0.);
 if(skin>.5){ // pores and fine lines, softer light that wraps round, and a sheen
  float pore=noise(lp*190.),grain=noise(lp*75.);
  base*=mix(.9+.13*pore+.08*grain,1.,nail);
  vec3 bump=vec3(noise(lp*120.+7.),noise(lp*120.+19.),noise(lp*120.+31.))-.5;
  vec3 bn=normalize(n+bump*.35*(1.-nail)),V=normalize(eye-wp);
  light=vec3(.085,.075,.075);
  for(int i=0;i<nL;i++){vec3 L=Ls[i]-wp;float d=length(L);L/=d;float a=2.3/(1.+.2*d*d+.004*d*d*d*d);
   vec3 lc=vec3(.62,.62,.78);
   light+=lc*max((dot(bn,L)+.45)/1.45,0.)*a*.8+vec3(.09,.015,.005)*a*(1.-abs(dot(bn,L)));
   shine+=lc*pow(max(dot(bn,normalize(L+V)),0.),mix(18.,90.,nail))*a*mix(.07,.55,nail);}
  for(int i=0;i<nF;i++){vec3 L=Fp[i]-wp;float d=length(L);L/=d;float a=smoothstep(.87,.96,dot(-L,Fd[i]))*3./(1.+.04*d*d);
   light+=vec3(1.,.9,.68)*max((dot(bn,L)+.4)/1.4,0.)*a;shine+=vec3(1.,.9,.7)*pow(max(dot(bn,normalize(L+V)),0.),mix(18.,90.,nail))*a*mix(.06,.4,nail);}
 }
 vec3 c=base*mix(grime,mix(.93+.12*noise(lp*40.),1.,skin),clean)*light*1.7+shine*clean;
 c=mix(c,vec3(.006,.008,.015),clamp((length(wp-eye)-1.5)*.09,0.,.6));
 o=vec4(pow(c,vec3(.8)),1.);}`);
  prog.rain=shader(`
layout(location=0)in vec4 p;layout(location=1)in float base;uniform mat4 vp;uniform float t;out float a;
void main(){float y=base+mod(p.y-t*(3.2+p.w),2.4)+.2;gl_Position=vp*vec4(p.x-y*.08,y+((gl_VertexID&1)==1?.13:0.),p.z,1.);a=(gl_VertexID&1)==1?.1:.55;}`,`
in float a;out vec4 o;void main(){o=vec4(.45,.58,.85,a);}`);
  prog.tex=shader(`
layout(location=0)in vec2 p;uniform mat4 vp,m;out vec2 uv;
void main(){uv=vec2(p.x+.5,.5-p.y);gl_Position=vp*m*vec4(p,0.,1.);}`,`
in vec2 uv;uniform sampler2D tex;out vec4 o;void main(){o=texture(tex,uv);}`);
  for(const k of ORDER){const m=Mesh();PROPS[k].draw(m);propMesh[k]=meshVao(m)}
  
  const hand=Mesh().box(0,0,.02,.1,.07,.11,SKIN).box(0,.02,.04,.11,.055,.1,FUR);
  for(let i=0;i<4;i++)hand.box(-.036+i*.024,-.008,-.055,.021,.034,.06,SKIN);
  hand.box(0,0,.1,.085,.07,.07,FUR);handMesh=meshVao(hand);
  palmMesh=meshVao(Mesh().box(0,0,.02,.1,.07,.11,SKIN).box(0,.02,.04,.11,.055,.1,FUR).box(0,0,.1,.085,.07,.07,FUR));
  fingerMesh=meshVao(Mesh().box(0,0,-.5,1,.032,1,SKIN));
  gloveMesh=meshVao(Mesh().ball(0,0,-.015,.085,.075,.095,[.75,.04,.03]).ball(.06,-.02,.01,.035,.035,.05,[.75,.04,.03]).box(0,0,.075,.1,.09,.04,[.85,.85,.85]));
  hpTex=makeTex(256,112);
  armMesh=meshVao(Mesh().cyl(0,.5,0,.065,1,FUR,8,.048));
  torsoMesh=meshVao(Mesh().box(0,-.36,.1,.36,.26,.22,FUR).box(0,-.36,-.015,.22,.19,.02,SKIN).box(0,-.53,.11,.28,.12,.2,FUR));
  jointMesh=meshVao(Mesh().ball(0,0,0,1,1,1,[.075,.07,.07],10));
  capMesh=meshVao(Mesh().cyl(0,0,0,1,1,[.85,.03,.03],14));
  chunkMesh=meshVao(Mesh().box(0,0,0,1,1,1,[1.6,.05,.04]));
  sparkMesh=meshVao(Mesh().box(0,0,0,1,1,1,[14,6,1]));
  bloodMesh=meshVao(Mesh().box(0,0,0,1,1,1,[.9,.015,.015]));
  holeMesh=meshVao(Mesh().box(0,0,0,1,1,1,[.015,0,0]));
  poolMesh=meshVao(Mesh().cyl(0,0,0,1,1,[.55,.01,.01],10));
  plateMesh=meshVao(Mesh().box(0,0,0,.056,.016,.07,[.3,.32,.36]));
  lensMesh=meshVao(Mesh().cyl(0,0,0,1,1,[14,12,8],14));
  {const w=Mesh(),P=i=>[Math.cos(i*Math.PI/8)*.125,Math.sin(i*Math.PI/8)*.125,0];
    for(let i=0;i<16;i++)w.bar(P(i),P(i+1),.028,DARK);
    w.bar(P(0),P(8),.016,STEEL).bar([0,0,0],P(12),.016,STEEL).box(0,.125,0,.035,.035,.035,[.7,.06,.04]);
    wheelMesh=meshVao(w);}
  headMesh=meshVao(Mesh().box(0,0,.01,.2,.2,.2,FUR).box(0,-.035,-.1,.14,.1,.05,SKIN).box(0,.045,-.095,.17,.035,.03,FUR)
    .box(-.042,.018,-.108,.022,.018,.006,DARK).box(.042,.018,-.108,.022,.018,.006,DARK).box(0,.11,.02,.11,.05,.14,FUR));
  quadBuf=vao([-.5,-.5,.5,-.5,.5,.5,-.5,-.5,.5,.5,-.5,.5],[2]);
  hudTex=makeTex(1024,448);pcTex=makeTex(512,336);boardTex=makeTex(640,500);pcKey=boardKey=null;nameTags.clear();menuTex=makeTex(1280,Math.round(1280*MH/MW));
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
  const others=NET.peers.size;
  const card=[S.room?'ROOM: '+S.room.toUpperCase():'PUBLIC LOBBY',
    NET.status==='online'?(others===1?'1 other gorilla here':others+' other gorillas here'):NET.status==='connecting'?'Connecting...':'Offline: exploring alone',
    S.hint?'Press B to spawn something':'B: spawn items   Y: settings',...(S.staff?['Staff key accepted']:[])];
  const key=S.level+card.join('|');
  if(hudKey!==key){
    hudKey=key;const{g}=hudTex,[title,...lines]=card;
    panel(g,1024,448);g.fillStyle='#8fb0ff';g.font='bold 62px sans-serif';g.fillText(title,512,82);
    g.fillStyle='#d5dcee';g.font='46px sans-serif';lines.forEach((l,i)=>g.fillText(l,512,190+i*74));
    upload(hudTex);
  }
  const k=[S.menu.mode,S.menu.typing,S.menu.text,S.name,S.room,S.menu.page,S.menu.hover,S.set.rain,S.set.vol,S.set.gore].join(':');
  if(S.menu.open&&menuKey!==k){
    menuKey=k;const{g,c}=menuTex,q=c.width/MW;
    panel(g,c.width,c.height);g.fillStyle='#8fb0ff';g.font='bold 54px sans-serif';g.fillText(({settings:'SETTINGS',pc:S.menu.typing==='name'?'YOUR NAME':S.menu.typing==='room'?'ROOM CODE':'COMPUTER'}[S.menu.mode]||'SPAWN MENU')+'  v29',c.width/2,58);
    g.fillStyle='#40568a';g.fillRect(30,(MH/2-.115)*q,c.width-60,4);
    if(S.menu.mode==='settings'){
      g.fillStyle='#d5dcee';g.font='44px sans-serif';g.textAlign='left';
      for(const[t,y]of[['Rain volume',.05],['Overall volume',-.08],['Gore',-.21]])g.fillText(t,50,(MH/2-y)*q);
      g.textAlign='center';for(const[v,y]of[[S.set.rain,.05],[S.set.vol,-.08]])g.fillText(v*10+'%',(.245+MW/2)*q,(MH/2-y)*q);
    }
    if(S.menu.mode==='pc'){
      g.fillStyle='#d5dcee';g.font='bold 50px sans-serif';
      if(S.menu.typing)g.fillText((S.menu.text||'')+'_',c.width/2,(MH/2-.155)*q);
      else g.fillText('Name: '+S.name+'     Room: '+(S.room?S.room.toUpperCase():'public'),c.width/2,(MH/2-.1)*q,c.width-60);
    }
    buttons().forEach((b,i)=>{
      const x=(b.x+MW/2)*q,y=(MH/2-b.y)*q,w=b.w*q,h=b.h*q;
      const on=b.cat!==undefined&&b.cat===S.menu.page;
      g.fillStyle=i===S.menu.hover?'#3d5da8':on?'#8fb0ff':b.set==='gore'&&S.set.gore?'#8a1c1c':b.item?'#182444':'#24345e';g.fillRect(x-w/2,y-h/2,w,h);
      g.fillStyle=on&&i!==S.menu.hover?'#0a1020':'#e6ecff';g.font=(b.item?'40px':'bold 42px')+' sans-serif';g.fillText(b.label,x,y);
    });
    if(S.menu.mode==='spawn'&&S.menu.page===null){g.fillStyle='#66759c';g.font='40px sans-serif';g.fillText('Pick a category',c.width/2,c.height*.62)}
    upload(menuTex);
  }
}
const nameTags=new Map();
const playerList=()=>[S.name,...[...NET.peers.values()].map(p=>p.name||'GORILLA')];
function nameTag(name){
  let t=nameTags.get(name);
  if(!t){
    t=makeTex(512,96);const{g}=t;g.fillStyle='rgba(8,12,24,.75)';g.fillRect(0,0,512,96);
    g.fillStyle='#fff';g.font='bold 58px sans-serif';g.textAlign='center';g.textBaseline='middle';g.fillText(name,256,50,490);upload(t);
    nameTags.set(name,t);if(nameTags.size>24){const[old,v]=nameTags.entries().next().value;gl.deleteTexture(v.t);nameTags.delete(old)}
  }
  return t;
}
function drawScreens(vp){
  gl.useProgram(prog.tex.p);gl.uniformMatrix4fv(prog.tex.u.vp,false,vp);gl.uniform1i(prog.tex.u.tex,0);
  const key=S.name+'|'+S.room;
  if(pcKey!==key){
    pcKey=key;const{g}=pcTex;g.fillStyle='#06140c';g.fillRect(0,0,512,336);g.textAlign='center';g.textBaseline='middle';
    g.fillStyle='#6dff9d';g.font='bold 40px monospace';g.fillText('SCHOOL COMPUTER',256,45);
    g.font='30px monospace';g.fillText('NAME: '+S.name,256,130);g.fillText('ROOM: '+(S.room?S.room.toUpperCase():'PUBLIC'),256,180);
    g.fillStyle='#2f9e5a';g.fillText('touch the desk',256,280);upload(pcTex);
  }
  const who=playerList(),listed=who.join()+S.room;
  if(boardKey!==listed){
    boardKey=listed;const{g}=boardTex;panel(g,640,500);g.fillStyle='#8fb0ff';g.font='bold 46px sans-serif';
    g.fillText(S.room?'ROOM '+S.room.toUpperCase():'PUBLIC LOBBY',320,48,610);g.font='32px sans-serif';g.fillText(who.length+(who.length===1?' player':' players'),320,98);
    g.fillStyle='#e6ecff';g.font='34px sans-serif';
    who.forEach((n,i)=>{g.fillStyle=i?'#e6ecff':'#7dffa0';g.fillText(i?n:n+' (you)',who.length>6?(i<6?170:470):320,155+(i%6)*57,who.length>6?290:600)});
    upload(boardTex);
  }
  drawQuad(boardTex,[1.835,1.47,-4.1],[0,0,1],[0,1,0],[-1,0,0],.9,.7);
  drawQuad(pcTex,[PC_SCREEN[0]+.012,PC_SCREEN[1],PC_SCREEN[2]],[0,0,1],[0,1,0],[-1,0,0],.5,.33);
  for(const p of NET.peers.values()){
    if(!p.name)continue;
    const at=add(p.h,[0,.3,0]),f=sub(S.head,at),n=norm([f[0],0,f[2]]);
    drawQuad(nameTag(p.name),at,cross([0,1,0],n),[0,1,0],n,.42,.079);
  }
}
function drawMesh(m,model){gl.uniform1f(prog.lit.u.clean,m.clean?1:0);gl.uniform1f(prog.lit.u.skin,m.skin?1:0);gl.uniformMatrix4fv(prog.lit.u.m,false,model);gl.bindVertexArray(m.a);gl.drawArrays(gl.TRIANGLES,0,m.n)}
function drawFingers(h){
  const at=q=>add(h.draw,rot(h.rot,q));
  drawMesh(palmMesh,basis(h.rot[0],h.rot[1],h.rot[2],h.draw));
  const segment=(from,a,length,wide)=>{ // a finger bone bent a radians toward the palm; returns its tip
    const y=rot(h.rot,[0,Math.cos(a),-Math.sin(a)]),z=rot(h.rot,[0,Math.sin(a),Math.cos(a)]);
    drawMesh(fingerMesh,basis(mul(h.rot[0],wide),y,mul(z,length),at(from)));
    return add(from,[0,-Math.sin(a)*length,-Math.cos(a)*length]);
  };
  for(let i=0;i<4;i++){
    const c=h.curl?h.curl[(i===(h.right?0:3))?0:1]:0; // index finger follows the trigger, the rest follow grip
    const mid=segment([-.036+i*.024,-.008,-.04],c*1.5,.034,.021);segment(mid,c*3.1,.03,.02);
  }
  const c=h.curl?Math.max(...h.curl):0,side=h.right?-1:1;
  segment([side*.056,-.012-c*.016,.012-c*.035],c*.8,.042,.024);
}
function drawWheel(o){
  const a=o.wheel||0,x=[1,0,0],y=norm([0,.11,.05]);
  const X=add(mul(x,Math.cos(a)),mul(y,Math.sin(a))),Y=add(mul(x,-Math.sin(a)),mul(y,Math.cos(a)));
  drawMesh(wheelMesh,basis(rot(o.R,X),rot(o.R,Y),rot(o.R,cross(X,Y)),toWorld(o,PROPS[o.type].wheel)));
}
function limb(a,b){
  const d=sub(b,a),l=len(d)||1,y=norm(d),x=norm(cross(y,Math.abs(y[1])>.9?[1,0,0]:[0,1,0]));
  drawMesh(armMesh,basis(x,mul(y,l),cross(x,y),a));
}
// head and chest are built from these boxes: [centre, size, colour]
const FUR=[.085,.08,.085],SKIN=[.2,.17,.17];
const HEAD_BOXES=[[0,0,.01,.2,.2,.2,FUR],[0,-.035,-.1,.14,.1,.05,SKIN],[0,.045,-.095,.17,.035,.03,FUR],
  [-.042,.018,-.108,.022,.018,.006,DARK],[.042,.018,-.108,.022,.018,.006,DARK],[0,.11,.02,.11,.05,.14,FUR]];
const TORSO_BOXES=[[0,-.36,.1,.36,.26,.22,FUR],[0,-.36,-.015,.22,.19,.02,SKIN],[0,-.53,.11,.28,.12,.2,FUR]];
// the same shape out of small cubes, with everything along each bullet's path taken away
function holedMesh(boxes,wounds,r){
  const lo=[0,1,2].map(a=>Math.min(...boxes.map(b=>b[a]-b[a+3]/2))),hi=[0,1,2].map(a=>Math.max(...boxes.map(b=>b[a]+b[a+3]/2)));
  const V=.0115,N=lo.map((v,a)=>Math.ceil((hi[a]-v)/V-.01)),cells=new Map();
  const RED=[[.62,.02,.02],[.36,.0,.01],[.82,.07,.05]];
  for(let i=0;i<N[0];i++)for(let j=0;j<N[1];j++)for(let k=0;k<N[2];k++){
    const p=[lo[0]+(i+.5)*V,lo[1]+(j+.5)*V,lo[2]+(k+.5)*V];
    let col=null;for(const b of boxes)if([0,1,2].every(a=>Math.abs(p[a]-b[a])<=b[a+3]/2+V*.3))col=b[6];
    if(!col)continue;
    const noise=Math.abs(Math.sin(i*12.9+j*78.2+k*37.7)*43758.5)%1;
    let gap=1e9;for(const w of wounds){const d=norm(w.d),v=sub(p,w.o),t=dot(v,d),
      // the exit side is torn wider than the way in
      wide=r*(1+clamp(t/.2,0,1)*.3);gap=Math.min(gap,len(sub(v,mul(d,t)))-wide-(noise-.5)*.02)}
    if(gap<0)continue;
    cells.set(i+','+j+','+k,{p,col:gap<.026?RED[noise*3|0]:col});
  }
  const m=Mesh();
  for(const[key,c]of cells){
    const at=key.split(',').map(Number);
    for(let a=0;a<3;a++)for(const s of[-1,1]){
      const nb=[...at];nb[a]+=s;if(cells.has(nb.join(',')))continue;
      const n=[0,0,0];n[a]=s;const b=(a+1)%3,d=(a+2)%3;
      const q=[[-1,-1],[1,-1],[1,1],[-1,1]].map(([x,y])=>{const v=[...c.p];v[a]+=s*V/2;v[b]+=x*V/2;v[d]+=y*V/2;return v});
      m.tri([q[0],q[1],q[2],q[0],q[2],q[3]],n,c.col);
    }
  }
  return m;
}
const woundCache=new Map();
function woundMesh(n,k){
  const list=(n.wounds||[]).filter(w=>w.k===k);if(!list.length)return null;
  const key=k+JSON.stringify(list);let m=woundCache.get(key);
  if(!m){
    m=meshVao(holedMesh(k?TORSO_BOXES:HEAD_BOXES,list,HOLE_R[k]));m.clean=true;woundCache.set(key,m);
    if(woundCache.size>16){const[old,v]=woundCache.entries().next().value;gl.deleteVertexArray(v.a);gl.deleteBuffer(v.b);woundCache.delete(old)}
  }
  return m;
}
function drawNpc(n){
  const p=n.p,up=norm(sub(p[1],p[2])),sideRaw=sub(p[4],p[3]),side=norm(sub(sideRaw,mul(up,dot(sideRaw,up)))),back=cross(side,up);
  // the torso mesh hangs below its origin, like the player's
  const spine=norm(add(up,mul(back,.3))),tb=norm(sub(back,mul(spine,dot(back,spine)))),ts=cross(spine,tb);
  drawMesh(woundMesh(n,1)||torsoMesh,basis(ts,spine,tb,add(p[1],add(mul(spine,.3),mul(tb,-.09)))));
  const gone=n.off&1;
  if(n.limp||!n.hb)n.hb=back;
  const[hx,hu,hz]=headAxes(n);
  drawMesh(woundMesh(n,0)||headMesh,basis(hx,hu,hz,p[0]));
  const ball=(at,z)=>drawMesh(jointMesh,basis([z,0,0],[0,z,0],[0,0,z],at));
  if(!gone){limb(add(p[1],mul(spine,.06)),p[0]);ball(add(p[1],mul(spine,.08)),.075)}
  if(!(n.off&2))ball(p[9],.072);if(!(n.off&4))ball(p[10],.072);
  if(!(n.off&8))ball(p[5],.058);if(!(n.off&16))ball(p[6],.058);
  if(!(n.off&32))ball(p[14],.048);if(!(n.off&64))ball(p[15],.048);
  const cap=(at,axis,r_)=>{const y=norm(axis),x=norm(cross(y,Math.abs(y[1])>.9?[1,0,0]:[0,1,0]));drawMesh(capMesh,basis(mul(x,r_),mul(y,.03),mul(cross(x,y),r_),at))};
  if(gone){cap(add(p[1],mul(spine,.085)),spine,.085);cap(add(p[0],mul(hu,-.105)),hu,.08)}
  n.hd=n.hd||[];
  [[3,9,5,12,14,7,side,2,8,32],[4,10,6,13,15,8,side,4,16,64]].forEach(([socket,top,elbow,e2,wrist,hand,axis,sh,el,wr],k)=>{
    const lost=(n.gone||0)>>k*3,upper=!(lost&1),fore=!(lost&2),fist=!(lost&4); // pieces shot to bits are not drawn
    if(n.off&sh){cap(p[socket],axis,.075);if(upper)cap(p[top],sub(p[top],p[elbow]),.062)}
    if(n.off&el){if(upper)cap(p[elbow],sub(p[elbow],p[top]),.062);if(fore)cap(p[e2],sub(p[e2],p[wrist]),.06)}
    if(upper)limb(p[top],p[elbow]);if(fore)limb(p[e2],p[wrist]);
    const attached=!(n.off&wr);
    const f=attached?norm(sub(p[hand],p[e2])):n.hd[k]||norm(sub(p[wrist],p[e2]));n.hd[k]=f;
    if(!attached){if(fore)cap(p[wrist],f,.052);if(fist)cap(add(p[hand],mul(f,-.04)),f,.052)}
    const z=mul(f,-1),x=norm(cross(Math.abs(z[1])>.9?back:[0,1,0],z));
    if(fist)drawMesh(n.kind==='monker'?gloveMesh:handMesh,basis(x,cross(z,x),z,p[hand]));
  });
}
function drawQuad(tex,pos,right,up,n,w,h){
  gl.uniformMatrix4fv(prog.tex.u.m,false,basis(mul(right,w),mul(up,h),n,pos));
  gl.bindTexture(gl.TEXTURE_2D,tex.t);gl.bindVertexArray(quadBuf.a);gl.drawArrays(gl.TRIANGLES,0,6);
}
function render(vp,eye,time){
  if(builtFor!==L||builtStaff!==S.staff)buildScenery();
  paintUI();
  gl.enable(gl.DEPTH_TEST);gl.disable(gl.BLEND);gl.disable(gl.CULL_FACE);
  let u=prog.lit.u;gl.useProgram(prog.lit.p);
  gl.uniformMatrix4fv(u.vp,false,vp);gl.uniform3fv(u.eye,eye);gl.uniform1f(u.t,time);
  const near=[...lights].sort((a,b)=>len(sub(a,S.head))-len(sub(b,S.head))).slice(0,14);
  gl.uniform3fv(u.Ls,new Float32Array(near.flat()));gl.uniform1i(u.nL,near.length);
  // the four nearest lit flashlights, yours or anyone's
  const torches=[...S.objs,...(S.level==='lobby'?ghosts():[])].filter(o=>o.type==='flashlight'&&!o.dark).sort((a,b)=>len(sub(a.p,S.head))-len(sub(b.p,S.head))).slice(0,4);
  gl.uniform1i(u.nF,torches.length);
  if(torches.length){gl.uniform3fv(u.Fp,new Float32Array(torches.flatMap(o=>{ori(o);return toWorld(o,[0,.04,-.13])})));
    gl.uniform3fv(u.Fd,new Float32Array(torches.flatMap(o=>mul(o.R[2],-1))))}
  drawMesh(room,IDENT);drawMesh(outside,IDENT);
  for(const o of torches){ // glowing lens
    const m=basis(o.R[0],o.R[2],mul(o.R[1],-1),toWorld(o,[0,.04,-.121]));drawMesh(lensMesh,mm(m,new Float32Array([.034,0,0,0,0,.004,0,0,0,0,.034,0,0,0,0,1])))}
  for(const o of S.objs){ori(o);drawMesh(propMesh[o.type],basis(o.R[0],o.R[1],o.R[2],o.p));if(isKart(o))drawWheel(o)}
  for(const n of allNpcs())drawNpc(n);
  const cube=(p,z,mesh)=>drawMesh(mesh,basis([z,0,0],[0,z,0],[0,0,z],p));
  if(S.set.gore){
    for(const q of S.pools)drawMesh(poolMesh,basis([q.r,0,0],[0,.002,0],[0,0,q.r],q.p));
  }
  // magazine in the gun, and a light for every round left
  for(const o of[...S.objs,...(S.level==='lobby'?ghosts():[])]){
    if(o.type!=='gun'&&o.type!=='ammo')continue;
    ori(o);const gun=o.type==='gun';
    if(gun&&!hasMag(o))continue;
    if(gun)drawMesh(plateMesh,basis(o.R[0],o.R[1],o.R[2],toWorld(o,[0,-.006,.085])));
    for(let i=0;i<roundsIn(o);i++)cube(toWorld(o,gun?[0,.171,.11-i*.012]:[.023,.015+i*.0065,0]),gun?.008:.005,sparkMesh);
  }
  for(const b of S.bits){const z=b.size*Math.min(1,b.t*3);drawMesh(b.blood?bloodMesh:b.hot?sparkMesh:chunkMesh,basis([z,0,0],[0,z,0],[0,0,z],b.p))}
  // other players and their items
  if(S.level==='lobby'){
    for(const o of ghosts()){drawMesh(propMesh[o.type],basis(o.R[0],o.R[1],o.R[2],o.p));if(isKart(o))drawWheel(o)}
    for(const p of NET.peers.values()){
      const bk=norm([-p.f[0],0,-p.f[2]]),side=cross([0,1,0],bk);
      drawMesh(headMesh,basis(side,[0,1,0],bk,p.h));drawMesh(torsoMesh,basis(side,[0,1,0],bk,p.h));
      p.a.forEach((h,i)=>{if(!h)return;
        const sh=add(p.h,add(mul(side,i?.18:-.18),[0,-.2,0])),a=sub(add(h.p,mul(h.R[2],.1)),sh),l=len(a)||1,y=norm(a);
        const x=norm(cross(y,Math.abs(y[1])>.9?[1,0,0]:[0,1,0]));
        drawMesh(armMesh,basis(x,mul(y,l),cross(x,y),sh));drawMesh(handMesh,basis(h.R[0],h.R[1],h.R[2],h.p))});
    }
  }
  // gorilla body, arms and hands
  const f=norm([S.fwd[0],0,S.fwd[2]]),back=mul(f,-1),rt=cross([0,1,0],back);
  drawMesh(torsoMesh,basis(rt,[0,1,0],back,S.head));
  for(const h of S.hands){
    if(!h.p||!h.rot)continue;
    const wrist=add(h.draw,mul(h.rot[2],.1)),a=sub(wrist,h.shoulder),l=len(a)||1,y=norm(a);
    const x=norm(cross(y,Math.abs(y[1])>.9?[1,0,0]:[0,1,0])),z=cross(x,y);
    drawMesh(armMesh,basis(x,mul(y,l),z,h.shoulder));
    drawFingers(h);
  }
  gl.enable(gl.BLEND);gl.blendFunc(gl.SRC_ALPHA,gl.ONE_MINUS_SRC_ALPHA);
  drawScreens(vp);
  const lh=S.hands[0];
  if(lh.p&&lh.rot){
    const key=S.hp+':'+(S.ko>0);
    if(hpKey!==key){
      hpKey=key;const{g}=hpTex;panel(g,256,112);
      g.fillStyle=S.hp>50?'#7dffa0':S.hp>20?'#ffd166':'#ff5a5a';g.font='bold 46px sans-serif';g.fillText(S.ko>0?'KO!':S.hp+'/100',128,44);
      g.fillStyle='#232c44';g.fillRect(20,78,216,18);g.fillStyle=S.hp>50?'#35c46a':S.hp>20?'#d9a521':'#d32f2f';g.fillRect(20,78,216*S.hp/100,18);
      upload(hpTex);
    }
    const at=add(lh.draw,add(mul(lh.rot[2],.12),[0,.065,0])),n=norm(sub(S.head,at)),right=norm(cross([0,1,0],n));
    gl.useProgram(prog.tex.p);gl.uniformMatrix4fv(prog.tex.u.vp,false,vp);gl.uniform1i(prog.tex.u.tex,0);
    drawQuad(hpTex,at,right,cross(n,right),n,.11,.048);
  }
  gl.useProgram(prog.rain.p);gl.uniformMatrix4fv(prog.rain.u.vp,false,vp);gl.uniform1f(prog.rain.u.t,time%1000);
  gl.depthMask(false);gl.bindVertexArray(rainBuf.a);gl.drawArrays(gl.LINES,0,rainBuf.n);
  gl.disable(gl.BLEND);
  if(S.shots.length){ // tracers
    const v=[];for(const q of S.shots)for(const e of[q.a,q.b])v.push(...e,0,1,0,9,7,3);
    const t=vao(v,[3,3,3]);gl.useProgram(prog.lit.p);gl.uniformMatrix4fv(prog.lit.u.m,false,IDENT);
    gl.bindVertexArray(t.a);gl.drawArrays(gl.LINES,0,t.n);gl.deleteVertexArray(t.a);gl.deleteBuffer(t.b);
  }
  gl.enable(gl.BLEND);
  // UI on top so walls never hide it
  gl.disable(gl.DEPTH_TEST);gl.useProgram(prog.tex.p);gl.uniformMatrix4fv(prog.tex.u.vp,false,vp);gl.uniform1i(prog.tex.u.tex,0);
  if(S.tut&&!S.menu.open&&(S.hint||S.lobbyFor<9)){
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
// info panel drifts to sit just above the line of sight
function followHud(dt){
  const f=norm([S.fwd[0],0,S.fwd[2]]);
  const want=sub(add(add(S.head,mul(f,1.05)),[0,.22,0]),S.rig);
  if(!S.tut)S.tut=want;else S.tut=add(S.tut,mul(sub(want,S.tut),1-Math.exp(-3*dt)));
}

// ---------- audio (all synthesised) ----------
// seamless stereo rain loop: soft wash, fine splashes, taps on the glass, a few drips, distant rumble
function makeRain(sr){
  const N=sr*14,F=sr,out=[new Float32Array(N),new Float32Array(N)];
  let seed=12345;const rnd=()=>(seed=(seed*16807)%2147483647)/2147483647;
  const lp=f=>1-Math.exp(-6.2832*f/sr);
  for(let ch=0;ch<2;ch++){
    const t=new Float32Array(N+F);let b0=0,b1=0,b2=0,a=0,a2=0,h=0,br=0,br2=0;
    for(let i=0;i<N+F;i++){
      const w=rnd()*2-1;
      b0=.99765*b0+w*.099046;b1=.963*b1+w*.2965164;b2=.57*b2+w*1.0526913;
      const pink=(b0+b1+b2+w*.1848)*.2;
      a+=lp(3200)*(pink-a);a2+=lp(5000)*(a-a2);h+=lp(280)*(a2-h); // no harsh top, no boom
      br+=lp(140)*(w-br);br2+=lp(140)*(br-br2);
      t[i]=(a2-h)*(1+.14*Math.sin(6.2832*2*i/N+ch)+.09*Math.sin(6.2832*5*i/N))*.55+br2*.35;
    }
    for(let i=0;i<F;i++){const k=i/F;t[i]=t[i]*Math.sin(k*1.5708)+t[N+i]*Math.cos(k*1.5708)} // crossfade the seam
    out[ch].set(t.subarray(0,N));
  }
  // one splash: a very short burst of noise ringing around frequency f
  const hit=(f,q,ms,vol,pan)=>{
    const at=rnd()*N|0,len=sr*ms/1000|0,w=6.2832*f/sr,al=Math.sin(w)/(2*q),a0=1+al,c=-2*Math.cos(w)/a0,d=(1-al)/a0;
    let x1=0,x2=0,y1=0,y2=0;const gl_=Math.cos(pan*1.5708)*vol,gr=Math.sin(pan*1.5708)*vol;
    for(let i=0;i<len*2;i++){
      const x=i<len?(rnd()*2-1)*Math.min(1,i/24)*Math.exp(-4*i/len):0;
      const y=al/a0*(x-x2)-c*y1-d*y2;x2=x1;x1=x;y2=y1;y1=y;
      const k=(at+i)%N;out[0][k]+=y*gl_;out[1][k]+=y*gr;
    }
  };
  for(let i=0;i<5200;i++)hit(1400+rnd()*3600,1.5,2+rnd()*4,.05+rnd()**3*.22,rnd());
  for(let i=0;i<150;i++)hit(500+rnd()*1100,4,9+rnd()*10,.08+rnd()**2*.3,.15+rnd()*.5);
  for(let i=0;i<11;i++)hit(380+rnd()*300,14,40,.35+rnd()*.3,rnd());
  let e=0;for(const c of out)for(const v of c)e+=v*v;
  const g=.085/Math.sqrt(e/(2*N));
  for(const c of out)for(let i=0;i<N;i++)c[i]=Math.tanh(c[i]*g*1.6)/1.6;
  return out;
}
function startAudio(){
  const ac=new(window.AudioContext||window.webkitAudioContext)();ac.resume();
  const master=ac.createGain();master.gain.value=S.set.vol/10;master.connect(ac.destination);
  const n=ac.createBuffer(1,ac.sampleRate*3,ac.sampleRate),d=n.getChannelData(0);
  for(let i=0,l=0;i<d.length;i++){const w=Math.random()*2-1;l=l*.86+w*.14;d[i]=l+(Math.random()<.0006?w*.7:0)}
  const noise=(type,freq,vol,dur)=>{
    const s=ac.createBufferSource(),f=ac.createBiquadFilter(),g=ac.createGain();
    s.buffer=n;f.type=type;f.frequency.value=freq;g.gain.value=vol;s.connect(f).connect(g).connect(master);
    if(dur){g.gain.setValueAtTime(vol,ac.currentTime);g.gain.exponentialRampToValueAtTime(.001,ac.currentTime+dur);s.start(0,Math.random()*2,dur)}
    else{s.loop=true;s.start()}
  };
  // rain: hiss on the glass, separate droplets, and a low rumble
  const rg=ac.createGain();rg.gain.value=.8;rg.connect(master);
  const[left,right]=makeRain(ac.sampleRate),buf=ac.createBuffer(2,left.length,ac.sampleRate);
  buf.getChannelData(0).set(left);buf.getChannelData(1).set(right);
  const rain=ac.createBufferSource();rain.buffer=buf;rain.loop=true;rain.connect(rg);rain.start();
  rainVolume=d=>{rg.gain.setTargetAtTime(clamp(1.25-d*.07,.4,1.1)*S.set.rain/10,ac.currentTime,.15);master.gain.setTargetAtTime(S.set.vol/10,ac.currentTime,.05)};
  let lastRoll=0;
  sfx=k=>{
    if(k==='pat')noise('lowpass',350,.7,.09);
    else if(k==='rip'){noise('bandpass',700,1.3,.18);noise('lowpass',250,1.2,.2)}
    else if(k==='boom'){noise('lowpass',160,2,.55);noise('bandpass',600,1.4,.25);noise('highpass',1500,.5,.1)}
    else if(k==='punch'){noise('lowpass',220,1.4,.14);noise('bandpass',1100,.5,.05)}
    else if(k==='shot'){noise('highpass',900,.9,.08);noise('lowpass',300,1.2,.16)}
    else if(k==='bump')noise('bandpass',900,.8,.2);
    else if(k==='spawn')noise('lowpass',500,.9,.3);
    else if(k==='roll'){if(ac.currentTime-lastRoll>.11){lastRoll=ac.currentTime;noise('bandpass',260+Math.random()*120,.5,.13)}}
    else{const o=ac.createOscillator(),g=ac.createGain();o.frequency.value=k==='step'?520:760;g.gain.value=.05;
      g.gain.exponentialRampToValueAtTime(.001,ac.currentTime+.18);o.connect(g).connect(master);o.start();o.stop(ac.currentTime+.2)}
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
      trigger:!!b[0]&&(b[0].pressed||b[0].value>.5),grip:!!b[1]&&(b[1].pressed||b[1].value>.5),b:!!b[5]&&b[5].pressed,a:!!b[4]&&b[4].pressed};
    lastLocal[i]=[p.x,p.y,p.z];
  }
  const pad=sources.find(s=>s.handedness==='right'&&s.gamepad),stick=pad&&pad.gamepad.axes&&pad.gamepad.axes.length>2?pad.gamepad.axes[2]:0;
  if(Math.abs(stick)<.3)S.turnReady=true;
  else if(S.turnReady&&Math.abs(stick)>.7&&S.started){S.turnReady=false;snapTurn(Math.sign(stick),rot(yawM(0),input.head));haptic(1,.2,20)}
  const lpad=sources.find(q=>q.handedness==='left'&&q.gamepad);
  S.rawHead=input.head;input.steer=lpad&&lpad.gamepad.axes&&lpad.gamepad.axes.length>2?lpad.gamepad.axes[2]:0;
  update(dt,toPlayer(input));
  netUpdate(dt);
  S.lastRight=input.hands[1]?add(input.hands[1].pos,S.rig):null;
  followHud(dt);
  rainVolume(Math.min(...L.windows.map(w=>len(sub(S.head,w.axis?[w.at,1.5,w.c]:[w.c,1.5,w.at])))));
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
  addEventListener('hashchange',()=>checkStaff().catch(()=>{}));
  await checkStaff().catch(()=>{});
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
      s.updateRenderState({baseLayer:new XRWebGLLayer(s,gl),depthNear:.03,depthFar:110});
      refSpace=await s.requestReferenceSpace('local-floor');
      refSpace.addEventListener('reset',()=>{S.started=false;S.tut=null});
      session=s;S.yaw=0;S.started=false;S.tut=null;lastT=0;
      s.addEventListener('end',()=>{session=null;publish({bye:1});if(NET.ws){const w=NET.ws;NET.ws=null;NET.status='off';w.close()}NET.peers.clear();audio.suspend()});
      s.requestAnimationFrame(frame);
    }catch(e){msg.textContent='Could not start VR: '+e.message+' (if this page blocks VR, use the itch.io upload instead)'}
  };
}
main();
