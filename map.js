"use strict";

const byId = id => document.getElementById(id);
const number = new Intl.NumberFormat("zh-TW");
const fmt = n => number.format(n);
const canvas = byId("map");
const ctx = canvas.getContext("2d");
const data = window.bikeData;
const base = window.bikeBase;
const osm = window.bikeOSM;
const controls = {period: byId("month"), rent: byId("rent"), back: byId("return"), min: byId("min-flow")};
const arcPalette = [
  [0,[62,187,248]],[300,[71,233,213]],[650,[255,226,103]],[1200,[255,158,74]],[2000,[255,113,123]],
];
const arcStyleCache = new WeakMap();
const osmCellSize = 2400;
const desktopMaximumPitch = 1.45;
const desktopTilt = .62;
const profileNames = {all:"全部旅次",weekday:"YouBike 2.0 週間群像",weekend:"YouBike 2.0 週末群像"};
const maxStationLinks = 1000;
const touchPreviewLinkLimit = 180;
const monthlyLoopClasses = [
  {minimum:50,metres:100,colour:[255,192,132]},
  {minimum:100,metres:250,colour:[255,162,119]},
  {minimum:500,metres:500,colour:[249,130,119]},
  {minimum:1000,metres:1000,colour:[242,105,136]},
];
const pairsByMonth = new Map();
const periods = new Map();
const pairKey = (a,b) => (a << 16) | b;
const endpoint = station => station === "" ? null : Number(station);
const stations = data?.stations.map(([uid,name,p,district,address,capacity], id) => (
  {uid,name,p,district,address,capacity,id}
)) || [];
const camera = {x:0,y:0,scale:0,angle:0,pitch:0,w:0,h:0,pixel:1};
const cityViews = {city:null,centre:[-2000,-1900,13600],base:null,rail:null};
// In the reference, the 500 m bar spans 88 of 732 image pixels at 1.5×.
const baseReferenceWidth = 488;
const baseViewSpan = 4160;
const scopeNames = {base:"計畫區",city:"全臺南",rail:"臺南車站"};
const scopeRadius = 500;
const routeRadius = 100;
const flowPresets = [10,30,50,150,500,1000];
const tripLayerModes = [
  {label:"站間連線",links:true,loops:false},
  {label:"同站借還",links:false,loops:true},
  {label:"全部顯示",links:true,loops:true},
];
const heatColors = ["#26343f","#253f3e","#285851","#327767","#519e7d","#aaebbb"];
const heatLimits = [1,10,100,500,2000];
const directions = {base:"in",rail:"in"};
const scopeStations = new Map();
const monthValues = data?.months ?? [];
const calendarMonths = monthValues.slice().reverse();
const routeGroups = new Map();
const state = {
  epoch:0,pairs:null,filtered:[],visible:[],visibleLinks:[],selected:null,tracked:null,view:"base",busy:false,route:"",
  profile:"all",period:null,loopClasses:monthlyLoopClasses,matrixMode:"station",districtPair:null,stationTotals:null,
};
const aggregateThreshold = 1000;
const initialThreshold = 150;
const initialArchiveTitle = "2025-11-01 ～ 2026-10-31";
const profileThresholds = {all:initialThreshold,weekday:initialThreshold,weekend:initialThreshold};
const compactLayout = matchMedia("(max-width:770px),(pointer:coarse) and (hover:none)");
const touchPrimary = matchMedia("(pointer:coarse) and (hover:none)");
const reducedMotion = matchMedia("(prefers-reduced-motion:reduce)");
const pinchDecay = 110;
const pinchDuration = 300;
let inputMode = touchPrimary.matches ? "touch" : "mouse";
let touchMoving = false;
let touchHasContacts = false;
let mobileMotion = null;
let mobilePitch = desktopTilt;
let mapMessageTimer;
let monthPrefetchTimer;
let sliderPointer = null;
let sliderMoving = false;
let geometry;
let frame = 0;
let hitPoints = [];
let hitArcs = [];
let hitPaths = [];
let hover;
let rotationAnchor;
let secondaryReleaseTime = -Infinity;
let lastCanvasTouch = -Infinity;
window.bikeMonths = Object.create(null);
window.bikeProfiles = Object.create(null);

function node(tag, label) {
  const element = document.createElement(tag);
  if (label !== undefined) element.textContent = label;
  return element;
}

function pathsToCanvas(paths, closed=false) {
  const shape = new Path2D();
  for (const path of paths) {
    if (!path.length) continue;
    shape.moveTo(...path[0]);
    for (const p of path.slice(1)) shape.lineTo(...p);
    if (closed) shape.closePath();
  }
  return shape;
}

function buildOsmLayer(paths,closed) {
  const cells = new Map();
  for (const path of paths) {
    if (path.length<4) continue;
    let xmin = path[0], xmax = xmin, ymin = path[1], ymax = ymin;
    for (let i=2;i<path.length;i+=2) {
      xmin = Math.min(xmin,path[i]); xmax = Math.max(xmax,path[i]);
      ymin = Math.min(ymin,path[i+1]); ymax = Math.max(ymax,path[i+1]);
    }
    const key = Math.floor((xmin+xmax)/(2*osmCellSize))+":"+Math.floor((ymin+ymax)/(2*osmCellSize));
    let cell = cells.get(key);
    if (!cell) {
      cell = {shape:new Path2D(),bounds:[xmin,ymin,xmax,ymax]};
      cells.set(key,cell);
    }
    const {shape,bounds} = cell;
    bounds[0] = Math.min(bounds[0],xmin); bounds[1] = Math.min(bounds[1],ymin);
    bounds[2] = Math.max(bounds[2],xmax); bounds[3] = Math.max(bounds[3],ymax);
    shape.moveTo(path[0],path[1]);
    for (let i=2;i<path.length;i+=2) shape.lineTo(path[i],path[i+1]);
    if (closed) shape.closePath();
  }
  return {cells:[...cells.values()],visible:[],shape:new Path2D()};
}

function viewportGroundBounds() {
  // Keep strokes just outside the viewport whose widths cross its edge.
  const padding = 12;
  const left = -padding, right = camera.w+padding, top = -padding, bottom = camera.h+padding;
  const corners = [[left,top],[right,top],[left,bottom],[right,bottom]].map(unproject);
  const x = corners.map(point => point[0]), y = corners.map(point => point[1]);
  return [Math.min(...x),Math.min(...y),Math.max(...x),Math.max(...y)];
}

function visibleOsmPath(layer,[left,bottom,right,top]) {
  const visible = layer.cells.filter(({bounds:[xmin,ymin,xmax,ymax]}) =>
    xmin<=right && xmax>=left && ymin<=top && ymax>=bottom);
  if (visible.length===layer.visible.length && visible.every((cell,index) => cell===layer.visible[index])) {
    return layer.shape;
  }
  // A single fill preserves even-odd holes when their rings sit in different cells.
  const shape = new Path2D();
  for (const cell of visible) shape.addPath(cell.shape);
  layer.visible = visible;
  layer.shape = shape;
  return shape;
}

function centroidLabel(polygons) {
  // Place the label at the vertex average of the largest simplified ring.
  const ring = polygons.reduce((longest, polygon) => polygon[0].length > longest.length ? polygon[0] : longest, []);
  const [x,y] = ring.reduce(([sx,sy], [px,py]) => [sx+px,sy+py], [0,0]);
  return [x/ring.length,y/ring.length];
}

function largestAreaCentre(polygons) {
  let largest = 0, centre = null;
  for (const [ring] of polygons) {
    let area = 0, xMoment = 0, yMoment = 0;
    for (let i=0;i<ring.length;i++) {
      const [x,y] = ring[i], [nextX,nextY] = ring[(i+1)%ring.length];
      const cross = x*nextY-nextX*y;
      area += cross;
      xMoment += (x+nextX)*cross;
      yMoment += (y+nextY)*cross;
    }
    if (Math.abs(area)>largest) {
      largest = Math.abs(area);
      centre = [xMoment/(3*area),yMoment/(3*area)];
    }
  }
  return centre;
}

function invalidate() {
  if (!frame) frame = requestAnimationFrame(draw);
}

function project([x,y], height=0) {
  const dx = x-camera.x, dy = y-camera.y;
  const c = Math.cos(camera.angle), s = Math.sin(camera.angle);
  return [
    camera.w/2 + (dx*c-dy*s)*camera.scale,
    camera.h/2 - ((dx*s+dy*c)*Math.cos(camera.pitch)+height*Math.sin(camera.pitch))*camera.scale,
  ];
}

function unproject([x,y]) {
  const vx = (x-camera.w/2)/camera.scale;
  const vy = (camera.h/2-y)/(camera.scale*Math.cos(camera.pitch));
  const c = Math.cos(camera.angle), s = Math.sin(camera.angle);
  return [camera.x+vx*c+vy*s,camera.y-vx*s+vy*c];
}

function reposition(anchor, update, target=anchor) {
  const ground = unproject(anchor);
  update();
  const next = unproject(target);
  camera.x += ground[0]-next[0];
  camera.y += ground[1]-next[1];
  invalidate();
}

function middle() { return [camera.w/2,camera.h/2]; }
function clamp(value,min,max) { return Math.min(max,Math.max(min,value)); }
function zoom(ratio,anchor=middle()) {
  reposition(anchor, () => { camera.scale = clamp(camera.scale*ratio,.003,.6); });
}

function stopMobileMotion() {
  mobileMotion = null;
  if (!touchHasContacts) setTouchMoving(false);
}

function startMobileMotion(motion) {
  mobileMotion = motion;
  setTouchMoving(true);
  invalidate();
}

function panMobile(from,to) {
  if (reducedMotion.matches) {
    reposition(from,() => {},to);
    return;
  }
  const motion = mobileMotion?.kind==="pan" ? mobileMotion : {kind:"pan",dx:0,dy:0,last:null};
  motion.dx += to[0]-from[0];
  motion.dy += to[1]-from[1];
  startMobileMotion(motion);
}

function zoomMobile(ratio) {
  if (reducedMotion.matches) {
    stopMobileMotion();
    zoom(ratio);
    return;
  }
  const active = mobileMotion?.kind==="zoom" ? mobileMotion : null;
  const target = clamp((active?.target ?? camera.scale)*ratio,.003,.6);
  if (target===camera.scale && !active) return;
  startMobileMotion({kind:"zoom",target,point:middle(),last:active?.last ?? null});
}

function advanceMobileMotion(time) {
  const motion = mobileMotion;
  if (motion.kind==="pinch") {
    const elapsed = clamp(time-motion.start,motion.elapsed,pinchDuration);
    const distance = motion.velocity*pinchDecay*(Math.exp(-motion.elapsed/pinchDecay)-Math.exp(-elapsed/pinchDecay));
    zoom(Math.exp(distance),motion.point);
    motion.elapsed = elapsed;
    if (elapsed===pinchDuration || camera.scale===.003 || camera.scale===.6) stopMobileMotion();
    return;
  }
  const elapsed = motion.last===null ? 16 : clamp(time-motion.last,0,48);
  motion.last = time;
  if (motion.kind==="zoom") {
    const distance = Math.log(motion.target/camera.scale);
    const remaining = Math.exp(-elapsed/58);
    const done = Math.abs(distance*remaining)<.0015;
    zoom(done ? motion.target/camera.scale : Math.exp(distance*(1-remaining)),motion.point);
    if (done) stopMobileMotion();
  } else {
    const remaining = Math.exp(-elapsed/23);
    const done = Math.hypot(motion.dx,motion.dy)*remaining<.15;
    const dx = motion.dx*(done ? 1 : 1-remaining), dy = motion.dy*(done ? 1 : 1-remaining);
    const centre = middle();
    reposition(centre,() => {},[centre[0]+dx,centre[1]+dy]);
    motion.dx -= dx;
    motion.dy -= dy;
    if (done) stopMobileMotion();
  }
}

function fit(points) {
  const xs = points.map(p => p[0]), ys = points.map(p => p[1]);
  camera.x = (Math.min(...xs)+Math.max(...xs))/2;
  camera.y = (Math.min(...ys)+Math.max(...ys))/2;
  const projected = points.map(p => project(p));
  const ratio = Math.max(...projected.map(([x,y]) => Math.max(
    Math.abs(x-camera.w/2)/(camera.w*.37),
    Math.abs(y-camera.h/2)/(camera.h*.34),
  )));
  camera.scale = clamp(camera.scale/Math.max(ratio,.001),.003,.19);
  invalidate();
}

function chooseView(view) {
  const preset = cityViews[view];
  if (preset) {
    [camera.x,camera.y] = preset;
    const shortSide = Math.min(camera.w,camera.h);
    const referenceWidth = view==="base" ? Math.min(shortSide,baseReferenceWidth) : shortSide;
    camera.scale = referenceWidth/preset[2];
  } else {
    fit(stations.map(station => station.p));
  }
  invalidate();
}

function changeScope(view, writeHash=false) {
  if (!Object.hasOwn(scopeNames,view)) return;
  stopMobileMotion();
  if (rotationAnchor) setRotationAnchor(null);
  if (state.view!==view) {
    state.view = view;
    clearSelection();
  }
  if (writeHash && location.hash!=="#"+view) {
    const url = new URL(location.href);
    url.hash = view;
    history.pushState(null,"",url.href);
  }
  for (const button of document.querySelectorAll("[data-view]")) {
    button.setAttribute("aria-pressed",button.dataset.view===view);
  }
  byId("directions").hidden = view==="city";
  updateScopeNote();
  camera.angle = 0;
  chooseView(view);
}

function scopeFromHash() {
  const hash = location.hash.slice(1);
  if (hash==="combined") return "city";
  return Object.hasOwn(scopeNames,hash) ? hash : "base";
}

function updateScopeNote() {
  const view = state.view;
  const direction = directions[view];
  const scope = scopeStations.get(view);
  const label = view==="base" ? "計畫區界線內及界外 500 公尺" : "臺南車站中心 500 公尺內";
  const condition = {out:"從範圍內站點借車",in:"在範圍內站點還車",both:"借或還任一端在範圍內，每趟計一次"};
  byId("scope-note").textContent = scope ? label+"（"+fmt(scope.size)+" 站）。"+condition[direction]+"。" : "全臺南可定位的 YouBike 借還旅次。";
  for (const button of byId("directions").children) {
    button.setAttribute("aria-pressed",button.dataset.direction===direction);
  }
}

function resize() {
  const bounds = byId("stage").getBoundingClientRect();
  camera.w = bounds.width;
  camera.h = bounds.height;
  resizeCanvas();
  if (!camera.scale && camera.w && camera.h) {
    camera.scale = .02;
    chooseView(state.view);
  }
  invalidate();
}

let desktopMoving=false, settleTimer;
function desktopPreview() {
  if (!desktopMoving) {
    desktopMoving=true;
    resizeCanvas();
  }
  clearTimeout(settleTimer);
  settleTimer=setTimeout(()=>{
    desktopMoving=false;
    resizeCanvas();
    invalidate();
  },145);
}

function resizeCanvas() {
  camera.pixel = Math.min(devicePixelRatio || 1,touchMoving || desktopMoving || sliderMoving ? 1 : 2);
  const width = Math.round(camera.w*camera.pixel), height = Math.round(camera.h*camera.pixel);
  if (canvas.width!==width) canvas.width = width;
  if (canvas.height!==height) canvas.height = height;
}

function setTouchMoving(moving) {
  if (touchMoving===moving) return;
  touchMoving = moving;
  resizeCanvas();
  invalidate();
}

function setSliderMoving(moving) {
  if (sliderMoving===moving) return;
  sliderMoving = moving;
  resizeCanvas();
  invalidate();
}

function groundTransform() {
  const [x,y] = project([0,0]);
  const c = Math.cos(camera.angle), s = Math.sin(camera.angle);
  const z = camera.scale*camera.pixel, tilt = Math.cos(camera.pitch);
  ctx.setTransform(z*c,-z*s*tilt,-z*s,-z*c*tilt,x*camera.pixel,y*camera.pixel);
}

function stroke(path,color,width,dash=[]) {
  ctx.strokeStyle = color;
  ctx.lineWidth = width/camera.scale;
  ctx.setLineDash(dash.map(length => length/camera.scale));
  ctx.stroke(path);
  ctx.setLineDash([]);
}

function visiblePoint([x,y], padding=0) {
  return x > -padding && y > -padding && x < camera.w+padding && y < camera.h+padding;
}

function drawBase(preview=false,paper=false) {
  ctx.fillStyle = (paper?"#f8fafb":"#10191d");
  ctx.fillRect(0,0,camera.w,camera.h);
  ctx.save();
  groundTransform();
  ctx.fillStyle = (paper?"#f2f3ef":"#182527");
  ctx.fill(geometry.districts,"evenodd");
  const streetMap = geometry.osm;
  if (streetMap) {
    const bounds = viewportGroundBounds();
    ctx.fillStyle = (paper?"#d6e8ef":"#142932");
    ctx.fill(visibleOsmPath(streetMap.water,bounds),"evenodd");
    if (camera.scale>.022) {
      ctx.fillStyle = (paper?"#e0ebda":"#1d302b");
      ctx.fill(visibleOsmPath(streetMap.parks,bounds),"evenodd");
      if (!preview) stroke(visibleOsmPath(streetMap.minor,bounds),(paper?"#d7dcd9":"#28363a"),camera.scale>.055 ? .88 : .58);
    }
    if (!preview && camera.scale>.075) {
      ctx.fillStyle = (paper?"#e0e2df":"#272f30");
      ctx.fill(visibleOsmPath(streetMap.buildings,bounds),"evenodd");
    }
    stroke(visibleOsmPath(streetMap.rivers,bounds),(paper?"#adcbd4":"#294550"),camera.scale>.035 ? 1.4 : .82);
    if (!preview || camera.scale>.022) {
      stroke(visibleOsmPath(streetMap.streets,bounds),(paper?"#c6cbc9":"#35454a"),camera.scale>.035 ? 1.22 : .63);
    }
    stroke(visibleOsmPath(streetMap.main,bounds),(paper?"#a8b3b4":"#4a585b"),camera.scale>.035 ? 1.75 : .85);
    stroke(visibleOsmPath(streetMap.rail,bounds),(paper?"#75878b":"#637276"),.85,[2,4]);
  } else {
    stroke(geometry.roads,"#2d3b3d",camera.scale>.045 ? 1.1 : .65);
    stroke(geometry.rail,"#667578",.8,[2,4]);
    stroke(geometry.hsrail,"#526267",.8,[5,4]);
  }
  stroke(geometry.districts,(paper?"#849194":"#4a6260"),.7,[3,5]);
  ctx.fillStyle = (paper?"#46b69022":"#4caa8736");
  ctx.fill(geometry.site,"evenodd");
  stroke(geometry.site,(paper?"#087455":"#9cefd4"),2.6);
  hitPaths = [];
  if (byId("paths").checked) {
    for (const route of geometry.routes) {
      const active = route.name===state.route || state.selected?.route===route;
      stroke(route.shape,active ? (paper?"#533583":"#ead7ff") : state.route ? "#8e79a460" : (paper?"#8f6fab":"#c5a7ff"),
        active ? 2.7 : 1.4,[5,3]);
      hitPaths.push(route);
    }
  }
  ctx.restore();
  ctx.fillStyle = (paper?"#637376":"#91ada78f");
  ctx.font = '13px "Microsoft JhengHei",sans-serif';
  ctx.textAlign = "center";
  for (const [name,p] of geometry.labels) {
    const screen = project(p);
    if (visiblePoint(screen)) ctx.fillText(name,...screen);
  }
  const label = project(geometry.siteLabel);
  if (visiblePoint(label)) {
    ctx.save();
    ctx.textBaseline = "middle";
    ctx.font = 'bold 13px "Microsoft JhengHei",sans-serif';
    ctx.strokeStyle = (paper?"#ffffff":"#122025");
    ctx.lineWidth = 3.5;
    ctx.strokeText("計畫區",...label);
    ctx.fillStyle = (paper?"#145947":"#bafbe6");
    ctx.fillText("計畫區",...label);
    ctx.restore();
  }
}

function arcColor(metres) {
  const index = arcPalette.findIndex(([distance]) => distance>metres);
  if (index<0) return "rgb("+arcPalette.at(-1)[1]+")";
  const [a,start] = arcPalette[index-1], [b,end] = arcPalette[index];
  const fraction = (metres-a)/(b-a);
  return "rgb("+start.map((value,i) => Math.round(value+(end[i]-value)*fraction))+")";
}

function arcStyle(edge) {
  if (arcStyleCache.has(edge)) return arcStyleCache.get(edge);
  const from = stations[edge.a].p, to = stations[edge.b].p;
  const metres = Math.hypot(to[0]-from[0],to[1]-from[1]);
  const height = Math.min(3400,Math.max(metres*.34,15));
  const steps = metres>4500 ? 38 : 22;
  let colours, stops;
  const style = {height,steps,from,to,
    get colours() {
      return colours ??= Array.from({length:steps},(_,i) => arcColor(metres*(i+.5)/steps));
    },
    get stops() {
      if (stops) return stops;
      stops = arcPalette.filter(([distance]) => distance<metres)
        .map(([distance,rgb]) => [distance/metres,"rgb("+rgb+")"]);
      stops.push([1,arcColor(metres)]);
      return stops;
    },
  };
  arcStyleCache.set(edge,style);
  return style;
}

function loopClass(count) {
  return state.loopClasses.findLast(entry => count>=entry.minimum);
}

function buildLoopLegend() {
  const classes = state.loopClasses;
  byId("loop-scale-items").replaceChildren(...classes.map(({minimum,metres,colour},index) => {
    const next = classes[index+1];
    const range = next ? fmt(minimum)+"–"+fmt(next.minimum-1)+" 筆" : fmt(minimum)+" 筆以上";
    const entry = node("span");
    const ring = node("i");
    ring.setAttribute("aria-hidden","true");
    ring.style.setProperty("--loop-color","rgb("+colour+")");
    ring.style.setProperty("--loop-fill","rgba("+colour+",.18)");
    entry.append(ring,document.createTextNode(range+" · "+fmt(metres)+" m"));
    return entry;
  }));
}

function drawLoop(edge,highlighted) {
  const category = loopClass(edge.count);
  if (!category) return;
  const centre = project(stations[edge.a].p);
  const radiusX = category.metres*camera.scale, radiusY = radiusX*Math.cos(camera.pitch);
  if (centre[0]+radiusX<0 || centre[0]-radiusX>camera.w ||
      centre[1]+radiusY<0 || centre[1]-radiusY>camera.h) return;
  ctx.beginPath();
  ctx.ellipse(...centre,radiusX,radiusY,0,0,2*Math.PI);
  ctx.fillStyle = "rgba("+category.colour+","+(highlighted ? .22 : .095)+")";
  ctx.fill();
  ctx.strokeStyle = "rgba("+category.colour+","+(highlighted ? .94 : .52)+")";
  ctx.lineWidth = highlighted ? 1.6 : .85;
  ctx.stroke();
  hitArcs.push({edge,centre,radiusX,radiusY});
}

function projectArc(edge) {
  const style = arcStyle(edge);
  const [x,y] = project(style.from), [endX,endY] = project(style.to);
  const dx = endX-x, dy = endY-y;
  const rise = style.height*Math.sin(camera.pitch)*camera.scale;
  const controlY = y+dy/2-2*rise;
  const bounds = [Math.min(x,endX),Math.min(y,controlY,endY),Math.max(x,endX),Math.max(y,controlY,endY)];
  if (bounds[2]<-10 || bounds[0]>camera.w+10 || bounds[3]<-10 || bounds[1]>camera.h+10) return null;
  return {edge,style,x,y,endX,endY,dx,dy,rise,controlY,bounds};
}

function drawArc(arc, highlighted, fast, preview) {
  const {edge,style,x,y,endX,endY,dx,dy,rise,controlY} = arc;
  const intensity = Math.log10(edge.count+1);
  const alpha = state.selected ? (highlighted ? .97 : .14) : Math.min(.67,.29+intensity*.10);
  const alongX = rise && Math.abs(dx)>=Math.max(3,Math.abs(dy)*.2);
  const useGradient = fast && (!rise || alongX || preview);
  const steps = !rise ? 1 : preview ? 5 : style.steps;
  const path = [];
  for (let i=0;i<=steps;i++) {
    const t = i/steps;
    path.push([x+dx*t,y+dy*t-4*rise*t*(1-t)]);
  }
  ctx.globalAlpha = alpha;
  ctx.lineWidth = (highlighted ? 1.5 : 0)+flowWidth(edge.count);
  ctx.beginPath();
  ctx.moveTo(x,y);
  if (preview) {
    ctx.strokeStyle=byId("theme").value==="dark"?"#70dfd4":"#006988";
    if (rise) ctx.quadraticCurveTo(x+dx/2,controlY,endX,endY);
    else ctx.lineTo(endX,endY);
  } else if (byId("theme").value!=="dark" && byId("design").value!=="classic") {
    ctx.strokeStyle=byId("theme").value==="mono"?"#111":"#006988";
    ctx.quadraticCurveTo(x+dx/2,controlY,endX,endY);
  } else if (useGradient) {
    // The projected x coordinate varies linearly along a raised arc.
    const gradientY = alongX ? y : endY;
    const gradient = ctx.createLinearGradient(x,y,endX,gradientY);
    for (const [position,colour] of style.stops) gradient.addColorStop(position,colour);
    ctx.strokeStyle = x===endX && y===gradientY ? style.stops.at(-1)[1] : gradient;
    if (rise) ctx.quadraticCurveTo(x+dx/2,controlY,endX,endY);
    else ctx.lineTo(endX,endY);
  } else {
    const {colours} = style;
    ctx.strokeStyle = colours[0];
    for (let i=1;i<=steps;i++) {
      if (i>1 && colours[i-1]!==colours[i-2]) {
        ctx.stroke();
        ctx.beginPath();
        ctx.moveTo(...path[i-1]);
        ctx.strokeStyle = colours[i-1];
      }
      ctx.lineTo(...path[i]);
    }
  }
  ctx.stroke();
  ctx.globalAlpha = 1;
  const design=byId("theme").value==="mono" || reducedMotion.matches && byId("design").value==="motion"?"arrow":byId("design").value;
  if (!preview && design!=="classic" && Math.hypot(dx,dy)>13) {
    if (design==="motion") {
      movingDots.push({x,y,dx,dy,rise,dim:alpha<=.2});
      arc.path=path;
      hitArcs.push(arc);
      return;
    }
    const t=.68;
    ctx.save();
    ctx.translate(x+dx*t,y+dy*t-4*rise*t*(1-t));
    ctx.rotate(Math.atan2(dy-4*rise*(1-2*t),dx));
    ctx.globalAlpha=alpha>.2 ? .95 : .14;
    ctx.fillStyle=byId("theme").value==="dark"?"#fff":"#132d3c";
    ctx.beginPath();
    ctx.moveTo(5,0);ctx.lineTo(-4,3.6);ctx.lineTo(-4,-3.6);ctx.closePath();
    ctx.fill();ctx.restore();
  }
  arc.path = path;
  hitArcs.push(arc);
}

function drawStationLinks(held,station,fast,preview) {
  const links = state.visibleLinks;
  if (preview) {
    const nearView = [];
    for (let i=links.length-1;i>=0 && nearView.length<touchPreviewLinkLimit;i--) {
      if (links[i]===held) continue;
      const arc = projectArc(links[i]);
      if (arc) nearView.push(arc);
    }
    for (let i=nearView.length-1;i>=0;i--) {
      const arc = nearView[i];
      drawArc(arc,station===arc.edge.a || station===arc.edge.b,fast,true);
    }
  } else {
    for (const edge of links) {
      if (edge===held) continue;
      const arc = projectArc(edge);
      if (arc) drawArc(arc,station===edge.a || station===edge.b,fast,false);
    }
  }
  if (held && held.a!==held.b && byId("show-links").checked) {
    const arc = projectArc(held);
    if (arc) drawArc(arc,true,fast,preview);
  }
}

// Keep the expensive map still. Only the moving points need a new frame.
const dotCanvas=document.createElement("canvas");
dotCanvas.setAttribute("aria-hidden","true");
dotCanvas.style.cssText="position:absolute;inset:0;pointer-events:none;display:none";
canvas.after(dotCanvas);
const dots=dotCanvas.getContext("2d");
let movingDots=[],dotFrame=0,lastDot=-Infinity;
function animateDots(time) {
  dotFrame=0;
  if (!movingDots.length || document.hidden || document.querySelector("dialog[open]")) return;
  if (time-lastDot>=32) {
    lastDot=time;
    dots.clearRect(0,0,camera.w,camera.h);
    const t=(time%3200)/3200;
    for(const dim of [true,false]){
      dots.globalAlpha=dim ? .14 : .95;
      dots.beginPath();
      for(const p of movingDots){
        if(p.dim!==dim)continue;
        const x=p.x+p.dx*t,y=p.y+p.dy*t-4*p.rise*t*(1-t);
        dots.moveTo(x+2.8,y);
        dots.arc(x,y,2.8,0,2*Math.PI);
      }
      dots.fill();
    }
  }
  dotFrame=requestAnimationFrame(animateDots);
}
function scheduleDots(){
  cancelAnimationFrame(dotFrame);
  dotCanvas.style.display=movingDots.length?"block":"none";
  if(!movingDots.length)return;
  const ratio=Math.min(camera.pixel,1.5);
  dotCanvas.width=Math.round(camera.w*ratio);
  dotCanvas.height=Math.round(camera.h*ratio);
  dots.setTransform(ratio,0,0,ratio,0,0);
  dots.fillStyle=byId("theme").value==="dark"?"#fff":"#132d3c";
  lastDot=-Infinity;
  dotFrame=requestAnimationFrame(animateDots);
}
document.addEventListener("visibilitychange",()=>{if(!document.hidden && movingDots.length)scheduleDots();});
for(const dialog of document.querySelectorAll("dialog")) dialog.addEventListener("close",()=>{if(movingDots.length)scheduleDots();});
reducedMotion.addEventListener("change",invalidate);

function draw(time=performance.now()) {
  movingDots=[];
  if (mobileMotion) advanceMobileMotion(time);
  frame = 0;
  if (!camera.scale || !geometry) return;
  ctx.setTransform(camera.pixel,0,0,camera.pixel,0,0);
  ctx.lineJoin = ctx.lineCap = "round";
  const preview = touchMoving || desktopMoving || sliderMoving;
  const paper = byId("theme").value!=="dark";
  const design = byId("design").value;
  drawBase(preview,paper);
  hitArcs = [];
  hitPoints = [];
  const held = state.pairs ? state.selected?.edge : null;
  const station = state.selected?.station?.id;
  const fastArcs = true;
  for (const edge of state.visible) {
    if (edge.a===edge.b && edge!==held) drawLoop(edge,station===edge.a);
  }
  if (design!=="net" && held && held.a===held.b && byId("show-loops").checked) drawLoop(held,true);
  if(design!=="net") drawStationLinks(held,station,fastArcs,preview);
  const chosen = new Set([endpoint(controls.rent.value),endpoint(controls.back.value),
    held?.a,held?.b,state.selected?.station?.id]);
  const origin = held && held.a!==held.b ? held.a : null;
  ctx.textAlign = "left";
  ctx.font = '12px "Microsoft JhengHei",sans-serif';
  const scope = scopeStations.get(state.view);
  const boxes=[];
  const showLabels = !preview && byId("labels").checked && camera.scale>.045;
  for (const station of stations) {
    const p = project(station.p);
    if (!visiblePoint(p,8)) continue;
    const active = chosen.has(station.id);
    const scoped = scope?.has(station.id);
    const balance=design==="net" && state.balance?.[station.id];
    if (!active && !scoped && camera.scale<.028 && !state.hubs?.has(station.id) && !balance?.volume) continue;
    const radius = balance?.volume ? 2+Math.sqrt(balance.volume/state.maxVolume)*14 : active ? 5 : scoped ? 3 : camera.scale>.04 ? 2.7 : 1.7;
    ctx.fillStyle = station.id===origin ? "#3ebbf8" : active ? "#f9d277" : scoped ? "#182528" : "#b9e8df";
    ctx.beginPath();
    if(paper) ctx.fillStyle=station.id===origin?"#166dcc":active?"#ad3c00":scoped?"#007865":"#495968";
    if(balance?.volume) {
      ctx.fillStyle=balance.net>0?"#ef5947":"#267eea";
      ctx.globalAlpha=.45+.55*Math.abs(balance.net/balance.volume);
      if(!balance.net) ctx.fillStyle="#999";
    }
    ctx.arc(...p,radius,0,2*Math.PI);
    ctx.fill();
    ctx.globalAlpha=1;
    if (scoped && !active) {
      ctx.strokeStyle = "#bfeee1";
      ctx.lineWidth = 1.1;
      ctx.stroke();
    }
    hitPoints.push({station,p});
    if (active || showLabels || (!preview && state.hubs?.has(station.id) && camera.scale>.025)) {
      const [x,y]=p,w=ctx.measureText(station.name).width+12;
      if(!active && boxes.some(([u,v,l])=>Math.abs(y-v)<17 && x<u+l && u<x+w)) continue;
      boxes.push([x,y,w]);
      ctx.fillStyle=active?"#ffd979":"#e0fff7";
      ctx.strokeStyle = "#122025";
      ctx.lineWidth = 3;
      ctx.strokeText(station.name,p[0]+7,p[1]-5);
      ctx.fillText(station.name,p[0]+7,p[1]-5);
    }
  }
  scheduleDots();
  if(state.view!=="city"){
    ctx.save();
    groundTransform();
    if(state.view==="base"){
      stroke(geometry.site,paper?"#075547":"#abffe3",2);
    }else{
      const circle=new Path2D();
      circle.arc(cityViews.rail[0],cityViews.rail[1],scopeRadius,0,Math.PI*2);
      stroke(circle,paper?"#075547":"#abffe3",1.5,[5,4]);
    }
    ctx.restore();
  }
  const rotation = "rotate("+(-camera.angle)+"rad)";
  for (const id of ["north-arrow","mobile-north-arrow"]) {
    const arrow = byId(id);
    if (arrow.style.transform!==rotation) {
      arrow.style.display = "inline-block";
      arrow.style.transform = rotation;
    }
  }
  const tilt = byId("tilt");
  const angled = String(camera.pitch>.2);
  if (tilt.getAttribute("aria-pressed")!==angled) tilt.setAttribute("aria-pressed",angled);
  const mobileTilt = byId("mobile-tilt");
  const viewLabel = camera.pitch>.01 ? "2D" : "3D";
  if (mobileTilt.textContent!==viewLabel) {
    mobileTilt.textContent = viewLabel;
    mobileTilt.setAttribute("aria-pressed",camera.pitch>.01);
    mobileTilt.setAttribute("aria-label","切換至 "+viewLabel+" 視角");
  }
  const target = Math.min(85,camera.w*.2)/camera.scale;
  const order = 10**Math.floor(Math.log10(target));
  const length = (target/order >= 5 ? 5 : target/order >= 2 ? 2 : 1)*order;
  const scale = byId("scale");
  const label = length >= 1000 ? length/1000+" km" : length+" m";
  const width = Math.round(length*camera.scale)+"px";
  if (scale.style.width!==width) scale.style.width = width;
  if (scale.textContent!==label) scale.textContent = label;
  if (mobileMotion) invalidate();
}

function segmentDistance(p,a,b) {
  const dx = b[0]-a[0], dy = b[1]-a[1];
  const t = clamp(((p[0]-a[0])*dx+(p[1]-a[1])*dy)/(dx*dx+dy*dy || 1),0,1);
  return Math.hypot(p[0]-a[0]-t*dx,p[1]-a[1]-t*dy);
}

function nearSite(p,shape,rings,radius) {
  if (ctx.isPointInPath(shape,...p,"evenodd")) return true;
  return rings.some(ring => ring.some((point,index) =>
    index>0 && segmentDistance(p,ring[index-1],point)<=radius));
}

function hit(p, tolerance) {
  let candidate = null, best = tolerance;
  function consider(distance, object) {
    if (distance < best) { best = distance; candidate = object; }
  }
  for (const item of hitPoints) {
    const distance = Math.hypot(p[0]-item.p[0],p[1]-item.p[1]);
    if (distance<=2) consider(distance,item);
  }
  if (candidate) return candidate;
  let containingLoop = null;
  for (const arc of hitArcs) {
    if (!arc.centre) continue;
    const [x,y] = arc.centre;
    const relative = Math.hypot((p[0]-x)/arc.radiusX,(p[1]-y)/arc.radiusY);
    const gap = Math.abs(relative-1)*Math.min(arc.radiusX,arc.radiusY);
    if (gap<=1.25) consider(gap,arc);
    if (relative<1 && (!containingLoop || arc.radiusX<containingLoop.radiusX)) containingLoop = arc;
  }
  if (candidate) return candidate;
  for (const item of hitPoints) consider(Math.hypot(p[0]-item.p[0],p[1]-item.p[1]),item);
  if (candidate) return candidate;
  for (const arc of hitArcs) {
    if (arc.centre) continue;
    const {path,bounds:[xmin,ymin,xmax,ymax]} = arc;
    if (p[0]<xmin-best || p[0]>xmax+best || p[1]<ymin-best || p[1]>ymax+best) continue;
    for (let i=1;i<path.length;i++) {
      consider(segmentDistance(p,path[i-1],path[i]),arc);
    }
  }
  if (candidate) return candidate;
  for (const route of hitPaths) {
    const ground = unproject(p), pad = tolerance/(camera.scale*Math.cos(camera.pitch));
    const [xmin,ymin,xmax,ymax] = route.bounds;
    if (ground[0]<xmin-pad || ground[0]>xmax+pad || ground[1]<ymin-pad || ground[1]>ymax+pad) continue;
    for (const path of route.paths) {
      let last = project(path[0]);
      for (const coord of path.slice(1)) {
        const next = project(coord);
        consider(segmentDistance(p,last,next),{route});
        last = next;
      }
    }
  }
  return candidate || containingLoop;
}

function linesFor(item) {
  if (item?.edge) {
    const {a,b,count} = item.edge;
    if (a===b) {
      const category = loopClass(count);
      return [stations[a].name+"｜同站借還",fmt(count)+" 筆旅次"+
        (category ? " · 半徑 "+fmt(category.metres)+" 公尺" : "")];
    }
    return [stations[a].name+" → "+stations[b].name,fmt(count)+" 筆借還旅次"];
  }
  if (item?.station) {
    const {name,address,capacity,id} = item.station;
    const period = byId("period").textContent;
    const totals = state.stationTotals;
    const tripText = totals ? "本站合計借 "+fmt(totals.rent[id])+" 筆 · 還 "+fmt(totals.back[id])+" 筆" :
      state.busy ? "載入中…" : "暫無統計";
    const lines = [name,(address || "地址未提供")+" · "+(capacity == null ? "車位數未提供" : fmt(capacity)+" 車柱"),
      period+"｜"+tripText];
    if (totals) lines.push("與其他站的單向旅次最多 "+fmt(totals.peak[id])+" 筆");
    return lines;
  }
  if (item?.route) {
    const {name,town} = item.route;
    return [name,town];
  }
  return ["點選站點、弧線或自行車道查看明細。"];
}

function updateDetail() {
  const mobile = byId("mobile-trip");
  mobile.textContent = "";
  if (state.busy && !state.pairs && state.tracked!==null) {
    byId("detail").textContent = "正在查詢所選站對…";
    return;
  }
  if (!state.selected && state.tracked!==null) {
    const a = state.tracked>>>16, b = state.tracked&65535;
    const names = stations[a].name+" → "+stations[b].name;
    byId("detail").replaceChildren(node("strong",names),document.createTextNode("目前條件下無此站對的紀錄。"));
    mobile.textContent = names+" · 無紀錄";
    return;
  }
  const [title,...body] = linesFor(state.selected);
  const detail = byId("detail");
  if (!state.selected) { detail.textContent = title; return; }
  detail.replaceChildren(node("strong",title),document.createTextNode(body.join("\n")));
  if (state.selected.edge) mobile.textContent = [title,body[0]].join(" · ");
}

function showTip(p,item) {
  const tip = byId("tip");
  tip.hidden = !item;
  if (!item) return;
  tip.textContent = linesFor(item).join("\n");
  tip.style.left = clamp(p[0]+12,4,Math.max(4,camera.w-tip.offsetWidth-4))+"px";
  tip.style.top = clamp(p[1]+14,4,Math.max(4,camera.h-tip.offsetHeight-4))+"px";
}

function select(item) {
  state.selected = item;
  if(state.pairs) stationPanel();
  const prior=state.tracked;
  state.tracked = item?.edge ? pairKey(item.edge.a,item.edge.b) : null;
  if(state.pairs && (prior!==null||state.tracked!==null)) applyThreshold();
  updateDetail();
  updateFilterChips();
  invalidate();
}

function updateOptions() {
  const normalize = text => text.normalize("NFKC").toLowerCase().replaceAll("台","臺");
  const query = normalize(byId("station-search").value.trim());
  const sorted = stations.filter(s => normalize(s.name+" "+s.address+" "+s.uid).includes(query))
    .sort((a,b) => a.name.localeCompare(b.name,"zh-TW"));
  for (const [control,prompt] of [[controls.rent,"全部借車站"],[controls.back,"全部還車站"]]) {
    const previous = endpoint(control.value);
    const list = previous !== null && !sorted.some(s => s.id === previous) ? [stations[previous],...sorted] : sorted;
    control.replaceChildren(new Option(prompt,""),...list.map(s => new Option(
      s.name+(s.district ? " · "+s.district : ""),s.id
    )));
    control.value = previous ?? "";
  }
}

function updateFilterChips() {
  const bar = byId("filter-chips");
  const active = new Set();
  const focus = document.activeElement;
  const add = (key, label, remove) => {
    active.add(key);
    let button = [...bar.children].find(child => child.dataset.filter===key);
    if (!button) {
      button = node("button");
      button.type = "button";
      button.dataset.filter = key;
      bar.append(button);
    }
    if (button.title!==label) {
      button.textContent = label+" ×";
      button.title = label;
      button.setAttribute("aria-label","移除篩選或選取：" + label);
    }
    button.onclick = remove;
  };
  if (state.profile!=="all") add("profile",state.profile==="weekday" ? "週間群像" : "週末群像",() => changeProfile("all"));
  if (state.districtPair) add("district",state.districtPair.join(" → "),() => {
    state.districtPair = null;
    select(null);
    updateFilter();
  });
  for (const [key,label,control] of [["rent","借車",controls.rent],["back","還車",controls.back]]) {
    const station = stations[endpoint(control.value)];
    if (station) add(key,label+" "+station.name,() => {
      control.value = "";
      control.dispatchEvent(new Event("change",{bubbles:true}));
    });
  }
  const search = byId("station-search");
  if (search.value.trim()) add("search","搜尋 "+search.value.trim(),() => {
    search.value = "";
    updateOptions();
    updateFilterChips();
  });
  if (state.route) add("route",state.route,() => {
    byId("cycle-route").value = "";
    changeRoute("");
  });
  if (state.tracked!==null) {
    const a = stations[state.tracked>>>16].name, b = stations[state.tracked&65535].name;
    add("pair",a===b ? a+" 同站借還" : a+" → "+b,() => { select(null); applyThreshold(); });
  }
  for (const button of [...bar.children]) if (!active.has(button.dataset.filter)) button.remove();
  bar.hidden = !active.size;
  if (focus?.dataset.filter && !focus.isConnected) {
    (bar.firstElementChild || document.querySelector("[data-view][aria-pressed=true]"))?.focus();
  }
}

function focusStations(ids) {
  const points = ids.map(id => stations[id].p);
  if (points.length===1) {
    const [x,y] = points[0];
    points.push([x-1200,y-1200],[x+1200,y+1200]);
  }
  if (points.length) fit(points);
}

function changeRoute(name) {
  state.route = name;
  const route = routeGroups.get(name);
  const details = byId("cycle-stops");
  const list = byId("cycle-stops-list");
  details.hidden = !route;
  details.open = Boolean(route);
  list.replaceChildren();
  if (!route) {
    if (state.selected?.route) select(null);
    updateFilterChips();
    invalidate();
    return;
  }
  const paths = route.flatMap(section => section.paths);
  const nearby = stations.filter(station => paths.some(path => path.some((p,index) =>
    index>0 && segmentDistance(station.p,path[index-1],p)<=routeRadius
  ))).sort((a,b) => a.name.localeCompare(b.name,"zh-TW"));
  byId("cycle-stops-title").textContent = "自行車道附近站點（"+fmt(nearby.length)+" 站）";
  byId("cycle-note").textContent = fmt(route.length)+" 個路段。站點清單涵蓋自行車道周邊 "+routeRadius+" 公尺。";
  if (!nearby.length) list.append(node("li","這條自行車道的 100 公尺範圍內無 YouBike 站點。"));
  for (const station of nearby) {
    const li = node("li");
    const button = node("button",station.name);
    button.type = "button";
    button.addEventListener("click",() => {
      focusStations([station.id]);
      select({station});
    });
    li.append(button);
    list.append(li);
  }
  byId("paths").checked = true;
  const points = paths.flat();
  fit(points);
  select({route:route[0]});
}

function clearSelection() {
  controls.rent.value = controls.back.value = byId("station-search").value = "";
  byId("cycle-route").value = "";
  state.districtPair = null;
  changeRoute("");
  updateOptions();
  select(null);
  updateFilter();
}

function filterTrips(pairs,{view,rent:a,back:b,direction,district:districtPair}){
  const zone=scopeStations.get(view);
  const filtered = [];
  let total = 0, same = 0;
  for (const [key,count] of pairs) {
    const from = key >>> 16, to = key & 65535;
    if ((a !== null && from !== a) || (b !== null && to !== b)) continue;
    if (zone && !((direction!=="in" && zone.has(from)) || (direction!=="out" && zone.has(to)))) continue;
    if (districtPair && (districtOf(from)!==districtPair[0] || districtOf(to)!==districtPair[1])) continue;
    filtered.push({a:from,b:to,count});
    total += count;
    if (from === to) same += count;
  }
  return {filtered,total,same};
}
function updateFilter() {
  if(!state.pairs)return;
  const {filtered,total,same}=filterTrips(state.pairs,selection());
  state.filtered = filtered;
  researchSummary(total,same);
  byId("total").textContent = fmt(total);
  byId("summary").textContent = fmt(filtered.length)+" 組站對 · "+fmt(same)+" 筆同站借還";
  byId("heat-open").disabled = !filtered.length;
  if (state.tracked!==null) {
    const edge = filtered.find(item => pairKey(item.a,item.b)===state.tracked);
    state.selected = edge ? {edge} : null;
  }
  applyThreshold();
  updateDetail();
  if (byId("heat").open) heatmap();
}

function setThreshold(value) {
  byId("rule").value="fixed";
  controls.min.value = value;
  applyThreshold();
}

function updateMobileLayerToggle(showLinks,showLoops) {
  const index = tripLayerModes.findIndex(mode => mode.links===showLinks && mode.loops===showLoops);
  const current = tripLayerModes[index];
  const nextIndex = (index+1)%tripLayerModes.length;
  const next = tripLayerModes[nextIndex];
  const button = byId("mobile-layer-toggle");
  byId("mobile-layer-label").textContent = next.label;
  button.dataset.next = nextIndex;
  const status = current ? "目前模式為"+current.label : "兩種借還圖層皆已關閉";
  button.setAttribute("aria-label",status+"，點按切換至"+next.label);
}

function announceMap(text) {
  const message = byId("map-message");
  clearTimeout(mapMessageTimer);
  message.textContent = text;
  if (text) mapMessageTimer = setTimeout(() => { message.textContent = ""; },4200);
}

function applyThreshold() {
  const entered = controls.min.valueAsNumber;
  const min = Number.isFinite(entered) ? clamp(Math.round(entered),1,9999999) : profileThresholds[state.profile];
  profileThresholds[state.profile] = min;
  const showLinks = byId("show-links").checked && byId("design").value!=="net";
  const showLoops = byId("show-loops").checked && byId("design").value!=="net";
  updateMobileLayerToggle(showLinks,showLoops);
  const minimumLoopCount = state.loopClasses[0].minimum;
  const rule=byId("rule").value;
  const cutoff=rule==="day"?Math.ceil(Math.max(.001,+byId("day-min").value)*state.days):rule==="fixed"?min:1;
  const stationLinks = [], loops = [];
  let maxLink = 0;
  for (const edge of state.filtered) {
    if (edge.a===edge.b) {
      if (showLoops && edge.count>=minimumLoopCount) loops.push(edge);
    } else {
      maxLink = Math.max(maxLink,edge.count);
      if (edge.count>=cutoff) stationLinks.push(edge);
    }
  }
  if (showLinks) stationLinks.sort((a,b) => b.count-a.count);
  if(rule.startsWith("p") && showLinks){
    let i=0, n=0;
    while(i<stationLinks.length && n*100<state.cross*Number(rule.slice(1))) n+=stationLinks[i++].count;
    stationLinks.length=i;
  } else if(Number(rule)>0) stationLinks.length=Math.min(stationLinks.length,Number(rule));
  const shownLinks = showLinks ? stationLinks.slice(0,maxStationLinks).reverse() : [];
  loops.sort((a,b) => b.count-a.count);
  state.visibleLinks = shownLinks;
  state.visible = [...shownLinks,...loops];
  byId("arc-legend").hidden = !showLinks;
  byId("loop-scale").hidden = !showLoops;
  for (const button of byId("flow-presets").children) {
    button.setAttribute("aria-pressed",Number(button.dataset.threshold)===min);
  }
  const next = flowPresets.find(value => value>min) ?? flowPresets[0];
  byId("mobile-flow-value").textContent = fmt(min);
  byId("mobile-flow").setAttribute("aria-label","每個借還方向至少 "+fmt(min)+" 筆，點一下改為 "+fmt(next)+" 筆");
  byId("mobile-flow").dataset.next = next;
  const held = state.selected?.edge;
  const extra = showLinks && held && held.a!==held.b && !state.visible.includes(held);
  const capped = stationLinks.length>maxStationLinks;
  const messages = [];
  if (!showLinks) messages.push("站間連線已隱藏。");
  else if (capped) messages.push("為維持地圖流暢，依旅次數繪出前 "+fmt(maxStationLinks)+" 條。");
  else if (!stationLinks.length) messages.push(maxLink ? "目前沒有站間連線達到門檻。" : "目前的篩選沒有站間旅次。");
  if (extra) messages.push("另顯示你選取的站對。");
  const note = byId("flow-summary");
  note.hidden = !messages.length;
  note.textContent = messages.join(" ");
  byId("flow-result").hidden = !state.pairs;
  byId("flow-eligible").textContent = fmt(stationLinks.length)+" 條";
  byId("flow-shown").textContent = fmt(shownLinks.length)+" 條";
  byId("flow-loops").hidden = !showLoops;
  byId("flow-loops").textContent = "同站借還圓環 "+fmt(loops.length)+" 個";
  const lower = byId("lower-flow");
  lower.hidden = rule!=="fixed" || !showLinks || !maxLink || maxLink>=min;
  lower.textContent = "改用 "+fmt(maxLink)+" 筆";
  lower.dataset.threshold = maxLink;
  const recovery = byId("map-flow-recovery");
  recovery.hidden = !state.pairs || lower.hidden || Boolean(extra);
  recovery.textContent = "無站間連線 · 降至 "+fmt(maxLink)+" 筆";
  recovery.dataset.threshold = maxLink;
  showCoverage(shownLinks,extra?held:null,showLinks,cutoff);
  updateFilterChips();
  invalidate();
}

function decodeMonth(encoded) {
  if (typeof Uint8Array.fromBase64==="function") return Uint8Array.fromBase64(encoded);
  const binary = atob(encoded);
  const bytes = new Uint8Array(binary.length);
  for (let i=0;i<binary.length;i++) bytes[i] = binary.charCodeAt(i);
  return bytes;
}

function loadMonth(month,profile,priority="auto") {
  const folder = profile ? "profiles" : "months";
  const storage = profile ? window.bikeProfiles : window.bikeMonths;
  const key = folder+"-"+month;
  if (!pairsByMonth.has(key)) {
    const pending = new Promise((resolve,reject) => {
      const script = node("script");
      script.src = key+".js";
      script.fetchPriority = priority;
      script.onload = () => {
        try {
          const encoded = storage[month];
          const bytes = decodeMonth(encoded);
          if (bytes.length%8) throw new Error("Invalid data size");
          resolve(new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength));
        } catch (error) {
          reject(error);
        } finally {
          delete storage[month];
          script.remove();
        }
      };
      script.onerror = () => { script.remove(); reject(new Error(month)); };
      document.head.append(script);
    }).catch(error => { pairsByMonth.delete(key); throw error; });
    pairsByMonth.set(key,pending);
  }
  return pairsByMonth.get(key);
}

function prefetchAdjacentMonths(months,profile) {
  if (!compactLayout.matches || navigator.connection?.saveData) return;
  const before = monthValues[monthValues.indexOf(months[0])-1];
  const after = monthValues[monthValues.indexOf(months.at(-1))+1];
  monthPrefetchTimer = setTimeout(() => {
    const neighbors = [before,after].filter(Boolean);
    void Promise.allSettled(neighbors.map(month => loadMonth(month,profile!=="all","low")));
  },220);
}

function syncMobilePeriod(period) {
  const {months} = periods.get(period);
  const slider = byId("mobile-month");
  const month = months.at(-1);
  slider.value = monthValues.indexOf(month);
  slider.setAttribute("aria-valuetext",periods.get(month).title);
  const first = months[0].replace("-","/");
  byId("mobile-month-label").textContent = period==="all" ? "全期 "+months.length+" 個月" :
    months.length===1 ? first : first+"–"+months.at(-1).replace("-","/");
}

async function combinePeriod(loaded,profile,epoch) {
  const combined = new Map();
  const totals = {
    rent:new Uint32Array(stations.length),back:new Uint32Array(stations.length),
    peak:new Uint32Array(stations.length),
  };
  const allTrips = profile==="all";
  const singleMonth = loaded.length===1;
  const countOffset = profile==="weekend" ? 6 : 4;
  const yieldBetweenBatches = !singleMonth;
  let deadline = performance.now()+10;
  for (const records of loaded) {
    for (let index=0; index<records.byteLength; index+=8) {
      if (yieldBetweenBatches && index%65536===0 && performance.now()>=deadline) {
        // Give input and paint a chance to run during multi-month aggregation.
        if (globalThis.scheduler?.yield) await scheduler.yield();
        else await new Promise(resolve => setTimeout(resolve,0));
        if (epoch!==state.epoch) return null;
        deadline = performance.now()+10;
      }
      const key = records.getUint32(index,true);
      const count = allTrips ? records.getUint32(index+4,true) : records.getUint16(index+countOffset,true);
      if (!count) continue;
      const a = key>>>16, b = key&65535;
      // The monthly export contains one record per directed station pair.
      combined.set(key,singleMonth ? count : (combined.get(key)||0)+count);
      totals.rent[a] += count;
      totals.back[b] += count;
      if (singleMonth && a!==b) {
        totals.peak[a] = Math.max(totals.peak[a],count);
        totals.peak[b] = Math.max(totals.peak[b],count);
      }
    }
  }
  if (!singleMonth) {
    for (const [key,count] of combined) {
      const a = key>>>16, b = key&65535;
      if (a===b) continue;
      totals.peak[a] = Math.max(totals.peak[a],count);
      totals.peak[b] = Math.max(totals.peak[b],count);
    }
  }
  return {combined,totals};
}

function displayPeriod(period,title,months) {
  if (state.period!==period) {
    const hadPeriod = state.period!==null;
    state.period = period;
    if (!hadPeriod || state.loopClasses[0].minimum!==monthlyLoopClasses[0].minimum*months.length) {
      state.loopClasses = monthlyLoopClasses.map(entry => ({...entry,minimum:entry.minimum*months.length}));
      buildLoopLegend();
    }
    if (!hadPeriod || months.length>1) {
      const threshold = hadPeriod ? aggregateThreshold : initialThreshold;
      const previous = profileThresholds[state.profile];
      for (const name of Object.keys(profileThresholds)) profileThresholds[name] = threshold;
      controls.min.value = threshold;
      if (hadPeriod && previous!==threshold) announceMap("連線門檻已調整為 "+fmt(threshold)+" 筆");
    }
  }
  byId("period").textContent = title;
}

function syncPeriodNavigation() {
  byId("previous-month").disabled = !adjacentMonth(1);
  byId("next-month").disabled = !adjacentMonth(-1);
  syncMobilePeriod(controls.period.value);
}

async function updatePeriod({fromSlider=false} = {}) {
  clearTimeout(monthPrefetchTimer);
  const current = ++state.epoch;
  const profile = state.profile;
  const period = controls.period.value;
  const {title,months} = periods.get(period);
  const keepMap = fromSlider && Boolean(state.pairs);
  if (byId("heat").open) byId("heat").close();
  syncPeriodNavigation();
  state.busy = true;
  const mapStatus = byId("map-status");
  mapStatus.textContent = keepMap ? "正在更新至 "+title+"…" : "載入票證統計…";
  if (!keepMap) {
    displayPeriod(period,title,months);
    state.pairs = null;
    state.stationTotals = null;
    state.filtered = [];
    byId("total").textContent = "—";
    byId("heat-open").disabled = true;
    byId("summary").textContent = "載入票證統計…";
    applyThreshold();
    byId("coverage").textContent = "";
    updateDetail();
  }
  try {
    const loaded = await Promise.all(months.map(month => loadMonth(month,profile!=="all")));
    if (current !== state.epoch) return;
    const result = await combinePeriod(loaded,profile,current);
    if (!result || current!==state.epoch) return;
    if (keepMap) displayPeriod(period,title,months);
    state.busy = false;
    state.pairs = result.combined;
    state.stationTotals = result.totals;
    const sum = field => months.reduce((total,month) => total+(data.accounting[month][field] || 0),0);
    byId("coverage").textContent = profile!=="all" ? "本期間全臺南符合群像條件的可定位旅次共 "+fmt(sum(profile))+" 筆。" :
      "本期間 "+fmt(sum("rows"))+" 筆來源紀錄，其中 "+fmt(sum("mapped"))+
      " 筆可定位、"+fmt(sum("unmatched"))+" 筆站點代碼未能比對、"+fmt(sum("invalid"))+" 筆異常或未通過檢核。";
    mapStatus.textContent = rotationAnchor ? "旋轉視角中 · 點一下或按 Esc 結束" : "";
    if (sliderPointer===null) setSliderMoving(false);
    updateFilter();
    prefetchAdjacentMonths(months,profile);
  } catch (error) {
    if (current !== state.epoch) return;
    state.busy = false;
    if (sliderPointer===null) setSliderMoving(false);
    if (keepMap) {
      controls.period.value = state.period;
      syncPeriodNavigation();
      mapStatus.textContent = title+"載入失敗，地圖仍顯示上一個統計期間。";
      console.error(error);
      return;
    }
    byId("summary").textContent = "票證資料讀取失敗，可重新選擇統計期間。";
    mapStatus.textContent = "站點地圖可用，票證資料暫時無法載入。";
    if (state.selected?.edge) select(null);
    updateDetail();
    console.error(error);
    invalidate();
  }
}

function changeProfile(profile) {
  if (profile===state.profile || !Object.hasOwn(profileNames,profile)) return;
  state.profile = profile;
  state.matrixMode = profile==="all" ? "station" : "district";
  state.districtPair = null;
  controls.min.value = profileThresholds[profile];
  for (const button of byId("profiles").children) {
    button.setAttribute("aria-pressed",button.dataset.profile===profile);
  }
  const note = byId("profile-note");
  note.hidden = profile==="all";
  note.textContent = (profile==="weekday" ? "週一至週五" : "週六至週日")+" 06:00–23:59 借車 · 一般型 YouBike 2.0";
  updatePeriod();
}

function focusPair(edge) {
  const points = [stations[edge.a].p,stations[edge.b].p];
  fit(points);
  select({edge});
  applyThreshold();
  if (inputMode==="touch" && compactLayout.matches) togglePanel(false);
}

function districtOf(id) { return stations[id].district || "行政區未辨識"; }

function focusDistrictPair(a,b) {
  state.districtPair = [a,b];
  select(null);
  updateFilter();
  const ids = new Set(state.filtered.flatMap(edge => [edge.a,edge.b]));
  focusStations([...ids]);
  if (inputMode==="touch" && compactLayout.matches) togglePanel(false);
}

function heatmap() {
  const dialog = byId("heat");
  if (!state.filtered.length) {
    if (dialog.open) dialog.close();
    return;
  }
  const subset=byId("exclude").ariaPressed==="true"?state.filtered.filter(e=>e.a!==e.b):state.filtered;
  const unit=byId("unit").value;
  const districts = state.matrixMode==="district";
  const group = districts ? districtOf : id => id;
  let limits = districts ? [1,100,1000,10000,50000] : heatLimits;
  let legend = districts ? ["0","1–99","100–999","1,000–9,999","10,000–49,999","50,000 以上"] :
    ["0","1–9","10–99","100–499","500–1,999","2,000 以上"];
  const label = (id,side) => id===-1 ? "其他"+side+"站" : districts ? id : stations[id].name;
  const rentals = new Map(), returns = new Map();
  for (const edge of subset) {
    const a = group(edge.a), b = group(edge.b);
    rentals.set(a,(rentals.get(a)||0)+edge.count);
    returns.set(b,(returns.get(b)||0)+edge.count);
  }
  const ordered = values => districts && byId("order").ariaPressed!=="true" ? [...values.keys()].sort((a,b) => a.localeCompare(b,"zh-TW")) :
    [...values].sort((a,b) => b[1]-a[1]).slice(0,districts?Infinity:14).map(([id]) => id);
  const rows = ordered(rentals), columns = ordered(returns);
  if(!districts && byId("order").ariaPressed!=="true"){
    const byName=(a,b)=>stations[a].name.localeCompare(stations[b].name,"zh-TW");
    rows.sort(byName);columns.sort(byName);
  }
  const rowIds = new Set(rows), columnIds = new Set(columns);
  if (rentals.size>rows.length) rows.push(-1);
  if (returns.size>columns.length) columns.push(-1);
  const grid = new Map(rows.map(row => [row,new Map()]));
  const rowTotals = new Map(), columnTotals = new Map();
  let total = 0;
  for (const edge of subset) {
    const from = group(edge.a), to = group(edge.b);
    const a = rowIds.has(from) ? from : -1;
    const b = columnIds.has(to) ? to : -1;
    const row = grid.get(a);
    const entry = row.get(b) || {count:0,edge:null};
    entry.count += edge.count;
    if (!districts && a!==-1 && b!==-1) entry.edge = edge;
    row.set(b,entry);
    rowTotals.set(a,(rowTotals.get(a)||0)+edge.count);
    columnTotals.set(b,(columnTotals.get(b)||0)+edge.count);
    total += edge.count;
  }
  const table = node("table");
  table.className = "matrix";
  const head = table.createTHead().insertRow();
  for (const name of [districts ? "借車區 ／ 還車區" : "借車站 ／ 還車站",...columns.map(b => label(b,"還車")),"合計"]) {
    const th = node("th",name);
    th.scope = "col";
    head.append(th);
  }
  function totalCell(row,count) {
    const cell = row.insertCell();
    cell.className = "total-cell";
    cell.textContent = fmt(count);
    return cell;
  }
  const value=(a,b,n)=>unit==="count"?n:100*n/(unit==="row"?rowTotals.get(a):columnTotals.get(b));
  const render=n=>unit==="count"?fmt(n):n.toFixed(2)+"%";
  const values=rows.flatMap(a=>columns.map(b=>value(a,b,grid.get(a).get(b)?.count||0))).filter(n=>n>0).sort((a,b)=>a-b);
  const bins=byId("bins").value;
  if(unit!=="count" || bins!=="fixed"){
    limits=bins==="fixed"?[0.000001,1,5,20,50]:Array.from({length:5},(_,i)=>bins==="quant"?
      values[Math.floor(i*values.length/5)] : values[0]*Math.pow(values.at(-1)/values[0],i/5));
    limits=values.length?[...new Set(limits)]:[];
    legend=["0",...limits.map((n,i)=>i?"≥ "+render(unit==="count"?Math.ceil(n):n):"> 0")];
  }
  const body = table.createTBody();
  for (const a of rows) {
    const row = body.insertRow();
    const th = node("th",label(a,"借車"));
    th.scope = "row";
    row.append(th);
    for (const b of columns) {
      const td = row.insertCell(), entry = grid.get(a).get(b);
      const count = entry?.count || 0;
      const amount=value(a,b,count);
      const bin = limits.filter(limit => amount>=limit).length;
      td.title=fmt(count)+" 筆";
      td.style.setProperty("--shade",heatColors[bin]);
      if (bin>=4) td.style.color = "#102420";
      if (!count || (!districts && !entry.edge)) { td.textContent = count ? render(amount) : "—"; continue; }
      const button = node("button",render(amount));
      button.type = "button";
      button.setAttribute("aria-label",districts ? a+" 至 "+b+"，"+fmt(count)+" 筆旅次" : linesFor({edge:entry.edge}).join("，"));
      button.addEventListener("click",() => {
        dialog.close();
        if (districts) focusDistrictPair(a,b);
        else focusPair(entry.edge);
      });
      td.append(button);
    }
    totalCell(row,rowTotals.get(a));
  }
  const footer = table.createTFoot().insertRow();
  const footerLabel = node("th","還車合計");
  footerLabel.scope = "row";
  footer.append(footerLabel);
  for (const b of columns) totalCell(footer,columnTotals.get(b));
  totalCell(footer,total).id = "matrix-total";
  byId("matrix-period").textContent = [
    periods.get(state.period).title,profileNames[state.profile],scopeNames[state.view],fmt(total)+" 筆",
  ].join(" · ");
  byId("matrix-description").textContent = districts ?
    "列為借車行政區，欄為還車行政區。點選數值可在地圖上篩選該區對。" :
    "列為借車站，欄為還車站。各列出前 14 站，其餘合併。點選數值可在地圖上定位站對。";
  byId("matrix-description").textContent += subset.length?" 含門檻下旅次。合計為筆數。":" 排除同站後無旅次。";
  for (const button of byId("matrix-modes").children) {
    button.setAttribute("aria-pressed",button.dataset.matrix===state.matrixMode);
  }
  byId("matrix-scroll").replaceChildren(table);
  byId("heat-key").replaceChildren(...legend.map((label,index) => {
    const key = node("span");
    const swatch = node("i");
    swatch.style.setProperty("--shade",heatColors[index]);
    key.append(swatch,document.createTextNode(label));
    return key;
  }));
  if (!dialog.open) dialog.showModal();
}

function pointer(event) {
  const box = canvas.getBoundingClientRect();
  return [event.clientX-box.left,event.clientY-box.top];
}

function twoFinger(contacts) {
  const [a,b] = contacts.values();
  const dx = b[0]-a[0], dy = b[1]-a[1];
  return {mid:[(a[0]+b[0])/2,(a[1]+b[1])/2],span:Math.hypot(dx,dy),angle:Math.atan2(dy,dx),firstY:a[1],secondY:b[1]};
}

function angleDelta(from,to) {
  const delta = to-from;
  return Math.atan2(Math.sin(delta),Math.cos(delta));
}

function touchPairIntent(initial,current) {
  const radial = Math.abs(current.span-initial.span);
  const turn = Math.abs(angleDelta(initial.angle,current.angle));
  const tangential = Math.min(initial.span,current.span)*turn;
  const riseA = current.firstY-initial.firstY, riseB = current.secondY-initial.secondY;
  const vertical = Math.abs(current.mid[1]-initial.mid[1])>1.25*Math.abs(current.mid[0]-initial.mid[0]);
  const parallel = riseA*riseB>0 && vertical ? 2*Math.min(Math.abs(riseA),Math.abs(riseB)) : 0;
  return {
    tilt: parallel>=16 && parallel>1.25*Math.max(radial,tangential),
    zoom: radial>=Math.max(9,initial.span*.06),
    rotate: turn>=.16 && tangential>=9,
  };
}

function setInput(mode) {
  if (mode==="mouse" && inputMode!=="mouse") stopMobileMotion();
  inputMode = mode;
  document.documentElement.dataset.mapInput = mode;
  canvas.setAttribute("aria-describedby",mode==="touch" ? "touch-help" : "camera-help");
}

function bindMapButton(id,action) {
  const button = byId(id);
  let touch = null, lastTap = -Infinity;
  button.addEventListener("pointerdown",event => {
    if (event.pointerType==="touch") touch = [event.pointerId,event.clientX,event.clientY];
  });
  button.addEventListener("pointerup",event => {
    if (touch?.[0]!==event.pointerId) return;
    if (Math.hypot(event.clientX-touch[1],event.clientY-touch[2])<=10) {
      lastTap = performance.now();
      action();
    }
    touch = null;
  });
  button.addEventListener("pointercancel",() => { touch = null; });
  button.addEventListener("click",event => {
    if (event.detail && performance.now()-lastTap<500) return;
    action();
  });
}

function rotateDesktop(dx,dy) {
  camera.angle += dx*.006;
  camera.pitch = clamp(camera.pitch-dy*.006,0,desktopMaximumPitch);
  invalidate();
}

function setRotationAnchor(point) {
  rotationAnchor = point;
  canvas.classList.toggle("rotating",Boolean(point));
  byId("map-status").textContent = point ? "旋轉視角中 · 點一下或按 Esc 結束" :
    state.busy ? "載入票證統計…" : "";
  if (point) {
    canvas.focus({preventScroll:true});
    cancelAnimationFrame(hover);
    showTip(null,null);
  }
}

function pickMap(point,touch) {
  let found = hit(point,touch ? 11 : 7);
  const edge = found?.edge;
  if (edge && edge.a!==edge.b && state.tracked===pairKey(edge.a,edge.b)) {
    const reverse = state.filtered.find(trip => trip.a===edge.b && trip.b===edge.a);
    if (reverse) found = {edge:reverse};
  }
  if (found?.route) {
    byId("cycle-route").value = found.route.name;
    changeRoute(found.route.name);
  }
  select(found);
  applyThreshold();
}

function bindDesktopMap() {
  let drag = null;
  const mouse = event => event.pointerType==="mouse";
  canvas.addEventListener("contextmenu",event => {
    event.preventDefault();
    if ((!mouse(event) && (event.pointerType || inputMode!=="mouse")) || drag ||
        performance.now()-lastCanvasTouch<350 || event.timeStamp-secondaryReleaseTime<350) return;
    setRotationAnchor(rotationAnchor ? null : [event.clientX,event.clientY]);
  });
  canvas.addEventListener("auxclick",event => { if (event.button===1) event.preventDefault(); });
  canvas.addEventListener("wheel",event => {
    if (inputMode!=="mouse" || !event.deltaY) return;
    event.preventDefault();
    desktopPreview();
    zoom(Math.exp(-clamp(event.deltaY*(event.deltaMode ? 16 : 1),-150,150)*.003),pointer(event));
    showTip(null,null);
  },{passive:false});
  canvas.addEventListener("pointerdown",event => {
    if (!mouse(event) || drag || event.button>2) return;
    setInput("mouse");
    const wasRotating = Boolean(rotationAnchor);
    if (wasRotating) setRotationAnchor(null);
    if (wasRotating && event.button===0 && !event.shiftKey) {
      event.preventDefault();
      return;
    }
    const rotate = event.shiftKey || event.button===1 || event.button===2;
    if (rotate) event.preventDefault();
    canvas.focus({preventScroll:true});
    drag = {id:event.pointerId,x:event.clientX,y:event.clientY,distance:0,rotate,button:event.button,wasRotating};
    canvas.setPointerCapture(event.pointerId);
    showTip(null,null);
  });
  canvas.addEventListener("pointermove",event => {
    if (!mouse(event)) return;
    if (drag?.id===event.pointerId) {
      desktopPreview();
      const dx = event.clientX-drag.x, dy = event.clientY-drag.y;
      drag.distance += Math.hypot(dx,dy);
      drag.x = event.clientX;
      drag.y = event.clientY;
      if (drag.rotate) rotateDesktop(dx,dy);
      else reposition([0,0],() => {},[dx,dy]);
      return;
    }
    if (inputMode!=="mouse") return;
    if (rotationAnchor && !event.buttons) {
      desktopPreview();
      const [x,y] = rotationAnchor;
      rotationAnchor = [event.clientX,event.clientY];
      rotateDesktop(event.clientX-x,event.clientY-y);
      return;
    }
    if(desktopMoving)return;
    const p = pointer(event);
    cancelAnimationFrame(hover);
    hover = requestAnimationFrame(() => showTip(p,hit(p,6)));
  });
  function endDrag(event) {
    if (drag?.id!==event.pointerId) return;
    const ended = drag;
    drag = null;
    if (event.type!=="pointerup") return;
    if (ended.button===2) {
      secondaryReleaseTime = event.timeStamp;
      if (ended.distance<5 && !ended.wasRotating) setRotationAnchor([event.clientX,event.clientY]);
    } else if (!ended.rotate && ended.distance<5) {
      pickMap(pointer(event),false);
    }
  }
  for (const name of ["pointerup","pointercancel","lostpointercapture"]) canvas.addEventListener(name,endDrag);
  canvas.addEventListener("pointerleave",() => { cancelAnimationFrame(hover); showTip(null,null); });
  canvas.addEventListener("pointerenter",event => {
    if (mouse(event) && rotationAnchor) rotationAnchor = [event.clientX,event.clientY];
  });
  canvas.addEventListener("blur",() => { if (rotationAnchor) setRotationAnchor(null); });
}

function bindTouchMap() {
  const contacts = new Map();
  let tapStart, gesture, pinch;
  let pairFrame = 0;

  function transformPair() {
    pairFrame = 0;
    if (!gesture || contacts.size!==2) return;
    const current = twoFinger(contacts);
    if (current.span<12) return;
    const {initial,previous} = gesture;
    if (initial.span<12) {
      gesture.initial = gesture.previous = current;
      return;
    }
    const intent = touchPairIntent(initial,current);
    gesture.mode ||= intent.tilt ? "tilt" : (intent.zoom || intent.rotate) ? "transform" : null;
    if (!gesture.mode) return;
    setTouchMoving(true);
    if (gesture.mode==="tilt") {
      camera.pitch = clamp(camera.pitch-(current.mid[1]-previous.mid[1])*.008,0,desktopMaximumPitch);
      invalidate();
    } else {
      const ratio = gesture.zooming ? current.span/previous.span : intent.zoom ? current.span/initial.span : 1;
      const reference = gesture.rotating ? previous : initial;
      const turn = (gesture.rotating || intent.rotate) ? angleDelta(current.angle,reference.angle) : 0;
      gesture.zooming ||= intent.zoom;
      gesture.rotating ||= intent.rotate;
      if (ratio!==1 || turn) {
        const scale = camera.scale;
        reposition(initial.mid,() => {
          camera.scale = clamp(scale*ratio,.003,.6);
          camera.angle += turn;
        });
        const distance = Math.log(camera.scale/scale);
        if (distance && !reducedMotion.matches) {
          const time = performance.now();
          const age = time-(pinch?.time ?? -Infinity);
          const previousPinch = age<=145 ? pinch : null;
          const speed = distance/(previousPinch ? Math.max(8,age) : 32);
          const velocity = previousPinch && Math.sign(speed)===Math.sign(previousPinch.velocity) ?
            previousPinch.velocity*.35+speed*.65 : speed;
          pinch = {point:initial.mid,time,velocity};
        }
      }
    }
    gesture.previous = current;
  }

  function continuePinch() {
    if (!pinch || reducedMotion.matches) return;
    const now = performance.now();
    const idle = now-pinch.time;
    const velocity = pinch.velocity*Math.exp(-idle/pinchDecay);
    if (idle>155 || Math.abs(velocity)<.00022) return;
    const cap = .32/pinchDecay;
    startMobileMotion({kind:"pinch",point:pinch.point,velocity:clamp(velocity,-cap,cap),start:now,elapsed:0});
  }

  canvas.addEventListener("pointerdown",event => {
    if ((event.pointerType!=="touch" && event.pointerType!=="pen") || contacts.size>=2) return;
    lastCanvasTouch = performance.now();
    setInput("touch");
    stopMobileMotion();
    touchHasContacts = true;
    if (rotationAnchor) setRotationAnchor(null);
    cancelAnimationFrame(hover);
    showTip(null,null);
    const point = pointer(event);
    contacts.set(event.pointerId,point);
    canvas.setPointerCapture(event.pointerId);
    pinch = null;
    if (contacts.size===1) {
      tapStart = point;
    } else {
      tapStart = null;
      const pair = twoFinger(contacts);
      gesture = {initial:pair,previous:pair,mode:null,zooming:false,rotating:false};
    }
  });
  canvas.addEventListener("pointermove",event => {
    const last = contacts.get(event.pointerId);
    if (!last) return;
    const point = pointer(event);
    contacts.set(event.pointerId,point);
    if (contacts.size===2) {
      if (!pairFrame) pairFrame = requestAnimationFrame(transformPair);
      return;
    }
    if (tapStart && Math.hypot(point[0]-tapStart[0],point[1]-tapStart[1])<6) return;
    const anchor = tapStart || last;
    tapStart = pinch = null;
    setTouchMoving(true);
    panMobile(anchor,point);
  });
  function endTouch(event) {
    if (!contacts.has(event.pointerId)) return;
    if (pairFrame) {
      cancelAnimationFrame(pairFrame);
      transformPair();
    }
    contacts.delete(event.pointerId);
    lastCanvasTouch = performance.now();
    touchHasContacts = contacts.size>0;
    const allowTap = event.type==="pointerup";
    if (!allowTap) pinch = null;
    if (!touchHasContacts) {
      if (allowTap) continuePinch();
      else stopMobileMotion();
      if (!mobileMotion) setTouchMoving(false);
      if (allowTap && tapStart) {
        const point = pointer(event);
        if (Math.hypot(point[0]-tapStart[0],point[1]-tapStart[1])<6) pickMap(point,true);
      }
      pinch = null;
    }
    tapStart = gesture = null;
  }
  for (const name of ["pointerup","pointercancel","lostpointercapture"]) canvas.addEventListener(name,endTouch);
}

function togglePanel(open) {
  byId("frame").classList.toggle("panel-open",open);
  byId("panel-toggle").setAttribute("aria-expanded",open);
  byId("panel-action").textContent = open ? "收合面板" : "展開面板";
}

function adjacentMonth(step) {
  const current = calendarMonths.indexOf(controls.period.value);
  if (current>=0) return calendarMonths[current+step];
  const {months} = periods.get(controls.period.value);
  return step>0 ? months[0] : months.at(-1);
}

function changeMonth(step) {
  const next = adjacentMonth(step);
  if (!next) return;
  controls.period.value = next;
  updatePeriod();
}

function bindPeriodWheel() {
  const threshold = 40;
  let accumulated = 0, lastWheel = -Infinity;
  controls.period.addEventListener("wheel",event => {
    if (event.ctrlKey || !event.deltaY || calendarMonths.length<2) return;
    event.preventDefault();
    const step = Math.sign(event.deltaY);
    const now = performance.now();
    if (now-lastWheel>180 || Math.sign(accumulated)!==step) accumulated = 0;
    lastWheel = now;
    accumulated += event.deltaMode===0 ? event.deltaY : step*threshold;
    if (Math.abs(accumulated)<threshold) return;
    accumulated = 0;
    if (calendarMonths.includes(controls.period.value)) changeMonth(step);
    else {
      controls.period.value = periods.get(controls.period.value).months.at(-1);
      updatePeriod();
    }
  },{passive:false});
  controls.period.addEventListener("pointerleave",() => { accumulated = 0; });
}

function bindInputs() {
  setInput(inputMode);
  bindDesktopMap();
  bindTouchMap();
  document.addEventListener("pointerdown",event => {
    const mode = event.pointerType==="mouse" ? "mouse" : event.pointerType==="touch" ? "touch" : inputMode;
    if (mode!==inputMode) setInput(mode);
  },true);
  canvas.addEventListener("keydown",event => {
    const moves = {ArrowUp:[0,50],ArrowDown:[0,-50],ArrowLeft:[50,0],ArrowRight:[-50,0]};
    if (event.key==="Escape" && rotationAnchor) setRotationAnchor(null);
    else if (moves[event.key]) {
      const point = middle();
      reposition(point,() => {},point.map((value,index) => value+moves[event.key][index]));
    } else if (event.key==="+" || event.key==="=") zoom(1.3);
    else if (event.key==="-") zoom(1/1.3);
    else return;
    event.preventDefault();
  });
  for (const button of document.querySelectorAll("[data-view]")) {
    button.addEventListener("click",() => changeScope(button.dataset.view,true));
  }
  window.addEventListener("hashchange",() => changeScope(scopeFromHash()));
  for (const button of byId("directions").children) {
    button.addEventListener("click",() => {
      const direction = button.dataset.direction;
      const scope = scopeNames[state.view];
      directions.base = directions.rail = direction;
      updateScopeNote();
      updateFilter();
      const messages = {out:"從"+scope+"借車",in:"到"+scope+"還車",both:scope+"借還車"};
      announceMap(messages[direction]);
    });
  }
  const resetNorth = () => { stopMobileMotion(); camera.angle = 0; invalidate(); };
  bindMapButton("north",resetNorth);
  bindMapButton("mobile-north",resetNorth);
  bindMapButton("top-view",() => { camera.angle = camera.pitch = 0; invalidate(); });
  bindMapButton("tilt",() => { camera.pitch = camera.pitch>.2 ? 0 : inputMode==="mouse" ? desktopTilt : .92; invalidate(); });
  bindMapButton("mobile-top-view",() => {
    stopMobileMotion();
    if (camera.pitch>=.1) mobilePitch = camera.pitch;
    camera.angle = camera.pitch = 0;
    chooseView(state.view);
  });
  bindMapButton("mobile-tilt",() => {
    stopMobileMotion();
    if (camera.pitch>.01) {
      if (camera.pitch>=.1) mobilePitch = camera.pitch;
      camera.pitch = 0;
    } else camera.pitch = mobilePitch;
    invalidate();
  });
  bindMapButton("zoom-in",() => zoom(1.35));
  bindMapButton("zoom-out",() => zoom(1/1.35));
  bindMapButton("mobile-zoom-in",() => zoomMobile(1.25));
  bindMapButton("mobile-zoom-out",() => zoomMobile(.8));
  bindMapButton("legend-toggle",() => {
    const button = byId("legend-toggle");
    const open = button.closest(".map-legend").classList.toggle("legend-open");
    button.setAttribute("aria-expanded",open);
  });
  const panel = byId("panel-toggle");
  let panelStart = null, swipeTime = -Infinity;
  panel.addEventListener("click",event => {
    if (event.detail && performance.now()-swipeTime<400) return;
    togglePanel(panel.getAttribute("aria-expanded")==="false");
  });
  panel.addEventListener("pointerdown",event => {
    if (event.pointerType!=="touch" && event.pointerType!=="pen") return;
    panelStart = event.clientY;
    panel.setPointerCapture(event.pointerId);
  });
  panel.addEventListener("pointerup",event => {
    if (panelStart!==null && Math.abs(event.clientY-panelStart)>24) {
      swipeTime = performance.now();
      togglePanel(event.clientY<panelStart);
    }
    panelStart = null;
  });
  panel.addEventListener("pointercancel",() => { panelStart = null; });
  byId("panel-content").addEventListener("keydown",event => {
    if (event.key==="Escape" && byId("frame").classList.contains("panel-open")) {
      togglePanel(false);
      panel.focus();
    }
  });
  byId("station-search").addEventListener("input",() => { updateOptions(); updateFilterChips(); });
  for (const control of [controls.rent,controls.back]) {
    control.addEventListener("change",() => {
      const selected = endpoint(control.value);
      const ids = [endpoint(controls.rent.value),endpoint(controls.back.value)].filter(id => id !== null);
      focusStations(ids);
      select(selected===null ? null : {station:stations[selected]});
      updateFilter();
    });
  }
  for (const button of byId("profiles").children) {
    button.addEventListener("click",() => changeProfile(button.dataset.profile));
  }
  byId("centre-view").addEventListener("click",() => {
    changeScope("city",true);
    chooseView("centre");
  });
  controls.period.addEventListener("change",updatePeriod);
  byId("previous-month").addEventListener("click",() => changeMonth(1));
  byId("next-month").addEventListener("click",() => changeMonth(-1));
  bindPeriodWheel();
  const slider = byId("mobile-month");
  const selectMobilePeriod = () => {
    const period = monthValues[Number(slider.value)];
    if (controls.period.value===period && (state.busy || state.pairs)) return;
    if (sliderPointer!==null) setSliderMoving(true);
    controls.period.value = period;
    updatePeriod({fromSlider:true});
  };
  slider.addEventListener("pointerdown",event => {
    sliderPointer = event.pointerId;
  });
  const releaseSlider = event => {
    if (event.pointerId!==sliderPointer) return;
    sliderPointer = null;
    if (!state.busy) setSliderMoving(false);
  };
  document.addEventListener("pointerup",releaseSlider,true);
  document.addEventListener("pointercancel",releaseSlider,true);
  slider.addEventListener("lostpointercapture",releaseSlider);
  slider.addEventListener("input",selectMobilePeriod);
  slider.addEventListener("change",selectMobilePeriod);
  slider.addEventListener("click",selectMobilePeriod);
  const cycleRoute = byId("cycle-route");
  cycleRoute.addEventListener("wheel",event => {
    if (inputMode!=="mouse" || document.activeElement!==cycleRoute || event.ctrlKey || !event.deltaY) return;
    event.preventDefault();
    const next = clamp(cycleRoute.selectedIndex+Math.sign(event.deltaY),0,cycleRoute.options.length-1);
    if (next===cycleRoute.selectedIndex) return;
    cycleRoute.selectedIndex = next;
    cycleRoute.dispatchEvent(new Event("change"));
  },{passive:false});
  for (const threshold of flowPresets) {
    const button = node("button",fmt(threshold)+" 筆");
    button.type = "button";
    button.dataset.threshold = threshold;
    button.addEventListener("click",() => setThreshold(threshold));
    byId("flow-presets").append(button);
  }
  bindMapButton("mobile-flow",() => {
    if(byId("rule").value==="fixed")setThreshold(byId("mobile-flow").dataset.next);
    else {togglePanel(true);switchPage("filters");}
  });
  bindMapButton("mobile-layer-toggle",() => {
    const mode = tripLayerModes[Number(byId("mobile-layer-toggle").dataset.next)];
    byId("show-links").checked = mode.links;
    byId("show-loops").checked = mode.loops;
    applyThreshold();
    announceMap(mode.label);
  });
  bindMapButton("mobile-clear",clearSelection);
  byId("lower-flow").addEventListener("click",event => {
    setThreshold(event.currentTarget.dataset.threshold);
    controls.min.focus();
  });
  bindMapButton("map-flow-recovery",() => {
    setThreshold(byId("map-flow-recovery").dataset.threshold);
    canvas.focus();
  });
  controls.min.addEventListener("input",applyThreshold);
  controls.min.addEventListener("change",() => {
    applyThreshold();
    controls.min.value = profileThresholds[state.profile];
  });
  byId("heat-open").addEventListener("click",heatmap);
  for (const button of byId("matrix-modes").children) {
    button.addEventListener("click",() => {
      state.matrixMode = button.dataset.matrix;
      heatmap();
    });
  }
  byId("paths").addEventListener("change",() => {
    if (!byId("paths").checked) {
      byId("cycle-route").value = "";
      changeRoute("");
    }
    invalidate();
  });
  byId("labels").addEventListener("change",invalidate);
  byId("show-links").addEventListener("change",applyThreshold);
  byId("show-loops").addEventListener("change",applyThreshold);
  cycleRoute.addEventListener("change",event => changeRoute(event.target.value));
}

function init() {
  if (!data || !base?.site?.length || !ctx) {
    byId("map-status").textContent = "無法載入地圖。請確認網站的資料檔與主頁放在一起。";
    return;
  }
  const farthestColour = arcPalette.at(-1)[0];
  byId("arc-ramp").style.background = "linear-gradient(90deg,"+arcPalette.map(([metres,rgb]) =>
    "rgb("+rgb+") "+(100*metres/farthestColour)+"%"
  ).join(",")+")";
  const [lon0,lat0] = [120.22,23.0];
  const rail = [(120.21292-lon0)*111320*Math.cos(lat0*Math.PI/180),(22.99714-lat0)*111195];
  const siteRings = base.site.flat();
  const siteShape = pathsToCanvas(siteRings,true);
  const siteCentre = centroidLabel(base.site);
  const areaCentre = largestAreaCentre(base.site);
  const siteLabel = areaCentre && ctx.isPointInPath(siteShape,...areaCentre,"evenodd") ? areaCentre : siteCentre;
  cityViews.rail = [...rail,6300];
  cityViews.base = [...siteCentre,baseViewSpan];
  geometry = {
    districts:pathsToCanvas(base.districts.flatMap(([,polygons]) => polygons.flat()),true),
    labels:base.districts.map(([name,polygons]) => [name,centroidLabel(polygons)]),
    roads:pathsToCanvas(base.roads),
    rail:pathsToCanvas(base.rail),
    hsrail:pathsToCanvas(base.hsrail),
    site:siteShape,
    siteLabel,
    osm:osm?.geometry ? Object.fromEntries(Object.entries(osm.geometry).map(([key,paths]) => [
      key,buildOsmLayer(paths,["water","parks","buildings"].includes(key)),
    ])) : null,
    routes:data.paths.map(([name,town,,paths]) => {
      const points = paths.flat();
      const xs = points.map(p => p[0]), ys = points.map(p => p[1]);
      return {name,town,paths,shape:pathsToCanvas(paths),
        bounds:[Math.min(...xs),Math.min(...ys),Math.max(...xs),Math.max(...ys)]};
    }),
  };
  byId("osm-credit").hidden = !geometry.osm;
  const baseStations = new Set(), railStations = new Set();
  for (const station of stations) {
    if (nearSite(station.p,geometry.site,siteRings,scopeRadius)) baseStations.add(station.id);
    if (Math.hypot(station.p[0]-rail[0],station.p[1]-rail[1])<=scopeRadius) railStations.add(station.id);
  }
  scopeStations.set("base",baseStations);
  scopeStations.set("rail",railStations);
  for (const route of geometry.routes) {
    if (!routeGroups.has(route.name)) routeGroups.set(route.name,[]);
    routeGroups.get(route.name).push(route);
  }
  byId("cycle-route").append(new Option("查看全部自行車道",""),
    ...[...routeGroups.keys()].sort((a,b) => a.localeCompare(b,"zh-TW")).map(name => new Option(name,name)));
  const districtFootprints = base.districts.map(([name,polygons]) => [name,pathsToCanvas(polygons.flat(),true)]);
  for (const station of stations) {
    if (!station.district) {
      const district = districtFootprints.find(([,shape]) => ctx.isPointInPath(shape,...station.p,"evenodd"));
      station.district = district?.[0] || "";
    }
  }
  const monthTitle = month => month.replace("-"," 年 ")+" 月";
  const all = monthValues;
  const trailing = all.at(-1);
  const annual = node("optgroup");
  annual.label = "票證期間";
  for (const [index,[,start,end,days]] of data.archives.entries()) {
    const key = "period-"+index;
    const title = start+" ～ "+end;
    periods.set(key,{title,months:all.filter(month => month>=start.slice(0,7) && month<=end.slice(0,7))});
    annual.append(new Option(title,key));
    byId("archive-ranges").append(node("li",title+"（來源涵蓋 "+fmt(days)+" 天）"));
  }
  periods.set("all",{title:all[0]+" ～ "+trailing,months:all});
  byId("mobile-month").max = monthValues.length-1;
  annual.append(new Option("全部 "+all.length+" 個月","all"));
  const monthly = node("optgroup");
  monthly.label = "依月份";
  for (const month of all.slice().reverse()) {
    const title = monthTitle(month);
    periods.set(month,{title,months:[month]});
    monthly.append(new Option(title,month));
  }
  controls.period.append(annual,monthly);
  const initialPeriod = [...periods].find(([,period]) => period.title===initialArchiveTitle)?.[0];
  controls.period.value = initialPeriod ?? trailing;
  byId("data-note").textContent = "臺南市 YouBike 站點 "+fmt(stations.length)+" 站（"+data.stationSnapshot+
    "）、臺南市自行車道 "+fmt(data.paths.length)+" 個路段、公共自行車電子票證資料（TO1A）3 份。";
  updateOptions();
  bindInputs();
  bindResearch();
  new ResizeObserver(resize).observe(byId("stage"));
  resize();
  changeScope(scopeFromHash());
  updatePeriod();
}

// Controls share the same filtered OD records. Drawing limits never remove records from statistics.
const flowWidth=n=>n<100?1:n<500?2:n<1000?3:n<5000?4:6;
const pct=(n,total)=>total?(100*n/total).toFixed(2)+"%":"—";
const decimal=n=>n.toLocaleString("zh-TW",{maximumFractionDigits:2});
const pageButtons=document.querySelectorAll("[data-page]");
function switchPage(page){
  byId("panel-content").dataset.current=page;
  for(const button of pageButtons){
    const active=button.dataset.page===page;
    button.setAttribute("aria-pressed",active);
    byId(button.dataset.page).hidden=!active;
  }
  if(page==="analysis" && !byId("stats").hidden)ensureDistances();
  const resume=byId("resume");
  if(page==="overview")byId("compare-start").append(resume);
  else document.querySelector(".tabs").after(resume);
  resume.textContent="繼續比較 · 核對兩組條件";
  byId("existing").hidden=page!=="filters";
  document.querySelector(".panel").scrollTop=0;
  byId("panel-content").scrollTop=0;
}
function pickSection(key,value){
  for(const b of document.querySelectorAll("[data-"+key+"]")){
    const active=b.dataset[key]===value;
    b.setAttribute("aria-pressed",String(active));
    const target=key==="rank"?document.querySelector('[data-list="'+b.dataset.rank+'"]'):byId(b.dataset.study);
    if(target)target.hidden=!active;
  }
  if(key==="study" && value==="stats")ensureDistances();
}
let previousStyle="arrow";
function bindResearch(){
  byId("edit-period").onclick=()=>{switchPage("filters");controls.period.focus({preventScroll:true});};
  for(const b of document.querySelectorAll("[data-study]"))b.onclick=()=>pickSection("study",b.dataset.study);
  for(const b of document.querySelectorAll("[data-rank]"))b.onclick=()=>pickSection("rank",b.dataset.rank);
  byId("net-toggle").onclick=()=>{
    const style=byId("design");
    if(style.value==="net")style.value=previousStyle;
    else {previousStyle=style.value;style.value="net";}
    applyThreshold();
  };
  byId("stable").onchange=trend;
  byId("daily").onclick=()=>{
    const b=byId("daily");
    b.ariaPressed=String(b.ariaPressed!=="true");
    b.textContent=b.ariaPressed==="true"?"切換總量":"切換日均";
    if(state.pairs) applyThreshold();
  };
  byId("compare-start").before(byId("detail"));
  for(const b of pageButtons) b.onclick=()=>switchPage(b.dataset.page);
  for(const id of ["theme","design","rule","day-min"]) byId(id).onchange=()=>applyThreshold();
  for(const id of ["bins","unit"]) byId(id).onchange=heatmap;
  for(const id of ["exclude","order"]) byId(id).onclick=e=>{
    const el=e.currentTarget;
    el.setAttribute("aria-pressed",el.ariaPressed!=="true");
    heatmap();
  };
  byId("csv").onclick=()=>{
    const csv=[...byId("matrix-scroll").querySelectorAll("tr")].map(row=>[...row.cells].map(c=>
      '"'+c.innerText.replaceAll('"','""')+'"').join(",")).join("\r\n");
    const a=node("a");
    a.href=URL.createObjectURL(new Blob(["\uFEFF",csv],{type:"text/csv;charset=utf-8"}));
    a.download="OD-"+state.period+"-"+state.profile+"-"+state.view+".csv";
    a.click();setTimeout(()=>URL.revokeObjectURL(a.href),3000);
  };
  byId("trend").onclick=trend;
  bindComparison();
  byId("widths").replaceChildren(node("div","線寬下限（筆）"));
  for(const n of [1,100,500,1000,5000]){
    const line=node("span");
    line.style.height=flowWidth(n)+"px";
    const item=node("b");
    item.append(line,fmt(n));
    byId("widths").append(item);
  }
}
function showCoverage(links,extra,show,cutoff){
  const rule=byId("rule").value, net=byId("design").value==="net";
  const theme=byId("theme").value, mono=theme==="mono", style=byId("design").value;
  if(!net)previousStyle=style;
  const motion=style==="motion" && !mono && !reducedMotion.matches;
  const colour=!mono && (theme==="dark" || style==="classic");
  byId("net-toggle").textContent=net?"回到站間流向":"在地圖顯示失衡";
  byId("net-toggle").setAttribute("aria-pressed",String(net));
  canvas.classList.toggle("mono",mono);
  byId("stage").classList.toggle("paper",theme!=="dark");
  byId("stage").classList.toggle("balance-map",net);
  byId("balance-key").hidden=!net;
  byId("balance-key").textContent=mono?"圓越大，借還量越高。淨流量請見分析。":"紅色為淨流入，藍色為淨流出。圓越大，借還量越高。";
  const ramp=byId("arc-ramp");
  for(const el of [ramp,ramp.nextElementSibling,document.querySelector(".legend-ends")]) el.hidden=!colour;
  ramp.previousElementSibling.textContent=motion?"光點由借車站移向還車站":style==="classic"&&!mono?"顏色表示距借車站的遠近":"箭頭指向還車站";
  byId("style-note").textContent=mono && style!=="arrow"?"黑白模式使用固定箭頭":"";

  for(const el of document.querySelectorAll(".flow-controls,#flow-presets,#flow-period-note")) el.hidden=rule!=="fixed";
  byId("day-wrap").hidden=rule!=="day";
  byId("mobile-layer-toggle").disabled=net;
  byId("mobile-flow").disabled=net;
  if(net) byId("mobile-layer-label").textContent="失衡";
  byId("mobile-flow-value").textContent=rule==="fixed"?controls.min.value:"門檻";
  byId("mobile-flow-unit").textContent=rule==="fixed"?"筆":"";
  if(rule!=="fixed")byId("mobile-flow").setAttribute("aria-label","開啟連線門檻設定");
  const box=byId("brief");
  box.replaceChildren();
  for(const id of ["launch","resume","trend"]) byId(id).disabled=!state.pairs;

  if(!state.pairs){
    trendRun++;
    byId("context").textContent="等待資料…";
    for(const id of ["stats","station-info","audit","ranking","series"]) byId(id).replaceChildren();
    state.balance=null;state.hubs=null;return;
  }
  const n=links.reduce((s,e)=>s+e.count,extra?.count||0);
  const count=links.length+Number(!!extra);

  const daily=byId("daily").ariaPressed==="true";
  byId("total").textContent=daily?decimal(state.total/state.days):fmt(state.total);
  byId("total").nextElementSibling.textContent=daily?"筆／日":"筆借還旅次";
  byId("context").textContent=describe(selection())+" · "+fmt(state.total)+" 筆";
  box.append(node("b",daily?"合計 "+fmt(state.total)+" 筆 · "+state.days+" "+state.basis:"日均 "+decimal(state.total/state.days)+" 筆 · "+state.days+" "+state.basis));
  if(net) box.append(node("div",(mono?"黑白模式請看分析數值":"紅為淨流入，藍為淨流出，灰為平衡")+"。圓點大小表示篩選後借還量。"));
  else if(!show) box.append(node("div","已隱藏站間連線"));
  else {
    const row=node("div");row.className="cover-line";
    const condition=rule==="fixed"?"至少 "+fmt(cutoff)+" 筆":byId("rule").selectedOptions[0].textContent;
    row.append(node("span",condition+" · "+fmt(count)+" 條"),node("b","跨站涵蓋 "+pct(n,state.cross)));
    const meter=node("meter");
    meter.max=state.cross||1;meter.value=n;meter.setAttribute("aria-label","已顯示的跨站旅次占比");
    box.append(row,meter,node("div","已繪 "+fmt(n)+" 筆　未繪 "+fmt(state.cross-n)+" 筆"));

    if(!count && state.cross){
      const b=node("button","無連線達 "+fmt(cutoff)+" 筆，改看前 30 條");
      b.onclick=()=>{byId("rule").value="30";applyThreshold();};box.append(b);
    }
    if(rule.startsWith("p") && n*100<state.cross*Number(rule.slice(1))) box.append(node("div","受 1,000 條上限限制，未達目標"));
  }
}
function calendarDays(months,profile){
  let days=0;
  for(const month of months){
    const d=new Date(month+"-01T00:00:00Z"), m=d.getUTCMonth();
    for(;d.getUTCMonth()===m;d.setUTCDate(d.getUTCDate()+1)){
      if(profile==="all" || ([0,6].includes(d.getUTCDay())===(profile==="weekend"))) days++;
    }
  }
  return days;
}
function dayBasis(period,profile){
  const {months,title}=periods.get(period);
  const archive=data.archives.find(([,start,end])=>title===start+" ～ "+end);
  const covered=archive?.[3] || (period==="all"?data.archives.reduce((s,row)=>s+row[3],0):0);
  const exact=profile==="all" && covered;
  return {days:exact||calendarDays(months,profile),basis:exact?"涵蓋日":"日曆日（估）",months,covered};
}
function researchSummary(total,same){
  const {days,basis,months,covered}=dayBasis(state.period,state.profile);
  state.days=days;
  state.basis=basis;
  state.total=total;state.cross=total-same;
  const sum=k=>months.reduce((s,m)=>s+data.accounting[m][k],0);
  byId("audit").textContent=[
    "全市原始資料 · 未套用範圍與群像",
    fmt(sum("rows"))+" 筆，定位率 "+pct(sum("mapped"),sum("rows")),
    "可定位 "+fmt(sum("mapped"))+" ／ 未匹配 "+fmt(sum("unmatched"))+" ／ 異常 "+fmt(sum("invalid")),
    "資料涵蓋 "+(covered?covered+" 天":"天數未提供")+"，缺漏日期未提供。單月與週間、週末日均採日曆估算，未扣缺日。",
    "群像限一般型 2.0，依 06–23 時借車日分類，兩者相加不等於全部。無逐時或還車時間，無法判定尖峰。",
    "各期沿用 "+data.stationSnapshot+" 站點，站點遷移、增撤與實際營運日未校正。跨期變化可能受供給影響。",
    "兩區沿用相同方向。計畫區為界外加 500 公尺，車站為中心半徑 500 公尺，面積不同。"
  ].join("\n\n");
  state.balance=stations.map(st=>({id:st.id,rent:0,back:0}));
  for(const e of state.filtered){
    state.balance[e.a].rent+=e.count;
    state.balance[e.b].back+=e.count;
  }
  for(const v of state.balance){v.volume=v.back+v.rent;v.net=v.back-v.rent;}
  const busy=[...state.balance].filter(v=>v.volume).sort((a,b)=>b.volume-a.volume);
  state.maxVolume=busy[0]?.volume||1;
  state.hubs=new Set(busy.slice(0,6).map(s=>s.id));
  const links=[];
  for(const edge of state.filtered){
    if(edge.a===edge.b || (links.length===10 && edge.count<=links[9].count))continue;
    links.push(edge);
    links.sort((a,b)=>b.count-a.count);
    if(links.length>10)links.pop();
  }
  const ranking=byId("ranking");
  const routes=node("div"),hubs=node("div");
  routes.dataset.list="flows";hubs.dataset.list="stations";
  ranking.replaceChildren(routes,hubs);
  routes.append(node("h3","跨站前十名 · 點選定位路線 · 單位為筆"));
  addRows(routes,links);
  hubs.append(node("h3","借還量前十站 · 點選看分析 · 借還各計一次"));
  pickSection("rank",document.querySelector('[data-rank][aria-pressed="true"]').dataset.rank);
  for(const v of busy.slice(0,10)) rank(hubs,stations[v.id].name,fmt(v.volume),v.volume/state.maxVolume,()=>{
    focusStations([v.id]);select({station:stations[v.id]});pickSection("study","balance");switchPage("analysis");

  });
  state.distancePending=true;
  if(!byId("analysis").hidden && !byId("stats").hidden) ensureDistances();
  stationPanel();
}
function rank(container,label,value,ratio,action){
  const bar=node(action?"button":"div");
  bar.className="rank";
  bar.style.background="linear-gradient(90deg,#265149 "+ratio*100+"%,#1a2a2c 0)";
  bar.append(node("span",label),node("b",value));
  if(action) bar.onclick=action;
  container.append(bar);
}
function addRows(container,links){
  if(!links.length) container.append(node("p","無跨站旅次"));
  for(const e of links.slice(0,10)) rank(container,stations[e.a].name+" → "+stations[e.b].name,
    fmt(e.count),e.count/links[0].count,()=>focusPair(e));
}
function ensureDistances(){
  if(!state.pairs || !state.distancePending)return;
  distanceStats(state.filtered.filter(e=>e.a!==e.b),state.total-state.cross);
  state.distancePending=false;
}
function distanceStats(links,same){
  const box=byId("stats");
  const zone=scopeStations.get(state.view);
  const size=zone?.size||stations.length;
  const events=state.balance.filter(v=>!zone||zone.has(v.id)).reduce((s,v)=>s+v.volume,0);
  box.replaceChildren(node("h3","篩選結果 · 全部符合旅次"),
    node("div","同站 "+pct(same,state.total)+" ／ 跨站 "+pct(state.cross,state.total)),
    node("div","範圍內每站每日 "+decimal(events/size/state.days)+" 次借還（"+size+" 站，借還各計一次）"));
  if(!links.length) return;
  const bounds=[500,1000,2000,3000,5000,Infinity], bins=bounds.map(()=>0);
  let sum=0;
  for(const e of links){
    const [x,y]=stations[e.a].p,[u,v]=stations[e.b].p;
    e.metres=Math.hypot(x-u,y-v);
    bins[bounds.findIndex(b=>e.metres<b)]+=e.count;
    sum+=e.count*e.metres;
  }
  links.sort((a,b)=>a.metres-b.metres);
  function quantile(p){
    let k=0;
    return Math.round(links.find(e=>(k+=e.count)>=p*state.cross).metres);
  }
  box.append(node("h3","跨站直線距離 · 依旅次加權"),
    node("div","平均 "+fmt(Math.round(sum/state.cross))+" m ／ 中位 "+fmt(quantile(.5))+" m"),
    node("div","P75 "+fmt(quantile(.75))+" m ／ P90 "+fmt(quantile(.9))+" m"));
  bins.forEach((n,i)=>rank(box,["< 0.5","0.5–1","1–2","2–3","3–5","≥ 5"][i]+" km",fmt(n)+" · "+pct(n,state.cross),n/state.cross));
  box.append(node("div","區間含下限、不含上限。站間距離非騎乘里程。"));
}
let trendRun=0;
function stationPanel(){
  trendRun++;
  byId("series").replaceChildren();
  const box=byId("station-info"), id=state.selected?.station?.id;
  byId("trend").disabled=false;
  byId("trend").textContent="36 個月趨勢 · "+(stations[id]?.name||"目前篩選");
  box.replaceChildren(node("h3",stations[id]?.name||"淨流量絕對值前十站"),
    node("div","站名與借還筆數　　　　　 淨流量 ／ 指數"));
  box.lastChild.className="memo";
  const values=id===undefined?[...state.balance].filter(v=>v.volume).sort((a,b)=>Math.abs(b.net)-Math.abs(a.net)).slice(0,10):[state.balance[id]];
  for(const v of values){
    const label=stations[v.id].name+" · 借 "+fmt(v.rent)+" 還 "+fmt(v.back);
    rank(box,label,(v.net>0?"+":"")+fmt(v.net)+" ／ "+(v.volume?(v.net/v.volume).toFixed(2):"—"),Math.abs(v.net)/(v.volume||1),
      ()=>{focusStations([v.id]);select({station:stations[v.id]});});
  }
  box.append(node("p","淨流量＝還－借，指數＝淨流量／借還總量。單向篩選只反映所選旅次，評估站點平衡請用雙向且不限起訖站。"));
  if(id!==undefined){
    for(const [k,title] of [["b","主要來源"],["a","主要去向"]]){
      box.append(node("h3",title));
      addRows(box,state.filtered.filter(e=>e[k]===id&&e.a!==e.b).sort((a,b)=>b.count-a.count));
    }
  }
}
async function trend(){
  const token=++trendRun, el=byId("series"), id=state.selected?.station?.id;
  const a=endpoint(controls.rent.value), b=endpoint(controls.back.value), zone=scopeStations.get(state.view);
  const direction=directions[state.view], dist=state.districtPair, profile=state.profile;
  const rows=[];
  const continuous=byId("stable").checked;
  let kept=null;
  try{
    if(continuous){
      const monthsActive=new Uint8Array(stations.length);
      for(const m of data.months){
        el.textContent="比對有紀錄站點 "+m;
        const file=await loadMonth(m,profile!=="all");
        if(token!==trendRun)return;
        const active=new Set();
        for(let j=0;j<file.byteLength;j+=8){
          if(profile!=="all"&&!file.getUint16(j+(profile==="weekday"?4:6),true))continue;
          const key=file.getUint32(j,true);
          active.add(key>>>16);active.add(key&65535);
        }
        for(const st of active)monthsActive[st]++;
      }
      kept=new Set(stations.filter(st=>monthsActive[st.id]===data.months.length).map(st=>st.id));
    }
    for(const m of data.months){
      const file=await loadMonth(m,profile!=="all");
      if(token!==trendRun) return;
      el.textContent="讀取 "+m+"…";
      let rent=0,back=0,total=0;
      for(let i=0;i<file.byteLength;i+=8){
        const key=file.getUint32(i,true),from=key>>>16,to=key&65535;
        if(kept&&(!kept.has(from)||!kept.has(to)))continue;
        if(id!==undefined && from!==id && to!==id) continue;
        if((a!==null&&a!==from)||(b!==null&&b!==to)) continue;
        if(zone && !((direction!=="in" && zone.has(from)) || (direction!=="out" && zone.has(to)))) continue;
        if(dist && (districtOf(from)!==dist[0]||districtOf(to)!==dist[1])) continue;
        const n=profile==="all"?file.getUint32(i+4,true):file.getUint16(i+(profile==="weekday"?4:6),true);
        total+=n;if(from===id)rent+=n;if(to===id)back+=n;
      }
      rows.push({m,total,rent,back});
    }
    const chart=node("canvas");chart.width=600;chart.height=250;chart.id="chart";
    const c=chart.getContext("2d"), peak=Math.max(1,...rows.map(r=>r.total));
    el.replaceChildren(node("p",id===undefined?"總旅次":"綠為借、橘為還。總旅次同站只計一次。"),chart);
    for(const k of id===undefined?["total"]:["rent","back"]){
      c.strokeStyle=k==="back"?"#ffb76a":"#85efd0";c.lineWidth=4;c.beginPath();
      rows.forEach((r,i)=>c.lineTo(6+i*16.7,240-226*r[k]/peak));c.stroke();
    }
    if(kept)el.append(node("div",kept.size+" 站每月均有此群組紀錄，僅納入兩端均符合者，非營運日證明。"));
    el.append(node("div","2023.11 → 2026.10 ｜ 月量、年增率"));
    rows.forEach((r,i)=>{
      const last=rows[i-12]?.total;
      rank(el,r.m+(id===undefined?"":" 借"+fmt(r.rent)+" 還"+fmt(r.back)),fmt(r.total)+" · "+(last?pct(r.total-last,last):"—"),r.total/peak);
    });
    el.append(node("div","零筆可能尚未設站或缺資料，年增率按同月總量計。"));
  }catch{if(token===trendRun) el.textContent="未能取得完整月檔，請重試。";}
}

// Keep a fixed baseline independent of subsequent filters.
let reference;
const directionText={in:"在區內還車",out:"從區內借車",both:"借或還在區內"};
function selection(){
  return {view:state.view,period:state.period,profile:state.profile,direction:directions[state.view],
    rent:endpoint(controls.rent.value),back:endpoint(controls.back.value),district:state.districtPair?.slice()};
}
function describe(q){
  return [scopeNames[q.view],directionText[q.direction],profileNames[q.profile],periods.get(q.period).title,
    q.rent!==null?"借自"+stations[q.rent].name:"",q.back!==null?"還至"+stations[q.back].name:"",
    q.district?.join(" → ")].filter(Boolean).join(" · ");
}
function snapshot(){
  const query=selection();
  return {query,caption:describe(query),days:state.days,basis:state.basis,edges:state.filtered,total:state.total};
}
async function comparisonData(q){
  if(JSON.stringify(q)===JSON.stringify(selection()))return snapshot();
  const {months}=periods.get(q.period);
  const loaded=await Promise.all(months.map(m=>loadMonth(m,q.profile!=="all")));
  const result=await combinePeriod(loaded,q.profile,state.epoch);
  if(!result)throw Error("period changed");
  const {filtered:edges,total}=filterTrips(result.combined,q);
  const {days,basis}=dayBasis(q.period,q.profile);
  return {query:q,caption:describe(q),days,basis,edges,total};
}
function bindComparison(){
  const setup=byId("setup"),run=byId("versus"),hint=byId("saved");
  const first=byId("first-period"),next=byId("next-period"),resume=byId("resume");
  for(const select of [first,next]){
    for(const option of controls.period.children)select.append(option.cloneNode(true));
    select.onchange=preview;
  }
  let kind="week",revision=0;
  const buttons=[...byId("kinds").children];
  function selections(){
    const a=selection(),b=selection();
    if(kind==="week"){a.profile="weekday";b.profile="weekend";}
    if(kind==="direction"){a.direction="out";b.direction="in";}
    if(kind==="period"){a.period=first.value;b.period=next.value;}
    if(kind==="custom")return [reference?.query,b];
    return [a,b];
  }
  function names(a,b){
    if(kind==="week")return ["週間","週末"];
    if(kind==="direction")return ["區內借車","區內還車"];
    if(kind==="period")return [a,b].map(q=>periods.get(q.period).title.replaceAll(" ",""));
    return ["基準組","比較組"];
  }
  function preview(){
    revision++;
    const custom=kind==="custom", period=kind==="period";
    const [a,b]=selections(),same=JSON.stringify(a)===JSON.stringify(b);
    for(const btn of buttons)btn.setAttribute("aria-pressed",btn.dataset.kind===kind);
    byId("manual").hidden=!custom;
    byId("preset").hidden=custom;
    for(const input of [first,next])input.hidden=input.previousElementSibling.hidden=!period;
    byId("shared").textContent=custom?"":kind==="week"?"同一期間、同一範圍，按日平均比較。":period?"選兩段期間，其他篩選維持不變。":"比較從區內借走與騎入區內歸還的旅次。";
    const box=byId(custom?"manual-pair":"preview-pair");
    box.replaceChildren();
    const labels=names(a,b);
    if(a)box.append(node("div",labels[0]+"　｜　基準\n"+describe(a)));
    box.append(node("div",(!a?"目前條件\n":labels[1]+"　｜　比較\n")+describe(b)));
    for(const row of box.children)row.className="condition";
    byId("guide").textContent=!reference?"先把目前的篩選條件設為基準。":same?
      "基準已保留。按「調整篩選」改月份或站點，再按「繼續比較」。":"請核對兩組條件。結果會顯示比較組比基準組多或少幾筆。";
    byId("pin").hidden=!!reference;
    byId("edit").hidden=byId("reset").hidden=!reference;
    run.hidden=!a;
    run.disabled=!a||same;
    hint.textContent=same?(period?"兩段期間相同，請更換其中一段。":"只改底圖、視角或線條門檻，統計條件仍然相同。"):
      kind==="week"?"兩組均限一般型 2.0，依借車日分組，時段為 06:00–23:59。比較不會改動主地圖。":
      custom&&!a?"例如先選臺南車站，再與計畫區比較。基準只保留到本頁關閉或重新整理。":"比較採用全部符合篩選的旅次，不受地圖顯示門檻影響。";
  }
  function openSetup(reset){
    if(!state.pairs||state.busy)return;
    if(reset){
      kind=reference?"custom":"week";
      next.value=state.period;
      const months=periods.get(state.period).months;
      const start=data.months.indexOf(months[0]);
      const previous=[...periods].find(([,p])=>p.months.length===months.length&&p.months.at(-1)===data.months[start-1]);
      first.value=previous?.[0]??(state.period===data.months[0]?state.period:"period-0");
      if(first.value===next.value)next.value=months.length===1?data.months[1]:"period-1";
    }
    buttons[2].hidden=state.view==="city";
    if(kind==="direction"&&state.view==="city")kind="week";
    preview();setup.showModal();setup.scrollTop=0;
  }
  setup.onclose=()=>{revision++;};
  buttons.forEach(btn=>btn.onclick=()=>{kind=btn.dataset.kind;preview();});
  byId("launch").onclick=()=>openSetup(true);
  resume.onclick=()=>{kind="custom";openSetup(false);};
  byId("pin").onclick=()=>{
    reference=snapshot();resume.hidden=false;preview();byId("edit").focus();
  };
  byId("edit").onclick=()=>{
    setup.close();switchPage("filters");
    resume.scrollIntoView({block:"nearest"});
  };
  byId("reset").onclick=()=>{reference=null;resume.hidden=true;preview();};
  byId("revise").onclick=()=>{dialog.close();openSetup(false);};
  run.onclick=async()=>{
    const generation=++revision;
    const [a,b]=selections();
    run.disabled=true;
    hint.textContent="正在整理兩組旅次…";
    try{
      const left=kind==="custom"?reference:await comparisonData(a);
      if(generation!==revision||!setup.open)return;
      const right=await comparisonData(b);
      if(generation!==revision||!setup.open)return;
      if(!left.total&&!right.total){hint.textContent="兩組都沒有符合的旅次，請調整期間或站點。";return;}
      setup.close();
      showResults(left,right);
    }catch{
      if(generation===revision){hint.textContent="月資料未能完整載入，請再試一次。";run.disabled=false;}
    }
  };
  const l=byId("left"),r=byId("right"), dialog=byId("compare");
  let pair,diff,delta,view;
  function redraw(){
    const old={...camera};
    Object.assign(camera,view,{w:540,h:340,pixel:2,pitch:0,angle:0});
    try{
      for(const [i,cv] of [l,r].entries()){
        cv.width=1080;cv.height=680;
        const c=cv.getContext("2d");
        const [x,y]=project([0,0]);
        c.setTransform(2*camera.scale,0,0,-2*camera.scale,x*2,y*2);
        c.fillStyle="#203637";c.fill(geometry.districts,"evenodd");
        c.strokeStyle="#425657";c.lineWidth=1/camera.scale;c.stroke(geometry.roads);
        c.strokeStyle="#b0ebd0";c.stroke(geometry.site);
        c.setTransform(2,0,0,2,0,0);
        c.font="13px sans-serif";c.fillStyle="#9eb4b0";
        for(const [name,p] of geometry.labels) c.fillText(name,...project(p));
        for(const e of (i&&delta?diff:pair[i].top).slice(0,50).reverse()){
          const [u,v]=project(stations[e.a].p),[w,z]=project(stations[e.b].p);
          c.strokeStyle=e.avg<0?"#77acff":i&&delta?"#ff9577":"#73f7d4";
          c.lineWidth=1+Math.log1p(Math.abs(e.avg));c.globalAlpha=.78;
          c.beginPath();c.moveTo(u,v);c.lineTo(w,z);c.stroke();
          c.save();c.translate(u+.7*(w-u),v+.7*(z-v));c.rotate(Math.atan2(z-v,w-u));
          c.beginPath();c.moveTo(-5,-3);c.lineTo(0,0);c.lineTo(-5,3);c.stroke();c.restore();
        }
      }
    }finally{Object.assign(camera,old);}
  }
  for(const cv of [l,r]){
    let start;
    cv.onpointerdown=e=>{cv.setPointerCapture(e.pointerId);start=[e.clientX,e.clientY];};
    cv.onpointermove=e=>{
      if(!cv.hasPointerCapture(e.pointerId)||!start)return;
      const f=540/cv.clientWidth/view.scale;
      view.x-=(e.clientX-start[0])*f;view.y+=(e.clientY-start[1])*f;
      start=[e.clientX,e.clientY];redraw();
    };
  }
  byId("more").onclick=()=>{view.scale*=1.4;redraw();};
  byId("less").onclick=()=>{view.scale/=1.4;redraw();};
  byId("delta").onclick=()=>{
    delta=!delta;byId("delta").textContent=delta?"回到兩組地圖":"查看增減分布";
    byId("cap-b").textContent=delta?"比較組減去基準組 · 每日平均差值\n橘色代表增加，藍色代表減少。顯示變化最大的 50 條流向。":pair[1].label;
    redraw();
  };
  function showResults(baseline,current){
    pair=[baseline,current];delta=false;byId("delta").textContent="查看增減分布";
    const labels=names(baseline.query,current.query);
    const changes=new Map();
    pair.forEach((p,i)=>{
      p.label=labels[i]+"　每日 "+decimal(p.total/p.days)+" 筆\n"+p.caption+"\n"+fmt(p.total)+" 筆 ÷ "+p.days+" "+p.basis;
      byId(i?"cap-b":"cap-a").textContent=p.label;
      p.top=[];
      for(const {a,b,count} of p.edges){
        if(a===b)continue;
        const avg=count/p.days,key=pairKey(a,b);
        p.top.push({a,b,avg});
        changes.set(key,{a,b,avg:(changes.get(key)?.avg||0)+(i?avg:-avg)});
      }
      p.top.sort((a,b)=>b.avg-a.avg);
    });
    diff=[...changes.values()].filter(e=>Math.abs(e.avg)>1e-10).sort((a,b)=>Math.abs(b.avg)-Math.abs(a.avg));
    const [a,b]=pair, change=b.total/b.days-a.total/a.days;
    const relative=a.total?"（"+pct(Math.abs(change),a.total/a.days)+"）":"";
    const amount=Math.abs(change)<.005?"不到 0.005":decimal(Math.abs(change));
    byId("headline").textContent=Math.abs(change)<1e-10?"兩組每日平均旅次相同":
      labels[1]+"日均比"+labels[0]+(change>0?"多 ":"少 ")+amount+" 筆"+relative;
    const warnings=[];
    if(a.query.view!==b.query.view)warnings.push("兩組涵蓋的範圍與站數不同。");
    if((a.query.profile==="all")!==(b.query.profile==="all"))warnings.push("兩組車種或時段不同。");
    if(!a.total||!b.total)warnings.push("有一組查無符合的紀錄，不代表沒有需求。");
    if(a.basis.includes("估")||b.basis.includes("估"))warnings.push("日均按日曆估算，未扣缺漏日。");
    byId("compare-note").textContent=warnings.join("")+" 總量含同站借還。兩圖各畫日均前 50 條跨站流向，可同步拖曳。";
    byId("change").textContent=diff.length?"每日變化最大的跨站流向（正值增加，負值減少）":"兩組沒有跨站流量差異。";
    byId("diff").replaceChildren();
    for(const e of diff.slice(0,10))rank(byId("diff"),stations[e.a].name+" → "+stations[e.b].name,(e.avg>0?"+":"")+e.avg.toFixed(3),Math.abs(e.avg/diff[0].avg));
    view={x:camera.x,y:camera.y,scale:camera.scale*Math.min(540/camera.w,340/camera.h)};
    const matrix=node("details");
    matrix.append(node("summary","展開行政區增減表（比較組減基準組，含同站）"));
    const cells=new Map(),origins=new Set(),destinations=new Set();
    pair.forEach((p,i)=>{
      for(const e of p.edges){
        const a=districtOf(e.a), b=districtOf(e.b), key=a+"→"+b;
        origins.add(a);destinations.add(b);
        cells.set(key,(cells.get(key)||0)+(i?1:-1)*e.count/p.days);
      }
    });
    const scroll=node("div"), table=node("table");
    scroll.className="matrix-scroll";scroll.style.maxHeight="42vh";table.className="matrix";
    const header=table.createTHead().insertRow();
    for(const name of ["借／還",...destinations])header.append(node("th",name));
    const body=table.createTBody();
    for(const a of origins){
      const row=body.insertRow();row.append(node("th",a));
      for(const b of destinations){
        const n=cells.get(a+"→"+b)||0,cell=row.insertCell();
        cell.textContent=Math.abs(n)<.0005?"—":(n>0?"+":"")+n.toFixed(3);
        cell.style.background=n>.0005?"#793e30":n<-.0005?"#25466a":"#253338";
      }
    }
    scroll.append(table);matrix.append(scroll);byId("diff").prepend(matrix);
    dialog.showModal();dialog.scrollTop=0;redraw();
  };
}

init();
