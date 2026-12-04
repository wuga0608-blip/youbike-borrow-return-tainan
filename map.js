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
const directions = {base:"in",rail:"both"};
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
const heatSide = matchMedia("(min-width:1180px) and (hover:hover)");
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

function resizeCanvas() {
  camera.pixel = Math.min(devicePixelRatio || 1,touchMoving || sliderMoving ? 1 : 2);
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

function drawBase(preview=false) {
  ctx.fillStyle = "#10191d";
  ctx.fillRect(0,0,camera.w,camera.h);
  ctx.save();
  groundTransform();
  ctx.fillStyle = "#182527";
  ctx.fill(geometry.districts,"evenodd");
  const streetMap = geometry.osm;
  if (streetMap) {
    const bounds = viewportGroundBounds();
    ctx.fillStyle = "#142932";
    ctx.fill(visibleOsmPath(streetMap.water,bounds),"evenodd");
    if (camera.scale>.022) {
      ctx.fillStyle = "#1d302b";
      ctx.fill(visibleOsmPath(streetMap.parks,bounds),"evenodd");
      if (!preview) stroke(visibleOsmPath(streetMap.minor,bounds),"#28363a",camera.scale>.055 ? .88 : .58);
    }
    if (!preview && camera.scale>.075) {
      ctx.fillStyle = "#272f30";
      ctx.fill(visibleOsmPath(streetMap.buildings,bounds),"evenodd");
    }
    stroke(visibleOsmPath(streetMap.rivers,bounds),"#294550",camera.scale>.035 ? 1.4 : .82);
    if (!preview || camera.scale>.022) {
      stroke(visibleOsmPath(streetMap.streets,bounds),"#35454a",camera.scale>.035 ? 1.22 : .63);
    }
    stroke(visibleOsmPath(streetMap.main,bounds),"#4a585b",camera.scale>.035 ? 1.75 : .85);
    stroke(visibleOsmPath(streetMap.rail,bounds),"#637276",.85,[2,4]);
  } else {
    stroke(geometry.roads,"#2d3b3d",camera.scale>.045 ? 1.1 : .65);
    stroke(geometry.rail,"#667578",.8,[2,4]);
    stroke(geometry.hsrail,"#526267",.8,[5,4]);
  }
  stroke(geometry.districts,"#4a6260",.7,[3,5]);
  ctx.fillStyle = "#4caa8736";
  ctx.fill(geometry.site,"evenodd");
  stroke(geometry.site,"#9cefd4",2,[6,3]);
  hitPaths = [];
  if (byId("paths").checked) {
    for (const route of geometry.routes) {
      const active = route.name===state.route || state.selected?.route===route;
      stroke(route.shape,active ? "#ead7ff" : state.route ? "#8e79a460" : "#c5a7ff",
        active ? 2.7 : 1.4,[5,3]);
      hitPaths.push(route);
    }
  }
  ctx.restore();
  ctx.fillStyle = "#91ada78f";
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
    ctx.strokeStyle = "#122025";
    ctx.lineWidth = 3.5;
    ctx.strokeText("計畫區",...label);
    ctx.fillStyle = "#bafbe6";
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
  const steps = useGradient && !rise ? 1 : style.steps;
  const path = [];
  for (let i=0;i<=steps;i++) {
    const t = i/steps;
    path.push([x+dx*t,y+dy*t-4*rise*t*(1-t)]);
  }
  ctx.globalAlpha = alpha;
  ctx.lineWidth = (highlighted ? 1.5 : 0)+.85+intensity*.62;
  ctx.beginPath();
  ctx.moveTo(x,y);
  if (useGradient) {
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

function draw(time=performance.now()) {
  if (mobileMotion) advanceMobileMotion(time);
  frame = 0;
  if (!camera.scale || !geometry) return;
  ctx.setTransform(camera.pixel,0,0,camera.pixel,0,0);
  ctx.lineJoin = ctx.lineCap = "round";
  const preview = touchMoving || sliderMoving;
  drawBase(preview);
  hitArcs = [];
  hitPoints = [];
  const held = state.pairs ? state.selected?.edge : null;
  const station = state.selected?.station?.id;
  const fastArcs = compactLayout.matches;
  for (const edge of state.visible) {
    if (edge.a===edge.b && edge!==held) drawLoop(edge,station===edge.a);
  }
  if (held && held.a===held.b && byId("show-loops").checked) drawLoop(held,true);
  drawStationLinks(held,station,fastArcs,preview);
  const chosen = new Set([endpoint(controls.rent.value),endpoint(controls.back.value),
    held?.a,held?.b,state.selected?.station?.id]);
  const origin = held && held.a!==held.b ? held.a : null;
  ctx.textAlign = "left";
  ctx.font = '12px "Microsoft JhengHei",sans-serif';
  const scope = scopeStations.get(state.view);
  const showLabels = byId("labels").checked && camera.scale>.045;
  for (const station of stations) {
    const p = project(station.p);
    if (!visiblePoint(p,8)) continue;
    const active = chosen.has(station.id);
    const scoped = scope?.has(station.id);
    const radius = active ? 5 : scoped ? 3 : camera.scale>.04 ? 2.7 : 1.7;
    ctx.fillStyle = station.id===origin ? "#3ebbf8" : active ? "#f9d277" : scoped ? "#182528" : "#b9e8df";
    ctx.beginPath();
    ctx.arc(...p,radius,0,2*Math.PI);
    ctx.fill();
    if (scoped && !active) {
      ctx.strokeStyle = "#bfeee1";
      ctx.lineWidth = 1.1;
      ctx.stroke();
    }
    hitPoints.push({station,p});
    if (active || showLabels) {
      ctx.strokeStyle = "#122025";
      ctx.lineWidth = 3;
      ctx.strokeText(station.name,p[0]+7,p[1]-5);
      ctx.fillText(station.name,p[0]+7,p[1]-5);
    }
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
  state.tracked = item?.edge ? pairKey(item.edge.a,item.edge.b) : null;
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

function updateFilter() {
  if (!state.pairs) return;
  const a = endpoint(controls.rent.value), b = endpoint(controls.back.value);
  const zone = scopeStations.get(state.view);
  const direction = directions[state.view];
  const districtPair = state.districtPair;
  const filtered = [];
  let total = 0, same = 0;
  for (const [key,count] of state.pairs) {
    const from = key >>> 16, to = key & 65535;
    if ((a !== null && from !== a) || (b !== null && to !== b)) continue;
    if (zone && !((direction!=="in" && zone.has(from)) || (direction!=="out" && zone.has(to)))) continue;
    if (districtPair && (districtOf(from)!==districtPair[0] || districtOf(to)!==districtPair[1])) continue;
    filtered.push({a:from,b:to,count});
    total += count;
    if (from === to) same += count;
  }
  state.filtered = filtered;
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
  const showLinks = byId("show-links").checked;
  const showLoops = byId("show-loops").checked;
  updateMobileLayerToggle(showLinks,showLoops);
  const minimumLoopCount = state.loopClasses[0].minimum;
  const stationLinks = [], loops = [];
  let maxLink = 0;
  for (const edge of state.filtered) {
    if (edge.a===edge.b) {
      if (showLoops && edge.count>=minimumLoopCount) loops.push(edge);
    } else {
      maxLink = Math.max(maxLink,edge.count);
      if (edge.count>=min) stationLinks.push(edge);
    }
  }
  if (showLinks) stationLinks.sort((a,b) => b.count-a.count);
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
  lower.hidden = !showLinks || !maxLink || maxLink>=min;
  lower.textContent = "改用 "+fmt(maxLink)+" 筆";
  lower.dataset.threshold = maxLink;
  const recovery = byId("map-flow-recovery");
  recovery.hidden = !state.pairs || lower.hidden || Boolean(extra);
  recovery.textContent = "無站間連線 · 降至 "+fmt(maxLink)+" 筆";
  recovery.dataset.threshold = maxLink;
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
  const yieldBetweenBatches = compactLayout.matches && !singleMonth;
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
  const districts = state.matrixMode==="district";
  const group = districts ? districtOf : id => id;
  const limits = districts ? [1,100,1000,10000,50000] : heatLimits;
  const legend = districts ? ["0","1–99","100–999","1,000–9,999","10,000–49,999","50,000 以上"] :
    ["0","1–9","10–99","100–499","500–1,999","2,000 以上"];
  const label = (id,side) => id===-1 ? "其他"+side+"站" : districts ? id : stations[id].name;
  const rentals = new Map(), returns = new Map();
  for (const edge of state.filtered) {
    const a = group(edge.a), b = group(edge.b);
    rentals.set(a,(rentals.get(a)||0)+edge.count);
    returns.set(b,(returns.get(b)||0)+edge.count);
  }
  const ordered = values => districts ? [...values.keys()].sort((a,b) => a.localeCompare(b,"zh-TW")) :
    [...values].sort((a,b) => b[1]-a[1]).slice(0,14).map(([id]) => id);
  const rows = ordered(rentals), columns = ordered(returns);
  const rowIds = new Set(rows), columnIds = new Set(columns);
  if (rentals.size>rows.length) rows.push(-1);
  if (returns.size>columns.length) columns.push(-1);
  const grid = new Map(rows.map(row => [row,new Map()]));
  const rowTotals = new Map(), columnTotals = new Map();
  let total = 0;
  for (const edge of state.filtered) {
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
  const body = table.createTBody();
  for (const a of rows) {
    const row = body.insertRow();
    const th = node("th",label(a,"借車"));
    th.scope = "row";
    row.append(th);
    for (const b of columns) {
      const td = row.insertCell(), entry = grid.get(a).get(b);
      const count = entry?.count || 0;
      const bin = limits.filter(limit => count>=limit).length;
      td.style.setProperty("--shade",heatColors[bin]);
      if (bin>=4) td.style.color = "#102420";
      if (!count || (!districts && !entry.edge)) { td.textContent = count ? fmt(count) : "—"; continue; }
      const button = node("button",fmt(count));
      button.type = "button";
      button.setAttribute("aria-label",districts ? a+" 至 "+b+"，"+fmt(count)+" 筆旅次" : linesFor({edge:entry.edge}).join("，"));
      button.addEventListener("click",() => {
        const restoreFocus = document.activeElement===button;
        if (!heatSide.matches) dialog.close();
        if (districts) {
          focusDistrictPair(a,b);
          if (restoreFocus && dialog.open) dialog.querySelector(".matrix tbody button")?.focus();
        } else focusPair(entry.edge);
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
  byId("matrix-description").textContent += " 熱圖包含低於繪圖門檻的旅次。";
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
  if (!dialog.open) {
    dialog.classList.toggle("heat-side",heatSide.matches);
    if (heatSide.matches) dialog.show();
    else dialog.showModal();
  }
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
      const [x,y] = rotationAnchor;
      rotationAnchor = [event.clientX,event.clientY];
      rotateDesktop(event.clientX-x,event.clientY-y);
      return;
    }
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
  byId("panel-action").textContent = open ? "收合篩選" : "展開篩選";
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
      directions[state.view] = direction;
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
  bindMapButton("mobile-flow",() => setThreshold(byId("mobile-flow").dataset.next));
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
  const dialog = byId("heat");
  heatSide.addEventListener("change",() => { if (dialog.open) dialog.close(); });
  dialog.addEventListener("keydown",event => {
    if (event.key==="Escape" && dialog.classList.contains("heat-side")) dialog.close();
  });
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
  new ResizeObserver(resize).observe(byId("stage"));
  resize();
  changeScope(scopeFromHash());
  updatePeriod();
}

init();
