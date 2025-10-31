
const limitar = (v, min, max) => Math.max(min, Math.min(max, v));
const ahora = () => performance.now();

// Direcciones y bits (coinciden con Laberinto.celdas)
const DIRECCIONES = {
  arriba:   {dx: 0, dy: -1, bit: 1, nombre: "arriba"},
  derecha:  {dx: 1, dy:  0, bit: 2, nombre: "derecha"},
  abajo:    {dx: 0, dy:  1, bit: 4, nombre: "abajo"},
  izquierda:{dx: -1,dy:  0, bit: 8, nombre: "izquierda"}
};
const ORDEN = ["arriba","derecha","abajo","izquierda"];

// -------------------------------
// Laberinto: generación por Búsqueda en Profundidad
// -------------------------------
class Laberinto {
  constructor(columnas, filas) {
    this.columnas = columnas;
    this.filas = filas;
    this.celdas = new Uint8Array(columnas * filas);
    this.visitadas = new Uint8Array(columnas * filas);
    this.inicio = {x: 0, y: 0};
    this.meta = {x: columnas-1, y: filas-1};
  }

  indice(x,y){ return y * this.columnas + x; }
  dentroDeLimites(x,y){ return x>=0 && y>=0 && x < this.columnas && y < this.filas; }

  abrir(x,y,claveDir){
    const dir = DIRECCIONES[claveDir];
    const nx = x + dir.dx, ny = y + dir.dy;
    const i = this.indice(x,y), ni = this.indice(nx,ny);
    this.celdas[i] |= dir.bit;
    const opuesto = dir.bit === 1 ? 4 : dir.bit === 4 ? 1 : dir.bit === 2 ? 8 : 2;
    this.celdas[ni] |= opuesto;
  }

  direccionesAleatorias(){
    const arr = ORDEN.slice();
    for (let i = arr.length-1; i>0; i--){
      const j = Math.floor(Math.random()*(i+1));
      [arr[i],arr[j]] = [arr[j],arr[i]];
    }
    return arr;
  }

  generar(){
    this.celdas.fill(0);
    this.visitadas.fill(0);
    const pila = [{x:this.inicio.x,y:this.inicio.y}];
    this.visitadas[this.indice(this.inicio.x,this.inicio.y)] = 1;
    while(pila.length){
      const cur = pila[pila.length-1];
      const dirs = this.direccionesAleatorias();
      let tallado = false;
      for(const d of dirs){
        const nx = cur.x + DIRECCIONES[d].dx, ny = cur.y + DIRECCIONES[d].dy;
        if(!this.dentroDeLimites(nx,ny)) continue;
        const ni = this.indice(nx,ny);
        if(this.visitadas[ni]) continue;
        this.abrir(cur.x, cur.y, d);
        this.visitadas[ni] = 1;
        pila.push({x:nx,y:ny});
        tallado = true;
        break;
      }
      if(!tallado) pila.pop();
    }
    this.meta = this.celdaMasLejana(this.inicio.x, this.inicio.y);
    return this;
  }

  celdaMasLejana(sx,sy){
    const dist = new Int32Array(this.columnas*this.filas).fill(-1);
    const cola = [{x:sx,y:sy}];
    dist[this.indice(sx,sy)] = 0;
    let lejos = {x:sx,y:sy}, mejor = 0;
    while(cola.length){
      const p = cola.shift();
      const celda = this.celdas[this.indice(p.x,p.y)];
      for(const k of ORDEN){
        const d = DIRECCIONES[k];
        if(!(celda & d.bit)) continue;
        const nx = p.x + d.dx, ny = p.y + d.dy;
        const ni = this.indice(nx,ny);
        if(dist[ni] !== -1) continue;
        dist[ni] = dist[this.indice(p.x,p.y)] + 1;
        cola.push({x:nx,y:ny});
        if(dist[ni] > mejor){ mejor = dist[ni]; lejos = {x:nx,y:ny}; }
      }
    }
    return lejos;
  }

  // corta pista Búsqueda en Anchura corta desde (fromX,fromY) hasta meta (maxPasos)
  pista(fromX, fromY, maxPasos = 8){
    const previo = new Int32Array(this.columnas*this.filas).fill(-1);
    const cola = [{x:fromX,y:fromY}];
    previo[this.indice(fromX,fromY)] = -2;
    const gi = this.indice(this.meta.x,this.meta.y);
    let encontrado = false;
    while(cola.length && !encontrado){
      const p = cola.shift();
      const celda = this.celdas[this.indice(p.x,p.y)];
      for(const k of ORDEN){
        const d = DIRECCIONES[k];
        if(!(celda & d.bit)) continue;
        const nx = p.x + d.dx, ny = p.y + d.dy;
        const ni = this.indice(nx,ny);
        if(previo[ni] !== -1) continue;
        previo[ni] = this.indice(p.x,p.y);
        cola.push({x:nx,y:ny});
        if(ni === gi){ encontrado = true; break; }
      }
    }
    if(!encontrado) return [];
    const camino = [];
    let cur = gi;
    while(cur !== -2){
      const cx = cur % this.columnas, cy = Math.floor(cur / this.columnas);
      camino.push({x:cx,y:cy});
      cur = previo[cur];
    }
    camino.reverse();
    return camino.slice(0, maxPasos);
  }
}

// Nodo A* auxiliar (se usa también para A*)
class NodoAStar {
  constructor(x,y,g,h,padre=null){
    this.x = x; this.y = y; this.g = g; this.h = h; this.f = g + h; this.padre = padre;
  }
}

// -------------------------------
// Juego: estado, entrada, dibujo y búsquedas
// -------------------------------
class Juego {
  constructor(canvas){
    this.canvas = canvas;
    this.ctx = canvas.getContext('2d');
    this.nivel = 1;
    this.velocidad = 3; // mantiene velocidad interna, pero control UI eliminado
    this.estado = "inicio"; // inicio | jugar | pausa | ganar
    this.pasos = 0;
    this.tiempoInicio = 0;
    this.transcurrido = 0;

    this.laberinto = null;
    this.tamanoCelda = 32;
    this.jugador = {x:0,y:0};
    this.queso = {x:0,y:0};
    this.pista = [];

    this.teclas = new Set();
    this.ultimoMovimiento = 0;

    this.imgRaton = new Image(); this.imgRaton.src = "mouse.png";
    this.imgQueso = new Image(); this.imgQueso.src = "cheese.png";

    // Auto move path (A* o Búsqueda en Anchura)
    this.caminoAuto = [];
    this.indiceAuto = 0;
    this.retrasoMovimientoAuto = 150;
    this.ultimoMovimientoAuto = 0;

    // restart delay after success (ms)
    this.retrasoReinicio = 1500;
    this._temporizadorExito = null;
  }

  establecerDificultad(modo){
    const tamanos = {
      facil: {columnas:15, filas:11},
      normal: {columnas:21, filas:15},
      dificil: {columnas:29, filas:21}
    };
    const s = tamanos[modo] || tamanos.normal;
    this.nuevoLaberinto(s.columnas,s.filas);
  }

  nuevoLaberinto(columnas,filas){
    if(this._temporizadorExito){ clearTimeout(this._temporizadorExito); this._temporizadorExito = null; }
    this.laberinto = new Laberinto(columnas,filas).generar();
    this.jugador = {x:this.laberinto.inicio.x,y:this.laberinto.inicio.y};
    this.queso = {x:this.laberinto.meta.x,y:this.laberinto.meta.y};
    this.pasos = 0;
    this.transcurrido = 0;
    this.tiempoInicio = ahora();
    this.estado = "jugar";
    this.pista = [];
    this.caminoAuto = [];
    this.indiceAuto = 0;
    this.actualizarEstadisticas();
    this.dibujar();
  }

  pausar(){
    if(this.estado === "jugar"){ this.estado = "pausa"; }
    else if(this.estado === "pausa"){ this.estado = "jugar"; }
  }

  ganar(){
    if(this.estado === "ganar") return;
    this.estado = "ganar";
    mostrarModalExito("¡Éxito!", "El ratón encontró el queso");
    if(this._temporizadorExito) clearTimeout(this._temporizadorExito);
    this._temporizadorExito = setTimeout(()=>{
      this.nivel++;
      this.nuevoLaberinto(this.laberinto.columnas, this.laberinto.filas);
      ocultarModalExito();
      this._temporizadorExito = null;
    }, this.retrasoReinicio);
  }

  formatoTiempo(ms){
    const s = Math.floor(ms/1000);
    const mm = String(Math.floor(s/60)).padStart(2,'0');
    const ss = String(s%60).padStart(2,'0');
    return `${mm}:${ss}`;
  }

  actualizar(dt){
    if(this.estado !== "jugar") return;
    this.transcurrido = ahora() - this.tiempoInicio;

    // Auto-move (A* o Búsqueda en Anchura)
    if(this.caminoAuto.length && ahora() - this.ultimoMovimientoAuto >= this.retrasoMovimientoAuto){
      const siguiente = this.caminoAuto[this.indiceAuto];
      if(siguiente){
        this.jugador.x = siguiente.x;
        this.jugador.y = siguiente.y;
        this.pasos++;
        this.ultimoMovimientoAuto = ahora();
        this.indiceAuto++;
        if(this.indiceAuto >= this.caminoAuto.length){
          this.caminoAuto = []; this.indiceAuto = 0;
        }
        this.actualizarEstadisticas();
        if(this.jugador.x === this.queso.x && this.jugador.y === this.queso.y){
          this.ganar();
        }
      }
      return;
    }

    // Movimiento manual
    const retraso = limitar(260 - this.velocidad * 40, 80, 260);
    if(ahora() - this.ultimoMovimiento >= retraso){
      const dir = this.direccionEntrada();
      if(dir){
        const celda = this.laberinto.celdas[this.laberinto.indice(this.jugador.x,this.jugador.y)];
        if(celda & DIRECCIONES[dir].bit){
          this.jugador.x += DIRECCIONES[dir].dx;
          this.jugador.y += DIRECCIONES[dir].dy;
          this.pasos++;
          this.ultimoMovimiento = ahora();
          this.actualizarEstadisticas();
          if(this.jugador.x === this.queso.x && this.jugador.y === this.queso.y){
            this.ganar();
          }
        }
      }
    }
  }

  direccionEntrada(){
    if(this.teclas.has("ArrowUp")||this.teclas.has("KeyW")) return "arriba";
    if(this.teclas.has("ArrowRight")||this.teclas.has("KeyD")) return "derecha";
    if(this.teclas.has("ArrowDown")||this.teclas.has("KeyS")) return "abajo";
    if(this.teclas.has("ArrowLeft")||this.teclas.has("KeyA")) return "izquierda";
    return null;
  }

  actualizarEstadisticas(){
    const elPasos = document.getElementById("statSteps");
    const elTiempo = document.getElementById("statTime");
    const elTamano = document.getElementById("statSize");
    const elNivel = document.getElementById("statLevel");
    if(elPasos) elPasos.textContent = String(this.pasos);
    if(elTiempo) elTiempo.textContent = this.formatoTiempo(this.transcurrido);
    if(elTamano && this.laberinto) elTamano.textContent = `${this.laberinto.columnas}×${this.laberinto.filas}`;
    if(elNivel) elNivel.textContent = String(this.nivel);
  }

  dibujar(){
    const ctx = this.ctx;
    const {width,height} = this.canvas;
    ctx.clearRect(0,0,width,height);
    if(!this.laberinto) return;

    const margen = 32;
    const areaW = width - margen*2, areaH = height - margen*2;
    this.tamanoCelda = Math.floor(Math.min(areaW/this.laberinto.columnas, areaH/this.laberinto.filas));
    const ox = Math.floor((width - this.tamanoCelda * this.laberinto.columnas)/2);
    const oy = Math.floor((height - this.tamanoCelda * this.laberinto.filas)/2);

    // fondo
    ctx.fillStyle = "#0b0f14";
    ctx.fillRect(0,0,width,height);

    // celdas y paredes
    ctx.lineWidth = Math.max(2, Math.floor(this.tamanoCelda*0.14));
    for(let y=0;y<this.laberinto.filas;y++){
      for(let x=0;x<this.laberinto.columnas;x++){
        const cx = ox + x*this.tamanoCelda, cy = oy + y*this.tamanoCelda;
        ctx.fillStyle = "#0f141b";
        ctx.fillRect(cx,cy,this.tamanoCelda,this.tamanoCelda);
        const celda = this.laberinto.celdas[this.laberinto.indice(x,y)];
        ctx.strokeStyle = "#22303d";
        ctx.beginPath();
        if(!(celda & DIRECCIONES.arriba.bit)){ ctx.moveTo(cx,cy); ctx.lineTo(cx+this.tamanoCelda,cy); }
        if(!(celda & DIRECCIONES.derecha.bit)){ ctx.moveTo(cx+this.tamanoCelda,cy); ctx.lineTo(cx+this.tamanoCelda,cy+this.tamanoCelda); }
        if(!(celda & DIRECCIONES.abajo.bit)){ ctx.moveTo(cx,cy+this.tamanoCelda); ctx.lineTo(cx+this.tamanoCelda,cy+this.tamanoCelda); }
        if(!(celda & DIRECCIONES.izquierda.bit)){ ctx.moveTo(cx,cy); ctx.lineTo(cx,cy+this.tamanoCelda); }
        ctx.stroke();
      }
    }

    // pista (si existe)
    if(this.pista.length > 1){
      ctx.strokeStyle = "rgba(88,166,255,0.35)";
      ctx.lineWidth = Math.max(2, Math.floor(this.tamanoCelda*0.12));
      ctx.beginPath();
      for(let i=0;i<this.pista.length;i++){
        const p = this.pista[i];
        const px = ox + p.x*this.tamanoCelda + this.tamanoCelda/2;
        const py = oy + p.y*this.tamanoCelda + this.tamanoCelda/2;
        if(i===0) ctx.moveTo(px,py); else ctx.lineTo(px,py);
      }
      ctx.stroke();
    }

    

    // queso
    {
      const cx = ox + this.queso.x*this.tamanoCelda, cy = oy + this.queso.y*this.tamanoCelda;
      const pad = Math.floor(this.tamanoCelda*0.05);
      if(this.imgQueso.complete) ctx.drawImage(this.imgQueso, cx+pad, cy+pad, this.tamanoCelda-pad*2, this.tamanoCelda-pad*2);
      else { ctx.fillStyle="#ffd166"; ctx.fillRect(cx+pad,cy+pad,this.tamanoCelda-pad*2,this.tamanoCelda-pad*2); }
    }

    // ratón
    {
      const px = ox + this.jugador.x*this.tamanoCelda, py = oy + this.jugador.y*this.tamanoCelda;
      const pad = Math.floor(this.tamanoCelda*0.05);
      if(this.imgRaton.complete) ctx.drawImage(this.imgRaton, px+pad, py+pad, this.tamanoCelda-pad*2, this.tamanoCelda-pad*2);
      else { ctx.fillStyle="#58a6ff"; ctx.beginPath(); ctx.arc(px+this.tamanoCelda/2, py+this.tamanoCelda/2, this.tamanoCelda*0.35, 0, Math.PI*2); ctx.fill(); }
    }
  }

  // -------------------------
  // A* búsqueda de ruta
  // -------------------------
  manhattan(x1,y1,x2,y2){ return Math.abs(x1-x2) + Math.abs(y1-y2); }

  vecinos(x,y){
    const celda = this.laberinto.celdas[this.laberinto.indice(x,y)];
    const res = [];
    for(const k of ORDEN){
      const d = DIRECCIONES[k];
      if(celda & d.bit){
        const nx = x + d.dx, ny = y + d.dy;
        if(this.laberinto.dentroDeLimites(nx,ny)) res.push({x:nx,y:ny});
      }
    }
    return res;
  }

  // A* retorna lista de celdas [{x,y} ...] o [] si fallo
  encontrarCaminoAStar(sx,sy,gx,gy){
    const cols = this.laberinto.columnas, rows = this.laberinto.filas;
    const openHeap = [];
    const openSet = new Uint8Array(cols*rows);
    const cameFrom = new Int32Array(cols*rows).fill(-1);
    const gScore = new Float64Array(cols*rows).fill(Infinity);
    const idx = (x,y)=> y*cols + x;

    function heapInsert(arr,node){
      let lo=0,hi=arr.length;
      while(lo<hi){
        const mid=(lo+hi)>>1;
        if(node.f < arr[mid].f) hi=mid; else lo=mid+1;
      }
      arr.splice(lo,0,node);
    }

    const startI = idx(sx,sy), goalI = idx(gx,gy);
    gScore[startI] = 0;
    const h0 = this.manhattan(sx,sy,gx,gy);
    heapInsert(openHeap, new NodoAStar(sx,sy,0,h0,null));
    openSet[startI] = 1;

    while(openHeap.length){
      const current = openHeap.shift();
      const ci = idx(current.x,current.y);
      openSet[ci] = 0;

      if(ci === goalI){
        const path = [];
        let curIdx = ci;
        while(curIdx !== -1){
          const cx = curIdx % cols, cy = Math.floor(curIdx / cols);
          path.push({x:cx,y:cy});
          curIdx = cameFrom[curIdx];
        }
        path.reverse();
        return path;
      }

      const neigh = this.vecinos(current.x,current.y);
      for(const nb of neigh){
        const ni = idx(nb.x,nb.y);
        const tentativeG = gScore[ci] + 1;
        if(tentativeG < gScore[ni]){
          cameFrom[ni] = ci;
          gScore[ni] = tentativeG;
          const h = this.manhattan(nb.x,nb.y,gx,gy);
          const node = new NodoAStar(nb.x,nb.y,tentativeG,h,null);
          if(!openSet[ni]){
            heapInsert(openHeap,node);
            openSet[ni]=1;
          } else {
            for(let i=0;i<openHeap.length;i++){
              if(openHeap[i].x===nb.x && openHeap[i].y===nb.y){ openHeap.splice(i,1); break; }
            }
            heapInsert(openHeap,node);
          }
        }
      }
    }

    return [];
  }

  ejecutarAStar(){
    if(!this.laberinto) return;
    const path = this.encontrarCaminoAStar(this.jugador.x,this.jugador.y,this.queso.x,this.queso.y);
    if(path.length <= 1){
      if(path.length === 1 && path[0].x===this.jugador.x && path[0].y===this.jugador.y) {
        this.ganar();
      } else {
        this.pista = this.laberinto.pista(this.jugador.x,this.jugador.y,8);
        setTimeout(()=> this.pista = [],1500);
      }
      return;
    }
    path.shift();
    this.caminoAuto = path;
    this.indiceAuto = 0;
    this.ultimoMovimientoAuto = 0;
  }

  // -------------------------
  // Búsqueda en Anchura
  // -------------------------
  encontrarCaminoBFS(sx, sy, gx, gy) {
    const cols = this.laberinto.columnas;
    const rows = this.laberinto.filas;
    const idx = (x, y) => y * cols + x;
    const startI = idx(sx, sy), goalI = idx(gx, gy);
    const q = [];
    const visitado = new Uint8Array(cols * rows);
    const prev = new Int32Array(cols * rows).fill(-1);

    q.push({x: sx, y: sy});
    visitado[startI] = 1;
    prev[startI] = -2;

    while (q.length) {
      const cur = q.shift();
      const ci = idx(cur.x, cur.y);
      if (ci === goalI) {
        const path = [];
        let curIdx = ci;
        while (curIdx !== -2) {
          const cx = curIdx % cols, cy = Math.floor(curIdx / cols);
          path.push({x: cx, y: cy});
          curIdx = prev[curIdx];
        }
        path.reverse();
        return path;
      }
      const cell = this.laberinto.celdas[ci];
      for (const k of ORDEN) {
        const d = DIRECCIONES[k];
        if (!(cell & d.bit)) continue;
        const nx = cur.x + d.dx, ny = cur.y + d.dy;
        if (!this.laberinto.dentroDeLimites(nx, ny)) continue;
        const ni = idx(nx, ny);
        if (visitado[ni]) continue;
        visitado[ni] = 1;
        prev[ni] = ci;
        q.push({x: nx, y: ny});
      }
    }

    return []; // sin camino
  }

  ejecutarBFS() {
    if (!this.laberinto) return;
    const path = this.encontrarCaminoBFS(this.jugador.x, this.jugador.y, this.queso.x, this.queso.y);
    if (path.length <= 1) {
      if (path.length === 1 && path[0].x === this.jugador.x && path[0].y === this.jugador.y) this.ganar();
      else { this.pista = this.laberinto.pista(this.jugador.x, this.jugador.y, 8); setTimeout(()=> this.pista = [], 1500); }
      return;
    }
    path.shift();
    this.caminoAuto = path;
    this.indiceAuto = 0;
    this.ultimoMovimientoAuto = 0;
  }
}

// -------------------------------
// Modal helpers
// -------------------------------
function mostrarModalExito(titulo, texto){
  const modal = document.getElementById("modalSuccess");
  if(!modal) return;
  const elTitulo = document.getElementById("modalTitle");
  const elTexto = document.getElementById("modalText");
  if(elTitulo) elTitulo.textContent = titulo;
  if(elTexto) elTexto.textContent = texto;
  modal.setAttribute("aria-hidden", "false");
}
function ocultarModalExito(){
  const modal = document.getElementById("modalSuccess");
  if(!modal) return;
  modal.setAttribute("aria-hidden", "true");
}

// -------------------------------
// Inicialización y eventos UI
// -------------------------------
const canvas = document.getElementById("game");
const juego = new Juego(canvas);

// main loop
let ultimo = ahora();
function bucle(){
  const t = ahora();
  const dt = t - ultimo;
  ultimo = t;
  juego.actualizar(dt);
  juego.dibujar();
  requestAnimationFrame(bucle);
}

// teclado
window.addEventListener("keydown",(e)=>{
  if(["ArrowUp","ArrowDown","ArrowLeft","ArrowRight","Space","Enter","KeyW","KeyA","KeyS","KeyD"].includes(e.code)) e.preventDefault();
  if(e.code === "Space"){ juego.pausar(); }
  else if(e.code === "Enter"){ juego.nivel = 1; if(juego.laberinto) juego.nuevoLaberinto(juego.laberinto.columnas, juego.laberinto.filas); }
  else juego.teclas.add(e.code);
});
window.addEventListener("keyup",(e)=> juego.teclas.delete(e.code));

// UI botones
const btnNuevo = document.getElementById("btnNew");
if(btnNuevo) btnNuevo.addEventListener("click", ()=> { juego.nivel++; if(juego.laberinto) juego.nuevoLaberinto(juego.laberinto.columnas, juego.laberinto.filas); });

const btnPausa = document.getElementById("btnPause");
if(btnPausa) btnPausa.addEventListener("click", ()=> juego.pausar());

const btnReset = document.getElementById("btnReset");
if(btnReset) btnReset.addEventListener("click", ()=> { juego.nivel = 1; if(juego.laberinto) juego.nuevoLaberinto(juego.laberinto.columnas, juego.laberinto.filas); });

const selDificultad = document.getElementById("selDifficulty");
if(selDificultad) selDificultad.addEventListener("change",(e)=> { juego.nivel = 1; juego.establecerDificultad(e.target.value); });

const btnPista = document.getElementById("btnHint");
if(btnPista) btnPista.addEventListener("click", ()=> { juego.pista = juego.laberinto.pista(juego.jugador.x, juego.jugador.y, 8); setTimeout(()=> juego.pista = [],2000); });

const btnAstar = document.getElementById("btnAstar");
if(btnAstar) btnAstar.addEventListener("click", ()=> juego.ejecutarAStar());

const btnBfs = document.getElementById("btnBfs");
if(btnBfs) btnBfs.addEventListener("click", ()=> juego.ejecutarBFS());

// D-pad táctil
document.querySelectorAll(".dpad button").forEach(btn=>{
  const dir = btn.dataset.dir;
  const codeMap = { arriba: "ArrowUp", derecha: "ArrowRight", abajo: "ArrowDown", izquierda: "ArrowLeft" };
  btn.addEventListener("touchstart",(e)=>{ e.preventDefault(); juego.teclas.add(codeMap[dir]); },{passive:false});
  btn.addEventListener("touchend",(e)=>{ e.preventDefault(); juego.teclas.delete(codeMap[dir]); },{passive:false});
});

// arranque
juego.establecerDificultad("normal");
bucle();

// canvas responsivo
function ajustarCanvas(){
  const wrap = document.querySelector(".canvas-wrap");
  if(!wrap) return;
  const rect = wrap.getBoundingClientRect();
  const targetW = rect.width - 2;
  const targetH = Math.min(rect.height - 2, targetW * 0.75);
  canvas.width = Math.floor(targetW);
  canvas.height = Math.floor(targetH);
  juego.dibujar();
}
window.addEventListener("resize", ajustarCanvas);
ajustarCanvas();
