/* Asistente con IA: botón flotante + panel de chat.
   Se activa solo si base.html incluye <div id="asistente" data-url data-csrf data-nombre>.
   Habla con POST /api/asistente  ->  { mensajes: [{rol, texto}] }  ->  { respuesta } | { error } */
(function () {
  'use strict';
  const raiz = document.getElementById('asistente');
  if (!raiz) return;

  const URL = raiz.dataset.url;
  const CSRF = raiz.dataset.csrf;
  const NOMBRE = raiz.dataset.nombre || 'la barbería';
  const CLAVE = 'asistente_chat';
  const MAX_GUARDADOS = 30;
  const SUGERENCIAS = [
    '¿Qué servicios tienen y cuánto cuestan?',
    '¿Cómo agendo una hora?',
    '¿Cuándo queda confirmada mi hora?'
  ];
  const SALUDO = '¡Hola! Soy el asistente IA de ' + NOMBRE +
    '. Te ayudo con servicios, precios, horarios y cómo reservar. ¿En qué te ayudo?';

  let historial = cargar();
  let ocupado = false;
  let errorTxt = '';

  /* ---------- almacenamiento (sessionStorage puede fallar: siempre con try/catch) ---------- */
  function cargar() {
    try {
      const v = JSON.parse(sessionStorage.getItem(CLAVE) || '[]');
      return Array.isArray(v) ? v.filter(m => m && (m.rol === 'user' || m.rol === 'assistant') && typeof m.texto === 'string') : [];
    } catch (e) { return []; }
  }
  function guardar() {
    try { sessionStorage.setItem(CLAVE, JSON.stringify(historial.slice(-MAX_GUARDADOS))); } catch (e) { /* sin almacenamiento */ }
  }

  /* ---------- DOM ---------- */
  function el(tag, clase, texto) {
    const n = document.createElement(tag);
    if (clase) n.className = clase;
    if (texto !== undefined) n.textContent = texto;
    return n;
  }

  const fab = el('button', 'asistente-fab');
  fab.type = 'button';
  fab.setAttribute('aria-expanded', 'false');
  fab.setAttribute('aria-controls', 'asistentePanel');
  fab.append(el('span', 'asistente-fab-icon', '💬'), el('span', 'asistente-fab-txt', 'Asistente IA'));

  const panel = el('section', 'asistente-panel');
  panel.id = 'asistentePanel';
  panel.hidden = true;
  panel.setAttribute('role', 'dialog');
  panel.setAttribute('aria-label', 'Asistente IA');

  const cab = el('header', 'asistente-head');
  const titulo = el('div', 'asistente-title');
  titulo.append(el('strong', '', 'Asistente IA'), el('span', '', 'Respuestas con IA · puede equivocarse'));
  const btnNuevo = el('button', 'asistente-icon-btn', '↺');
  btnNuevo.type = 'button';
  btnNuevo.title = 'Nueva conversación';
  btnNuevo.setAttribute('aria-label', 'Nueva conversación');
  const btnCerrar = el('button', 'asistente-icon-btn', '✕');
  btnCerrar.type = 'button';
  btnCerrar.title = 'Cerrar';
  btnCerrar.setAttribute('aria-label', 'Cerrar asistente');
  cab.append(titulo, btnNuevo, btnCerrar);

  const msgs = el('div', 'asistente-msgs');
  msgs.setAttribute('role', 'log');
  msgs.setAttribute('aria-live', 'polite');

  const form = el('form', 'asistente-form');
  const input = el('input', 'form-control');
  input.type = 'text';
  input.maxLength = 500;
  input.placeholder = 'Escribe tu pregunta...';
  input.autocomplete = 'off';
  input.setAttribute('aria-label', 'Tu pregunta');
  const btnEnviar = el('button', 'btn btn-primary btn-sm', 'Enviar');
  btnEnviar.type = 'submit';
  form.append(input, btnEnviar);

  panel.append(cab, msgs, form);
  raiz.replaceWith(fab, panel);

  /* ---------- pintar ---------- */
  function burbuja(rol, texto) {
    return el('div', 'asistente-msg ' + rol, texto);
  }

  function pintar() {
    msgs.textContent = '';
    msgs.append(burbuja('bot', SALUDO));
    historial.forEach(m => msgs.append(burbuja(m.rol === 'user' ? 'user' : 'bot', m.texto)));

    if (!historial.length && !ocupado) {
      const chips = el('div', 'asistente-chips');
      SUGERENCIAS.forEach(s => {
        const b = el('button', 'asistente-chip', s);
        b.type = 'button';
        b.addEventListener('click', () => enviar(s));
        chips.append(b);
      });
      msgs.append(chips);
    }
    if (ocupado) {
      const t = el('div', 'asistente-msg bot asistente-typing');
      t.setAttribute('aria-label', 'Escribiendo');
      t.append(el('span'), el('span'), el('span'));
      msgs.append(t);
    }
    if (errorTxt) msgs.append(burbuja('error', errorTxt));
    msgs.scrollTop = msgs.scrollHeight;
    btnEnviar.disabled = ocupado;
  }

  /* ---------- enviar ---------- */
  async function enviar(texto) {
    texto = (texto || '').trim();
    if (!texto || ocupado) return;
    errorTxt = '';
    historial.push({ rol: 'user', texto: texto });
    ocupado = true;
    input.value = '';
    pintar();
    try {
      const res = await fetch(URL, {
        method: 'POST',
        headers: { 'Content-Type': 'application/json', 'X-CSRF-Token': CSRF },
        body: JSON.stringify({ mensajes: historial.slice(-12) })
      });
      let data = {};
      try { data = await res.json(); } catch (e) { /* respuesta sin JSON */ }
      if (!res.ok || !data.respuesta) {
        // 400 sin JSON = el token de seguridad de la página venció (formulario expirado)
        throw new Error(data.error || (res.status === 400
          ? 'Recarga la página e inténtalo de nuevo.' : 'No pude responder ahora. Intenta de nuevo.'));
      }
      historial.push({ rol: 'assistant', texto: data.respuesta });
    } catch (e) {
      historial.pop();            // la pregunta que falló no queda en el historial...
      input.value = texto;        // ...y vuelve al cuadro para reenviarla
      errorTxt = e.message || 'No pude responder ahora. Intenta de nuevo.';
    } finally {
      ocupado = false;
      guardar();
      pintar();
      input.focus();
    }
  }

  /* ---------- eventos ---------- */
  function abrir(v) {
    panel.hidden = !v;
    fab.setAttribute('aria-expanded', String(v));
    fab.classList.toggle('is-open', v);
    if (v) { pintar(); input.focus(); } else { fab.focus(); }
  }
  fab.addEventListener('click', () => abrir(panel.hidden));
  btnCerrar.addEventListener('click', () => abrir(false));
  btnNuevo.addEventListener('click', () => {
    if (ocupado) return;
    historial = []; errorTxt = ''; guardar(); pintar(); input.focus();
  });
  form.addEventListener('submit', e => { e.preventDefault(); enviar(input.value); });
  document.addEventListener('keydown', e => { if (e.key === 'Escape' && !panel.hidden) abrir(false); });
})();
