/* CorkBoard front end (Direction A foundation).
 * Static site: vanilla JS, hash router, no framework, no CDN. Page text is always set with textContent.
 *
 * Layout of this file (each numbered block is a small module: an IIFE that returns its public surface):
 *   0  CONFIG    constants shared by every module
 *   1  UTIL      DOM builder h(), storage, date/time/text helpers, base64url
 *   2  FIELDS    the field catalog from the manifest: labels, choice values, value text
 *   3  FORMS     cart field key -> request-form column, and how a value is written for the form
 *   4  DATA      manifest + term loader, indexes, term status
 *   5  CART      one cart per term (localStorage), undo stack, limits, describe()
 *   6  WIRE      CORKBOARD-DATA v2 encoder/decoder, readable list, mailto, web-app address check
 *   6b TRANSPORT Transport.send: the one function that sends (a form POST to our Apps Script web app); the email fallback
 *   7  PURE      carried-over pure helpers: ICS export, free-room search
 *   8  UI        cork components: icons, logo, notes, tape, pins, buttons, dialogs
 *   9  SHELL     header nav, term picker, live region, page mount
 *  10  ROUTER    hash routes and the board registry (Boards.register)
 *  11  BOARDS    one block per board; home, the search page (11b SEARCH, with detail, edit, add and remove), checkout (11g), offer a course (11h) and the Master schedule (11i) are built, the rest are placeholder stubs
 *  12  CORK      the public window.Cork namespace and boot
 */
(function () {
  'use strict';

  /* ======================================================================= 0  CONFIG */
  var VERSION = '2.0.0-foundation';
  /* The caps match intake (corkboard/intake.py): 60 lines per send, 25 lines per course, 60 tickets (one per course or offer) per send, 120 expanded
   * cancel items per send, 20 distinct whole-course / whole-kind removal scopes, and 25 work items per ticket (see ticketCounts). FETCH_MS is the deadline for one data request. */
  var LIMITS = { MAX_LINES: 60, MAX_PER_COURSE: 25, MAX_ITEMS_PER_TICKET: 25, MAX_TICKETS: 60, MAX_CANCELS: 120, MAX_SCOPES: 20, MAX_CART_ITEMS: 400, UNDO: 15, MAILTO_MAX: 1900, MAX_VALUE: 1000, FETCH_MS: 15000 };
  var DATA_PREFIX = 'CORKBOARD-DATA v2 ';
  var KEYS = { term: 'cork2.term', mode: 'cork2.mode', cart: 'cork2.cart.', attempt: 'cork2.attempt.', ledger: 'cork2.sent.' };
  /* cart kind -> the "k" kind hint intake already understands (modify | cancel | new_section | new_offering) */
  var WIRE_KIND = { edit: 'modify', add: 'new_section', remove: 'cancel', offer: 'new_offering' };
  var KIND_LABEL = { edit: 'Edit', add: 'Add a section', remove: 'Remove', offer: 'Offer a course' };
  var SEARCH_MODES = ['edit', 'add', 'remove'];
  var CANCEL_ACK = 'I understand this cancellation cannot be undone and this section will not automatically appear on future semesters\' schedules';
  var DAYS = [['M', 'Mon', 'Monday'], ['T', 'Tue', 'Tuesday'], ['W', 'Wed', 'Wednesday'], ['R', 'Thu', 'Thursday'], ['F', 'Fri', 'Friday'], ['S', 'Sat', 'Saturday'], ['U', 'Sun', 'Sunday']];
  var MONTHS = ['Jan', 'Feb', 'Mar', 'Apr', 'May', 'Jun', 'Jul', 'Aug', 'Sep', 'Oct', 'Nov', 'Dec'];
  var BRAND = 'CorkBoard';
  /* "No set meeting time" has no days to tick: it is the one days value that is not a list of day letters */
  var NO_MEET = 'none', NO_MEET_TEXT = 'No set meeting time (online / arranged)';

  /* ======================================================================= 1  UTIL */
  var Util = (function () {
    var mem = {};
    var store = {
      /* localStorage is the truth (another tab may have changed or removed a key). The in-memory copy is only a fallback for a browser that
       * refuses to store (private mode): a key lands in it only when its write failed. */
      get: function (k) { try { var v = window.localStorage.getItem(k); return v === null ? (mem[k] === undefined ? null : mem[k]) : v; } catch (e) { return mem[k] === undefined ? null : mem[k]; } },
      set: function (k, v) { try { window.localStorage.setItem(k, v); delete mem[k]; } catch (e) { mem[k] = v; } },
      del: function (k) { delete mem[k]; try { window.localStorage.removeItem(k); } catch (e) { /* ignore */ } }
    };
    var idn = 0;
    function uid(p) { idn += 1; return (p || 'id') + '-' + Date.now().toString(36) + '-' + idn + Math.floor(Math.random() * 1296).toString(36); }
    function norm(s) { return String(s == null ? '' : s).toLowerCase().replace(/[^a-z0-9]/g, ''); }
    /* one RFC 4122 version-4 id (the submission id); randomUUID needs a secure context, so fall back to getRandomValues */
    function uuid() {
      var c = window.crypto;
      if (c && typeof c.randomUUID === 'function') { return c.randomUUID(); }
      var b = new Uint8Array(16), i, hex = '';
      if (c && typeof c.getRandomValues === 'function') { c.getRandomValues(b); } else { for (i = 0; i < 16; i++) { b[i] = Math.floor(Math.random() * 256); } }
      b[6] = (b[6] & 15) | 64; b[8] = (b[8] & 63) | 128;
      for (i = 0; i < 16; i++) { hex += (b[i] < 16 ? '0' : '') + b[i].toString(16); }
      return hex.slice(0, 8) + '-' + hex.slice(8, 12) + '-' + hex.slice(12, 16) + '-' + hex.slice(16, 20) + '-' + hex.slice(20);
    }
    function pad2(n) { return (n < 10 ? '0' : '') + n; }
    function trunc(s, n) { s = String(s == null ? '' : s); return s.length > n ? s.slice(0, n - 1) + '…' : s; }
    function toMin(t) { var m = /^(\d{1,2}):(\d{2})/.exec(t || ''); return m ? (+m[1]) * 60 + (+m[2]) : null; }
    function fmtTime(t) {
      var n = typeof t === 'number' ? t : toMin(t);
      if (n === null) { return ''; }
      var hh = Math.floor(n / 60), mm = n % 60, ap = hh >= 12 ? 'PM' : 'AM';
      hh = hh % 12; if (hh === 0) { hh = 12; }
      return hh + ':' + pad2(mm) + ' ' + ap;
    }
    function parseDate(s) { var m = /^(\d{4})-(\d{2})-(\d{2})/.exec(s || ''); return m ? new Date(+m[1], +m[2] - 1, +m[3]) : null; }
    function fmtDate(s, withYear) { var d = parseDate(s); return d ? MONTHS[d.getMonth()] + ' ' + d.getDate() + (withYear ? ', ' + d.getFullYear() : '') : String(s || ''); }
    function todayIso() { var d = new Date(); return d.getFullYear() + '-' + pad2(d.getMonth() + 1) + '-' + pad2(d.getDate()); }
    function dayList(days) { return String(days || '').toUpperCase().replace(/TH/g, 'R').split('').filter(function (c) { return 'MTWRFSU'.indexOf(c) >= 0; }); }
    function dayInfo(code) { for (var i = 0; i < DAYS.length; i++) { if (DAYS[i][0] === code) { return DAYS[i]; } } return null; }
    function daysText(days, long) { return dayList(days).map(function (c) { var i = dayInfo(c); return long ? i[2] : i[1]; }).join(long ? ', ' : ' ') ; }
    function plural(n, one, many) { return n + ' ' + (n === 1 ? one : (many || one + 's')); }
    /* ---- DOM builder: h('div', {class: 'x', text: 'hi', onclick: fn, 'aria-label': 'y'}, [children]) ---- */
    function append(el, kids) {
      if (kids === null || kids === undefined || kids === false) { return el; }
      if (!Array.isArray(kids)) { kids = [kids]; }
      kids.forEach(function (k) {
        if (k === null || k === undefined || k === false) { return; }
        if (Array.isArray(k)) { append(el, k); } else { el.appendChild(k.nodeType ? k : document.createTextNode(String(k))); }
      });
      return el;
    }
    function h(tag, attrs, kids) {
      var el = document.createElement(tag);
      if (attrs) {
        Object.keys(attrs).forEach(function (k) {
          var v = attrs[k];
          if (v === null || v === undefined || v === false) { return; }
          if (k === 'class') { el.className = v; }
          else if (k === 'text') { el.textContent = v; }
          else if (k === 'value') { el.value = v; }
          else if (k.slice(0, 2) === 'on' && typeof v === 'function') { el.addEventListener(k.slice(2), v); }
          else { el.setAttribute(k, v === true ? '' : String(v)); }
        });
      }
      return append(el, kids);
    }
    var SVGNS = 'http://www.w3.org/2000/svg';
    function s(tag, attrs, kids) {
      var el = document.createElementNS(SVGNS, tag);
      if (attrs) { Object.keys(attrs).forEach(function (k) { el.setAttribute(k, String(attrs[k])); }); }
      return append(el, kids);
    }
    function clear(el) { while (el.firstChild) { el.removeChild(el.firstChild); } return el; }
    /* ---- base64url over bytes (unpadded), chunked so long inputs do not overflow the call stack ---- */
    function bytesToB64url(bytes) {
      var bin = '';
      for (var i = 0; i < bytes.length; i += 8192) { bin += String.fromCharCode.apply(null, bytes.subarray(i, i + 8192)); }
      return btoa(bin).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
    }
    function b64urlToBytes(str) {
      var b = String(str).replace(/-/g, '+').replace(/_/g, '/');
      while (b.length % 4) { b += '='; }
      var bin = atob(b), out = new Uint8Array(bin.length);
      for (var i = 0; i < bin.length; i++) { out[i] = bin.charCodeAt(i); }
      return out;
    }
    return { store: store, uid: uid, uuid: uuid, norm: norm, pad2: pad2, trunc: trunc, toMin: toMin, fmtTime: fmtTime, parseDate: parseDate, fmtDate: fmtDate,
      todayIso: todayIso, dayList: dayList, dayInfo: dayInfo, daysText: daysText, plural: plural, h: h, s: s, append: append, clear: clear,
      bytesToB64url: bytesToB64url, b64urlToBytes: b64urlToBytes };
  })();
  var h = Util.h;

  /* ======================================================================= 2  FIELDS */
  /* The catalog arrives in manifest.fields[]: {key, label, group, explain, kind, values[{code,label,explain,form?}], public, requestable}. */
  var Fields = (function () {
    var list = [], by = {};
    var GROUPS = [
      { id: 'simple', label: 'The basics' }, { id: 'enrollment', label: 'Enrollment' }, { id: 'meeting', label: 'Dates and room request' },
      { id: 'basic', label: 'Basic data' }, { id: 'grading', label: 'Grading' }, { id: 'notes', label: 'Notes' }, { id: 'structure', label: 'How the class is built' }
    ];
    /* cart-only keys that are not catalog fields (they feed request-form columns) */
    var PSEUDO = { instructor_action: 'Instructor change', description: 'Course description', justification: 'Why it is needed', reason: 'Reason', ack: 'Acknowledgement', course_name: 'Course name' };
    function init(fields) {
      list = (fields || []).filter(function (f) { return f && f.key; }).map(function (f) {
        /* the catalog says a registrar note "is never shown here", which reads as if a note could not be asked for; what is true is that the note already on file is not shown */
        if (f.key === 'notes_to_registrar' && typeof f.explain === 'string' && /It is never shown here, but you can/.test(f.explain)) {
          return Object.assign({}, f, { explain: f.explain.replace('It is never shown here, but you can', 'Existing notes are not shown here, but you can') });
        }
        return f;
      });
      by = {};
      list.forEach(function (f) { by[f.key] = f; });
    }
    function get(key) { return by[key] || null; }
    function label(key) { return by[key] ? by[key].label : (PSEUDO[key] || key); }
    function choice(key, code) {
      var f = by[key];
      if (!f || !f.values) { return null; }
      for (var i = 0; i < f.values.length; i++) { if (f.values[i].code === code || String(f.values[i].code) === String(code)) { return f.values[i]; } }
      return null;
    }
    function isNoMeet(v) { return String(v) === NO_MEET; }
    function daysFull(v) { return isNoMeet(v) ? NO_MEET_TEXT : Util.dayList(v).map(function (c) { return Util.dayInfo(c)[2]; }).join(', '); }
    /* What a person reads for a stored value. null / '' -> "Not recorded". */
    function valueText(key, v) {
      if (v === null || v === undefined || v === '' || (Array.isArray(v) && !v.length)) { return 'Not recorded'; }
      var f = by[key];
      if (Array.isArray(v)) { return v.join(', '); }
      if (!f) { return String(v); }
      if (f.values && f.values.length) { var c = choice(key, v); return c ? c.label : String(v); }
      if (f.kind === 'days') { return isNoMeet(v) ? NO_MEET_TEXT : (Util.daysText(v) || String(v)); }
      if (f.kind === 'time') { return Util.fmtTime(v) || String(v); }
      if (f.kind === 'date') { return Util.fmtDate(v, true); }
      return String(v);
    }
    function inGroup(id, opts) {
      return list.filter(function (f) { return f.group === id && (!opts || ((!opts.requestable || f.requestable) && (!opts.visible || f.public))); });
    }
    return { init: init, all: function () { return list.slice(); }, get: get, label: label, choice: choice, valueText: valueText, daysFull: daysFull, isNoMeet: isNoMeet,
      groups: GROUPS, inGroup: inGroup, requestable: function () { return list.filter(function (f) { return f.requestable; }); },
      publicFields: function () { return list.filter(function (f) { return f.public; }); } };
  })();

  /* ======================================================================= 3  FORMS */
  /* Cart items hold {fieldKey: value} using catalog keys. At send time each key becomes an existing request-form column
   * (the manifest does not publish columns, so the map lives here) or "sis:<key>" when the form has no column for it. */
  var Forms = (function () {
    var COLS = {
      edit: { days: '[M] New meeting days', start_time: '[M] New start time', end_time: '[M] New end time', room: '[M] REQUESTED NEW ROOM',
        cap: '[M] New enrollment cap', consent: '[M] Consent: who must approve enrollment?', instruction_mode: '[M] New instruction mode',
        class_status: '[M] New class status', notes: '[M] New class notes', instructor: '[M] Instructor name', instructor_role: '[M] Instructor role',
        instructor_action: '[M] Instructor change action' },
      add: { days: '[E] Proposed meeting days', start_time: '[E] Proposed start time', end_time: '[E] Proposed end time',
        room: '[E] Requested room preference (optional)', cap: '[E] Proposed enrollment cap', instruction_mode: '[E] Instruction mode',
        instructor: '[E] Instructor name', instructor_role: '[E] Instructor role', component: '[E] Component type',
        topic: '[E] Topic title (if a special-topics course)', justification: '[E] Justification (optional)', course_name: '[E] Course name' },
      offer: { days: '[N] Proposed meeting days', start_time: '[N] Proposed start time', end_time: '[N] Proposed end time',
        room: '[N] Requested room preference (optional)', cap: '[N] Proposed enrollment cap', instruction_mode: '[N] Instruction mode',
        instructor: '[N] Instructor name', instructor_role: '[N] Instructor role', component: '[N] Component type', credits: '[N] Credit hours',
        description: '[N] Course or topic description', justification: '[N] Justification', course_name: '[N] Course name' },
      remove: { reason: '[C] Reason for cancelling', ack: '[C] Acknowledgement' }
    };
    var ANCHOR = { edit: '[M] Course abbreviation', add: '[E] Course abbreviation', offer: '[N] Course abbreviation', remove: '[C] Course abbreviation' };
    var OTHER = '[M] Other change (describe)';
    function column(kind, key) { return (COLS[kind] && COLS[kind][key]) || null; }
    function isColumn(kind, col) { var c = COLS[kind] || {}; return Object.keys(c).some(function (k) { return c[k] === col; }); }
    /* the text the request form takes for a value */
    function formValue(key, v) {
      var f = Fields.get(key);
      if (key === 'ack') { return CANCEL_ACK; }
      if (key === 'days' || (f && f.kind === 'days')) { return Fields.daysFull(v); }
      if (key === 'start_time' || key === 'end_time' || (f && f.kind === 'time')) { return Util.fmtTime(v) || String(v); }
      if (f && f.kind === 'choice') { var c = Fields.choice(key, v); return c ? (c.form || c.code) : String(v); }
      return String(v);
    }
    /* the stored value for a "sis:" key: the catalog code, never a label */
    function rawValue(v) { return typeof v === 'number' ? v : String(v); }
    function toColumns(kind, map) {
      var out = {};
      Object.keys(map || {}).forEach(function (k) {
        var v = map[k];
        if (v === null || v === undefined || v === '') { return; }
        var col = column(kind, k);
        if (col) { out[col] = formValue(k, v); } else { out['sis:' + k] = rawValue(v); }
      });
      return out;
    }
    return { COLS: COLS, ANCHOR: ANCHOR, OTHER: OTHER, column: column, isColumn: isColumn, formValue: formValue, toColumns: toColumns };
  })();

  /* ======================================================================= 4  DATA */
  var Data = (function () {
    var manifest = null, termCache = {}, termPromise = {};
    /* One request with a deadline that covers the whole response, body included (a stalled transfer must not leave the board loading for
     * ever). A dropped connection or a timeout is retried once; the second failure is an error the page shows with a Try again button. */
    function fetchJson(url, retried, ms) {
      var ctl = typeof AbortController === 'function' ? new AbortController() : null, timer = null;
      var deadline = new Promise(function (resolve, reject) {
        timer = window.setTimeout(function () { if (ctl) { ctl.abort(); } reject(new Error('timeout')); }, ms || LIMITS.FETCH_MS);
      });
      var work = fetch(url, ctl ? { cache: 'no-cache', signal: ctl.signal } : { cache: 'no-cache' }).then(function (r) {
        if (!r.ok) { var e = new Error('Could not load ' + url + ' (' + r.status + ')'); e.final = true; throw e; }
        return r.json();
      });
      return Promise.race([work, deadline]).then(function (v) { window.clearTimeout(timer); return v; }, function (err) {
        window.clearTimeout(timer);
        if (err && err.final) { throw err; }
        if (retried) { throw new Error('Could not load ' + url + '. The connection is slow or was dropped. Check your connection and try again.'); }
        return fetchJson(url, true, ms);
      });
    }
    function normTerm(t) {
      var status = t.status || (t.state === 'open' ? 'open' : 'view');
      var file = t.file || ('data/term-' + t.code + '.json');
      if (file.indexOf('data/') !== 0) { file = 'data/' + file; }
      return { code: t.code, label: t.label || t.code, status: status === 'open' ? 'open' : 'view', requests_close: t.requests_close || null, file: file };
    }
    function loadManifest() {
      if (manifest) { return Promise.resolve(manifest); }
      return fetchJson('data/manifest.json').then(function (m) {
        if (!m || !Array.isArray(m.terms) || !m.terms.length) { throw new Error('The board data has no terms.'); }
        manifest = {
          generated_at: m.generated_at || '', contact_email: m.contact_email || '', form: m.form || {},
          terms: m.terms.map(normTerm), fields: m.fields || [], catalog: m.catalog || [], instructors: m.instructors || [],
          model_terms: m.model_terms || [], key_dates: m.key_dates || [], rooms: m.rooms || []
        };
        Fields.init(manifest.fields);
        return manifest;
      });
    }
    function indexTerm(t) {
      t.classes = (t.classes || []).map(function (c) {
        c.sis = c.sis || {};
        c.meetings = c.meetings || [];
        c.instructors = c.instructors || [];
        c.combined_with = c.combined_with || [];
        return c;
      });
      t.byNbr = {}; t.byCourse = {}; t.byGroup = {};
      t.classes.forEach(function (c) {
        t.byNbr[String(c.class_nbr)] = c;
        (t.byCourse[c.course] = t.byCourse[c.course] || []).push(c);
        if (c.group) { (t.byGroup[c.group] = t.byGroup[c.group] || []).push(c); }
      });
      return t;
    }
    function loadTerm(code) {
      if (termCache[code]) { return Promise.resolve(termCache[code]); }
      var info = termInfo(code);
      if (!info) { return Promise.reject(new Error('Unknown term ' + code)); }
      if (!termPromise[code]) {
        termPromise[code] = fetchJson(info.file).then(function (t) { termCache[code] = indexTerm(t); return termCache[code]; })
          .catch(function (e) { delete termPromise[code]; throw e; });
      }
      return termPromise[code];
    }
    function termInfo(code) { var ts = manifest ? manifest.terms : []; for (var i = 0; i < ts.length; i++) { if (ts[i].code === code) { return ts[i]; } } return null; }
    function isOpen(code) { var t = termInfo(code); return !!t && t.status === 'open'; }
    function defaultTerm() {
      var ts = manifest.terms, i;
      for (i = 0; i < ts.length; i++) { if (ts[i].status === 'open') { return ts[i].code; } }
      return ts[0].code;
    }
    function keyDates(code, re) {
      return manifest.key_dates.filter(function (d) { return (!code || d.term === code) && (!re || re.test(d.label)); });
    }
    function classOf(code, nbr) { var t = termCache[code]; return t ? (t.byNbr[String(nbr)] || null) : null; }
    return { fetchJson: fetchJson, loadManifest: loadManifest, loadTerm: loadTerm, manifest: function () { return manifest; }, term: function (c) { return termCache[c] || null; },
      terms: function () { return manifest ? manifest.terms.slice() : []; }, termInfo: termInfo, isOpen: isOpen, defaultTerm: defaultTerm,
      keyDates: keyDates, classOf: classOf, catalog: function () { return manifest ? manifest.catalog : []; },
      instructors: function () { return manifest ? manifest.instructors : []; }, rooms: function () { return manifest ? manifest.rooms : []; },
      modelTerms: function () { return manifest ? manifest.model_terms : []; }, contactEmail: function () { return manifest ? manifest.contact_email : ''; } };
  })();

  /* ---- tiny event bus + app state (shared by Cart, Shell, Router). Events: 'term', 'cart', 'route', 'mode' ---- */
  var Bus = (function () {
    var subs = {};
    return {
      on: function (ev, fn) { (subs[ev] = subs[ev] || []).push(fn); return function () { subs[ev] = (subs[ev] || []).filter(function (f) { return f !== fn; }); }; },
      emit: function (ev, detail) { (subs[ev] || []).slice().forEach(function (fn) { try { fn(detail); } catch (e) { if (window.console) { window.console.warn('Cork handler failed', e); } } }); }
    };
  })();
  var State = { term: null, mode: 'edit' };

  /* ======================================================================= 5  CART */
  /* One cart per term. An item (cart line):
   *   { id, kind: edit|add|remove|offer, term, course, title, section, class_nbr,
   *     fields: {<catalog key>: new value}, was: {<catalog key>: value shown in SIS}, model: {n, t, s} | null (add/offer: the section the new one copies; s is its section number, for reading),
   *     scope: 'section'|'kind:LAB'|'course' | null (remove), enrolled: number | null, targets: [{class_nbr, section, enrolled}] | null,
   *     note: per-line note to BigBoard, as_of: ISO date of the SIS data the person saw, added: ms }
   * A remove line with targets expands to one wire item per target. Limits are counted the way intake counts them (see checkWire): a course's removals of one scope are one line.
   * Every mutation is refused for a view-only term, here, not just in the UI. */
  var Cart = (function () {
    /* term -> {raw, rec}: the parsed record is reused only while localStorage still holds the same text, so every read and every mutation
     * starts from what is stored now (another tab may have written since). */
    var memo = {};
    var SID_RE = /^[A-Za-z0-9-]{8,64}$/;
    function blank() { return { v: 1, sid: '', items: [], undo: [], meta: { urgent: false, why: '', msg: '' }, sent: null }; }
    function key(term) { return KEYS.cart + term; }
    function text(v, n) { return String(v === null || v === undefined ? '' : v).trim().slice(0, n || LIMITS.MAX_VALUE); }
    function scalars(o) {
      var out = {};
      if (!o || typeof o !== 'object') { return out; }
      Object.keys(o).forEach(function (k) {
        var v = o[k];
        if (v === true) { v = 'yes'; } else if (v === false) { v = 'no'; }
        if (typeof v === 'number' && isFinite(v)) { out[k] = v; }
        else if (typeof v === 'string' && v.trim() !== '') { out[k] = v.trim().slice(0, LIMITS.MAX_VALUE); }
      });
      return out;
    }
    function cleanItem(it) {
      if (!it || typeof it !== 'object' || !WIRE_KIND[it.kind]) { return null; }
      var out = { id: text(it.id, 60) || Util.uid('c'), kind: it.kind, term: text(it.term, 12), course: text(it.course, 24), title: text(it.title, 120),
        section: text(it.section, 8), class_nbr: text(it.class_nbr, 8), fields: scalars(it.fields), was: scalars(it.was), model: null, scope: null,
        enrolled: null, targets: null, note: text(it.note), as_of: text(it.as_of, 10), added: Number(it.added) || 0 };
      /* model.s (the model's section number) is for reading only; the wire m is always exactly {n, t} */
      if (it.model && it.model.n) { out.model = { n: text(it.model.n, 8), t: text(it.model.t, 12), s: text(it.model.s, 8) }; }
      if (typeof it.scope === 'string' && /^(section|course|kind:[A-Z]{2,4})$/.test(it.scope)) { out.scope = it.scope; }
      if (typeof it.enrolled === 'number' && isFinite(it.enrolled) && it.enrolled >= 0) { out.enrolled = Math.floor(it.enrolled); }
      if (Array.isArray(it.targets)) {
        out.targets = it.targets.map(function (t) {
          return { class_nbr: text(t && t.class_nbr, 8), section: text(t && t.section, 8), enrolled: t && typeof t.enrolled === 'number' && t.enrolled >= 0 ? Math.floor(t.enrolled) : null };
        }).filter(function (t) { return /^\d{4,6}$/.test(t.class_nbr); });
        if (!out.targets.length) { out.targets = null; }
      }
      return out;
    }
    function cleanMeta(m) { return { urgent: !!(m && m.urgent), why: text(m && m.why), msg: text(m && m.msg) }; }
    /* what is kept once a cart has been sent: the submission id, when, how many lines and courses, how it went (web app or email), who sent it and the time-sensitive note */
    function cleanSent(s) {
      if (!s || typeof s !== 'object') { return null; }
      var at = text(s.at, 32), id = typeof s.sid === 'string' && SID_RE.test(s.sid) ? s.sid : '';
      if (!at || !id) { return null; }
      return { at: at, sid: id, lines: Math.max(0, Math.floor(Number(s.lines) || 0)), courses: Math.max(0, Math.floor(Number(s.courses) || 0)), mode: s.mode === 'email' ? 'email' : 'web',
        name: text(s.name, 200), urgent: !!s.urgent, why: text(s.why) };
    }
    /* a cart line fit to keep: readable, for this term, and passing the same checks a new line must pass */
    function liveItem(raw, term) { var it = cleanItem(raw); return it && it.term === term && !invalid(it) ? it : null; }
    /* an undo record from storage, rebuilt from scratch per operation, or null (the entry is dropped) */
    function cleanUndo(u, term) {
      if (!u || typeof u !== 'object' || Array.isArray(u)) { return null; }
      var lab = text(u.label, 120), it, ix, its, seen = {}, i;
      if (u.op === 'add') { var id = typeof u.id === 'string' ? text(u.id, 60) : ''; return id ? { op: 'add', label: lab || 'Added a change', id: id } : null; }
      if (u.op === 'remove' || u.op === 'update') {
        if (!u.item || typeof u.item !== 'object' || typeof u.item.id !== 'string' || !text(u.item.id, 60)) { return null; }
        it = liveItem(u.item, term);
        if (!it) { return null; }
        if (u.op === 'update') { return { op: 'update', label: lab || 'Changed a change', item: it }; }
        ix = Number(u.index);
        return { op: 'remove', label: lab || 'Removed a change', item: it, index: isFinite(ix) && ix >= 0 ? Math.min(Math.floor(ix), LIMITS.MAX_CART_ITEMS) : 0 };
      }
      if (u.op === 'many') {
        if (!Array.isArray(u.added) || !Array.isArray(u.before) || u.added.length > LIMITS.MAX_CART_ITEMS || u.before.length > LIMITS.MAX_CART_ITEMS) { return null; }
        var ids = [], prior = [], seenB = {};
        for (i = 0; i < u.added.length; i++) { if (typeof u.added[i] !== 'string' || !text(u.added[i], 60)) { return null; } ids.push(text(u.added[i], 60)); }
        for (i = 0; i < u.before.length; i++) {
          it = u.before[i] && typeof u.before[i] === 'object' && typeof u.before[i].id === 'string' && text(u.before[i].id, 60) ? liveItem(u.before[i], term) : null;
          if (!it || seenB[it.id]) { return null; }
          seenB[it.id] = 1; prior.push(it);
        }
        var gone = [];
        if (u.dropped !== undefined) {
          if (!Array.isArray(u.dropped) || u.dropped.length > LIMITS.MAX_CART_ITEMS) { return null; }
          for (i = 0; i < u.dropped.length; i++) {
            var dd = u.dropped[i];
            it = dd && typeof dd === 'object' && dd.item && typeof dd.item === 'object' && typeof dd.item.id === 'string' && text(dd.item.id, 60) ? liveItem(dd.item, term) : null;
            ix = Number(dd && dd.index);
            if (!it || seenB[it.id] || !isFinite(ix) || ix < 0) { return null; }
            seenB[it.id] = 1; gone.push({ item: it, index: Math.min(Math.floor(ix), LIMITS.MAX_CART_ITEMS) });
          }
        }
        return { op: 'many', label: lab || 'Changed the cart', added: ids, before: prior, dropped: gone };
      }
      if (u.op === 'clear') {
        if (!Array.isArray(u.items) || u.items.length > LIMITS.MAX_CART_ITEMS) { return null; }
        its = [];
        for (i = 0; i < u.items.length; i++) {
          it = u.items[i] && typeof u.items[i] === 'object' && typeof u.items[i].id === 'string' && text(u.items[i].id, 60) ? liveItem(u.items[i], term) : null;
          if (!it || seen[it.id]) { return null; }
          seen[it.id] = 1; its.push(it);
        }
        if (!check(its).ok) { return null; }
        return { op: 'clear', label: lab || 'Emptied the cart', items: its, meta: cleanMeta(u.meta) };
      }
      return null;
    }
    function load(term) {
      var raw = Util.store.get(key(term)), m = memo[term];
      if (m && m.raw === raw) { return m.rec; }
      var rec = blank();
      try {
        var p = raw ? JSON.parse(raw) : null;
        if (p && typeof p === 'object' && p.v === 1 && Array.isArray(p.items)) {
          var seen = {};
          rec.items = p.items.slice(0, LIMITS.MAX_CART_ITEMS).map(function (x) { return liveItem(x, term); }).filter(function (i) { if (!i || seen[i.id]) { return false; } seen[i.id] = 1; return true; });
          rec.undo = (Array.isArray(p.undo) ? p.undo : []).slice(-LIMITS.UNDO).map(function (u) { return cleanUndo(u, term); }).filter(Boolean);
          rec.meta = cleanMeta(p.meta);
          rec.sid = typeof p.sid === 'string' && SID_RE.test(p.sid) ? p.sid : '';
          rec.sent = rec.items.length ? cleanSent(p.sent) : null;
        }
      } catch (e) { rec = blank(); }
      memo[term] = { raw: raw, rec: rec };
      return rec;
    }
    function persist(term, rec) { var s = JSON.stringify(rec); Util.store.set(key(term), s); memo[term] = { raw: Util.store.get(key(term)), rec: rec }; }
    /* a change to the cart is a different payload, so it gets a new submission id the next time one is asked for */
    function save(term, reason) { var rec = load(term); rec.sid = ''; persist(term, rec); Bus.emit('cart', { term: term, reason: reason || 'change' }); }
    /* the submission id of the cart as it stands: one per prepared send, kept with the cart so a retry of the same payload reuses it */
    function sid(term) {
      term = T(term);
      var rec = load(term);
      if (!rec.sid) { rec.sid = Util.uuid(); persist(term, rec); }
      return rec.sid;
    }
    /* ---- the reviewed list: what one send is built from ----
     * A snapshot is a frozen copy of the cart as it stands: its lines, its message and its submission id, plus two fingerprints. itemsRev covers the lines only (what a
     * person confirms by ticking "I have checked these changes"); rev covers the lines, the message and the submission id (everything a send carries). Checkout builds the
     * POST, the receipt, Copy, Download and the email from one snapshot and nothing else, and asks Cart.same(snap) right before anything leaves. */
    /* the 32-bit FNV prime, 16,777,619, written as 2^24 + 0x193: the public-content gate rejects any run of seven or more digits in the site files */
    var FNV_PRIME = (1 << 24) | 0x193;
    function fingerprint(s) {
      var a = 0x811c9dc5, b = 0x9747b28c ^ s.length, i, c;
      for (i = 0; i < s.length; i++) {
        c = s.charCodeAt(i);
        a = Math.imul(a ^ c, FNV_PRIME) >>> 0;
        b = Math.imul(b ^ c, 0x5bd1e995); b = (b ^ (b >>> 15)) >>> 0;
      }
      return s.length.toString(36) + '.' + a.toString(36) + '.' + b.toString(36);
    }
    function itemsRevOf(items) { return fingerprint(JSON.stringify(items)); }
    function revOf(items, meta, id) { return fingerprint(JSON.stringify([items, meta, id])); }
    function freeze(o) { if (o && typeof o === 'object') { Object.keys(o).forEach(function (k) { freeze(o[k]); }); Object.freeze(o); } return o; }
    /* snapshot(term) copies the stored cart (and gives a cart that has lines its submission id); snapshot(snap) is that snapshot itself */
    function snapshot(src) {
      if (src && typeof src === 'object' && typeof src.rev === 'string') { return src; }
      var term = T(src), rec = load(term), id = rec.items.length ? sid(term) : '';
      var items = JSON.parse(JSON.stringify(rec.items)), meta = Object.assign({}, rec.meta);
      return build(term, items, meta, id);
    }
    function build(term, items, meta, id) { return freeze({ term: term, sid: id, items: items, meta: meta, itemsRev: itemsRevOf(items), rev: revOf(items, meta, id) }); }
    /* the fingerprints of the STORED cart, read without minting a submission id: a cart that has changed since a snapshot (even only its message) never matches it */
    function revision(term) { var rec = load(T(term)); return revOf(rec.items, rec.meta, rec.sid); }
    function itemsRevision(term) { return itemsRevOf(load(T(term)).items); }
    function same(snap) { return !!snap && revision(snap.term) === snap.rev; }
    function T(term) { return term || State.term; }
    function fail(error, message) { return { ok: false, error: error, message: message }; }
    function viewOnly(term) { return fail('view_only', 'This term is view-only, so requests cannot be added or changed. Pick a term that is open for requests.'); }
    function courseKey(s) { return String(s === null || s === undefined ? '' : s).toUpperCase().split(/\s+/).filter(Boolean).join(' '); }
    /* The caps, counted the way intake counts them (intake._within_caps and _plan_cart), over the wire lines that will be sent:
     *   lines   60 per send; every removal line of one course and scope counts once, so a 26-section course removal is 1 line
     *   course  25 lines for one course (an offer of a course counts toward the 60 but not toward a course)
     *   tickets 60 per send: one per course, one per offer
     *   cancels 120 expanded cancel items per send (distinct class numbers); scopes: 20 whole-course / whole-kind removals
     * check(items) takes cart lines; checkWire(list) takes wire items. */
    function checkWire(list) {
      var total = 0, by = {}, scopeSeen = {}, scopeKinds = {}, nScopes = 0, cancelNbr = {}, cancels = 0, tickets = {}, nTickets = 0, problems = [];
      list.forEach(function (d) {
        var course = courseKey(d.c), f = d.f || {}, cancel = d.k === 'cancel' || Object.keys(f).some(function (t) { return t.indexOf('[C]') === 0; });
        if (d.k === 'new_offering') { nTickets += 1; } else if (!course) { nTickets += 1; } else if (!tickets[course]) { tickets[course] = 1; nTickets += 1; }
        if (cancel) {
          if (d.n) { if (!cancelNbr[d.n]) { cancelNbr[d.n] = 1; cancels += 1; } } else { cancels += 1; }
          var r = String(d.r || ''), sk = course + '\x01' + r;
          if ((r === 'course' || r.indexOf('kind:') === 0) && !scopeKinds[sk]) { scopeKinds[sk] = 1; nScopes += 1; }
          if (scopeSeen[sk]) { return; }
          scopeSeen[sk] = 1;
        }
        total += 1;
        if (d.k !== 'new_offering' && course) { by[course] = (by[course] || 0) + 1; }
      });
      if (total > LIMITS.MAX_LINES) { problems.push({ code: 'max_lines', message: 'One send holds at most ' + LIMITS.MAX_LINES + ' changes. Send these first, then the rest in another send.' }); }
      Object.keys(by).forEach(function (c) {
        if (by[c] > LIMITS.MAX_PER_COURSE) { problems.push({ code: 'max_per_course', course: c, message: c + ' has ' + by[c] + ' changes. One send holds at most ' + LIMITS.MAX_PER_COURSE + ' for a single course.' }); }
      });
      if (nTickets > LIMITS.MAX_TICKETS) { problems.push({ code: 'max_tickets', message: 'One send can cover at most ' + LIMITS.MAX_TICKETS + ' courses. Send these first, then the rest in another send.' }); }
      if (cancels > LIMITS.MAX_CANCELS) { problems.push({ code: 'max_cancels', message: 'One send can take at most ' + LIMITS.MAX_CANCELS + ' sections off the schedule. Send these first, then the rest in another send.' }); }
      if (nScopes > LIMITS.MAX_SCOPES) { problems.push({ code: 'max_scopes', message: 'One send can remove at most ' + LIMITS.MAX_SCOPES + ' whole courses or whole kinds of section. Send these first, then the rest in another send.' }); }
      if (list.length > LIMITS.MAX_CART_ITEMS) { problems.push({ code: 'max_items', message: 'That is too many lines for one send. Send these first, then the rest in another send.' }); }
      return { ok: !problems.length, total: total, byCourse: by, tickets: nTickets, cancels: cancels, scopes: nScopes, problems: problems };
    }
    function check(items) {
      var list = [];
      items.forEach(function (it) { list = list.concat(wireItems(it)); });
      return checkWire(list);
    }

    /* ---- the work items one course's request will create, counted the way intake counts them -------------------------------------------------------
     * intake._plan_cart turns each course (and each Offer-a-course line) into ONE ticket and holds the whole send when a ticket would carry more than 25
     * work items. A work item is: one per changed field of an edit line (the meeting days and times, or an instructor's action, name and role, count as one
     * field; every field with no form column together count as one "other change"), one per added section, offer or other line, and ONE for all the
     * cancellations of the course (a removal, or a class status that cancels). This is kept separate from check(): it never refuses a cart change, it only
     * stops a send, with a warning on the course, so nobody finds out about a hold after sending. ticketCounts(list) takes wire items; holds(term) takes the cart. */
    var HINT_PREFIX = { modify: '[M]', cancel: '[C]', new_section: '[E]', new_offering: '[N]' };
    var PREFIX_ROUTE = { '[M]': 'modify', '[C]': 'cancel', '[E]': 'new_section', '[N]': 'new_offering' };
    var OTHER_COL = '[M] Other change (describe)', ID_COLS = { '[M] Instructor University ID': 1, '[E] Instructor University ID (optional)': 1, '[N] Instructor University ID (optional)': 1 };
    var SIGNALS = [['room', ['[M] REQUESTED NEW ROOM']], ['meeting', ['[M] New meeting days', '[M] New start time', '[M] New end time']],
      ['instructor', ['[M] Instructor change action', '[M] Instructor name', '[M] Instructor role']], ['cap', ['[M] New enrollment cap']],
      ['consent', ['[M] Consent: who must approve enrollment?']], ['mode', ['[M] New instruction mode']], ['status', ['[M] New class status']],
      ['notes', ['[M] New class notes']], ['other', [OTHER_COL]]];
    var COURSE_COLS = ['[M] Course abbreviation', '[C] Course abbreviation', '[E] Course abbreviation', '[N] Course abbreviation'], NBR_COLS = ['[M] Class Number', '[C] Class Number'], SECTION_COLS = ['[C] Section number (for reference)'];
    function knownTitle(t) {
      if (t === OTHER_COL || ID_COLS[t]) { return true; }
      if (COURSE_COLS.indexOf(t) >= 0 || NBR_COLS.indexOf(t) >= 0 || SECTION_COLS.indexOf(t) >= 0) { return true; }
      return Object.keys(Forms.COLS).some(function (k) { return Object.keys(Forms.COLS[k]).some(function (x) { return Forms.COLS[k][x] === t; }); });
    }
    function courseCode(s) { var c = courseKey(s); return /^[A-Z]{2,5}-[A-Z] ?\d+[A-Z0-9]*$/.test(c) ? c : ''; }
    function str(v) { return v === null || v === undefined ? '' : String(v); }
    /* the "sis:<key>" fields the way intake._convert_sis settles them: a field with a form column fills it, the rest become one "other change" line (an added
     * section or offer keeps them as a note, which creates no item of its own) */
    function convertSis(d) {
      var f = Object.assign({}, d.f || {}), adding = d.k === 'new_section' || d.k === 'new_offering', want = HINT_PREFIX[d.k], lines = 0;
      Object.keys(f).filter(function (k) { return k.indexOf('sis:') === 0; }).forEach(function (key) {
        var value = f[key], fld = Fields.get(key.slice(4)), col = fld && Forms.COLS.edit[fld.key];
        delete f[key];
        if (!fld || !fld.requestable || !str(value).trim()) { f[key] = value; }
        else if (col && f[col] === undefined && !(adding && col.slice(0, 3) !== want)) { f[col] = str(value); }
        else { lines += 1; }
      });
      var out = Object.assign({}, d, { f: f });
      if (!lines) { return out; }
      if (adding || Object.keys(f).some(function (t) { return ['[E]', '[N]', '[C]'].indexOf(t.slice(0, 3)) >= 0; })) { out.x = (str(d.x).trim() ? str(d.x).trim() + '; ' : '') + 'Also requested'; }
      else { f[OTHER_COL] = (str(f[OTHER_COL]).trim() ? str(f[OTHER_COL]).trim() + '; ' : '') + 'other change'; }
      return out;
    }
    /* the line's own course, class number and section are the truth: agreeing columns are dropped, a disagreeing one makes the line an "other" item */
    function bindLine(d) {
      var f = Object.assign({}, d.f), course = courseCode(d.c), clash = false;
      COURSE_COLS.forEach(function (c) { if (str(f[c]).trim() && course && courseCode(f[c]) !== course) { clash = true; } });
      NBR_COLS.forEach(function (c) { if (str(f[c]).trim() && d.n && str(f[c]).trim() !== str(d.n)) { clash = true; } });
      SECTION_COLS.forEach(function (c) { if (str(f[c]).trim() && d.s && str(f[c]).trim() !== str(d.s)) { clash = true; } });
      if (!clash) {
        [[COURSE_COLS, course], [NBR_COLS, d.n], [SECTION_COLS, d.s]].forEach(function (p) { if (p[1]) { p[0].forEach(function (c) { delete f[c]; }); } });
      }
      return Object.assign({}, d, { f: f, _clash: clash });
    }
    function routeOf(d) {
      var k = d.k || '', f = d.f || {}, pre = {}, mTitles = [], route;
      if (k === 'room') { return Object.keys(f).length ? 'room' : 'other'; }
      Object.keys(f).forEach(function (t) { if (knownTitle(t) && PREFIX_ROUTE[t.slice(0, 3)]) { pre[t.slice(0, 3)] = 1; if (t.slice(0, 3) === '[M]') { mTitles.push(t); } } });
      var names = Object.keys(pre);
      if (names.length === 2 && pre['[C]'] && pre['[M]'] && (k === 'cancel' || k === 'modify') && mTitles.every(function (t) { return t === '[M] New class status'; })) { names = ['[C]']; }
      if (names.length > 1) { return 'other'; }
      if (k && !HINT_PREFIX[k] && k !== 'other') { return 'other'; }
      if (!names.length && (k === 'new_section' || k === 'new_offering') && d.c && ((k === 'new_section' && d.m && d.m.n) || str(d.x).trim())) { route = k; }
      else if (!names.length) { if (HINT_PREFIX[k] && k !== 'cancel') { return 'other'; } route = k === 'cancel' ? 'cancel' : 'other'; }
      else {
        route = PREFIX_ROUTE[names[0]];
        if (HINT_PREFIX[k] && k !== route && !((k === 'cancel' && route === 'modify') || (k === 'modify' && route === 'cancel'))) { return 'other'; }
      }
      if ((route === 'modify' || route === 'cancel') && !d.n) { return 'other'; }
      if ((route === 'new_section' || route === 'new_offering') && !(d.c || str((f)['[' + (route === 'new_section' ? 'E' : 'N') + '] Course abbreviation']).trim())) { return 'other'; }
      return route;
    }
    function isCancelStatus(v) { return ['active', 'tentative', 'a', 't'].indexOf(str(v).trim().toLowerCase()) < 0; }
    /* an edit whose class status is anything but Active or Tentative is, to intake, a cancellation (Stop Enrollment and Cancelled both are) */
    var CANCEL_PTR = 'This would cancel the class. To cancel a class use Remove from term, which asks why and for your confirmation.';
    function cancelsClass(it) {
      if (!it || it.kind !== 'edit' || !it.fields) { return false; }
      var v = it.fields.class_status, col = Forms.column('edit', 'class_status');
      return !!col && v !== undefined && str(v).trim() !== '' && isCancelStatus(Forms.toColumns('edit', { class_status: v })[col]);
    }
    /* [work items, cancel items] one line makes (intake._planned) */
    function plannedOf(route, d) {
      if (route === 'cancel') { return [0, 1]; }
      if (route !== 'modify') { return [1, 0]; }
      var f = d.f || {}, got = [], cancelled = false;
      SIGNALS.forEach(function (s) { if (s[1].some(function (c) { return str(f[c]).trim() !== ''; })) { got.push(s[0]); } });
      if (got.indexOf('status') >= 0 && isCancelStatus(f['[M] New class status'])) { cancelled = true; }
      var rest = got.filter(function (n) { return !(cancelled && n === 'status'); });
      return [rest.length || cancelled ? rest.length : 1, cancelled ? 1 : 0];
    }
    /* entries: [{d: wire item, id}] -> {groups: [{key, course, items, cancels, count, ids}], cancels, over: [group]} */
    function ticketPlan(entries) {
      var triples = [], pos = 0;
      entries.forEach(function (en) {
        var d0 = convertSis(en.d), f0 = {};
        Object.keys(d0.f).forEach(function (t) { if (!ID_COLS[t]) { f0[t] = d0.f[t]; } });
        var d = bindLine(Object.assign({}, d0, { f: f0, c: str(d0.c), n: str(d0.n), s: str(d0.s) })), route = routeOf(d);
        if (route !== 'room' && route !== 'other') {
          var unknown = Object.keys(d.f).filter(function (t) { return !knownTitle(t); });
          if (unknown.length) {
            d = Object.assign({}, d, { f: Object.keys(d.f).filter(function (t) { return knownTitle(t); }).reduce(function (o, t) { o[t] = d.f[t]; return o; }, {}) });
            triples.push({ route: 'other', d: { k: 'other', c: d.c, n: d.n, s: '', f: {}, x: '' }, id: en.id });
          }
        }
        if (d._clash) { route = 'other'; }
        else if (route === 'modify' || route === 'cancel' || route === 'new_section' || route === 'new_offering') {
          if (!courseCode(d.c)) { route = 'other'; }
          else if ((route === 'modify' || route === 'cancel') && !/^\d{4,6}$/.test(d.n)) { route = 'other'; }
        }
        triples.push({ route: route, d: d, id: en.id });
      });
      var seen = {};
      triples = triples.filter(function (t) {
        if (t.d.n && (t.route === 'cancel' || t.d.k === 'cancel' || Object.keys(t.d.f).some(function (x) { return x.indexOf('[C]') === 0; }))) { if (seen[t.d.n]) { return false; } seen[t.d.n] = 1; }
        return true;
      });
      var groups = [], by = {}, offers = 0, cancels = 0;
      triples.forEach(function (t, i) {
        var course = courseCode(t.d.c || t.d.f['[E] Course abbreviation'] || t.d.f['[N] Course abbreviation']), key;
        if (t.route === 'new_offering') { offers += 1; key = 'offer' + offers + ':' + course; } else { key = course || 'solo' + i; }
        var g = by[key];
        if (!g) { g = by[key] = { key: key, course: course || courseKey(t.d.c), items: 0, cancels: 0, count: 0, ids: [] }; groups.push(g); }
        var p = plannedOf(t.route, t.d);
        g.items += p[0]; g.cancels += p[1]; cancels += p[1];
        if (g.ids.indexOf(t.id) < 0) { g.ids.push(t.id); }
      });
      groups.forEach(function (g) { g.count = g.items + (g.cancels ? 1 : 0); });
      return { groups: groups, cancels: cancels, over: groups.filter(function (g) { return g.count > LIMITS.MAX_ITEMS_PER_TICKET; }) };
    }
    function ticketCounts(list) { return ticketPlan((list || []).map(function (d, i) { return { d: d, id: i }; })); }
    var HOLD_TEXT = 'Too many changes for one request; split them.';
    /* the courses whose request is over what one ticket takes: [{course, count, ids, text}] (ids are cart line ids) */
    function holdsFor(items) {
      var entries = [];
      items.forEach(function (it) { wireItems(it).forEach(function (d) { entries.push({ d: d, id: it.id }); }); });
      return ticketPlan(entries).over.map(function (g) {
        return { course: g.course, key: g.key, count: g.count, max: LIMITS.MAX_ITEMS_PER_TICKET, ids: g.ids, text: HOLD_TEXT };
      });
    }
    function holds(term) { return holdsFor(load(T(term)).items); }
    function invalid(it) {
      if (!it) { return 'That change could not be read.'; }
      if (!it.term) { return 'A change needs a term.'; }
      if (!it.course) { return 'A change needs a course.'; }
      if ((it.kind === 'edit' || it.kind === 'remove') && !it.class_nbr && !it.targets) { return 'A change to an existing class needs its class number.'; }
      if (it.kind === 'edit' && !Object.keys(it.fields).length) { return 'Pick at least one thing to change.'; }
      return '';
    }
    function label(it) { return KIND_LABEL[it.kind] + ': ' + it.course + (it.section ? ' ' + it.section : ''); }
    function pushUndo(rec, u) { rec.undo.push(u); while (rec.undo.length > LIMITS.UNDO) { rec.undo.shift(); } }
    function indexOf(rec, id) { for (var i = 0; i < rec.items.length; i++) { if (rec.items[i].id === id) { return i; } } return -1; }
    function sameLine(a, b) {
      return a.kind === b.kind && a.course === b.course && a.class_nbr === b.class_nbr && (a.scope || '') === (b.scope || '') && (a.kind === 'add' || a.kind === 'offer' ? false : true);
    }

    function items(term) { return load(T(term)).items.map(function (i) { return JSON.parse(JSON.stringify(i)); }); }
    function count(term) { return load(T(term)).items.length; }
    function get(id, term) { var rec = load(T(term)), i = indexOf(rec, id); return i < 0 ? null : JSON.parse(JSON.stringify(rec.items[i])); }
    /* add(item, {replace: true}) -> {ok, item} | {ok: false, error: view_only|invalid|limit|duplicate, message} */
    function add(raw, opts) {
      var term = T(raw && raw.term);
      if (!Data.manifest()) { return fail('not_ready', 'The board is still loading.'); }
      if (!Data.isOpen(term)) { return viewOnly(term); }
      if (isSent(term)) { return sentRefused(); }
      var it = cleanItem(Object.assign({}, raw, { term: term, added: Date.now() }));
      var bad = invalid(it);
      if (bad) { return fail('invalid', bad); }
      var rec = load(term), dup = -1;
      for (var i = 0; i < rec.items.length; i++) { if (sameLine(rec.items[i], it)) { dup = i; break; } }
      if (dup >= 0 && !(opts && opts.replace)) { return fail('duplicate', 'That is already in your cart.'); }
      var next = rec.items.slice();
      if (dup >= 0) { next[dup] = Object.assign({}, it, { id: rec.items[dup].id }); } else { next.push(it); }
      var lim = check(next);
      if (!lim.ok) { return fail('limit', lim.problems[0].message); }
      if (dup >= 0) {
        pushUndo(rec, { op: 'update', label: 'Changed ' + label(it), item: rec.items[dup] });
        rec.items = next; save(term, 'update'); return { ok: true, item: JSON.parse(JSON.stringify(next[dup])) };
      }
      rec.items = next;
      pushUndo(rec, { op: 'add', label: 'Added ' + label(it), id: it.id });
      save(term, 'add');
      return { ok: true, item: JSON.parse(JSON.stringify(it)) };
    }
    function update(id, patch, term) {
      term = T(term);
      if (!Data.isOpen(term)) { return viewOnly(term); }
      if (isSent(term)) { return sentRefused(); }
      var rec = load(term), i = indexOf(rec, id);
      if (i < 0) { return fail('not_found', 'That change is no longer in your cart.'); }
      var cur = rec.items[i], merged = Object.assign({}, cur, patch || {}, { id: cur.id, term: cur.term, kind: cur.kind });
      if (patch && patch.fields) { merged.fields = Object.assign({}, cur.fields, patch.fields); }
      if (patch && patch.was) { merged.was = Object.assign({}, cur.was, patch.was); }
      var it = cleanItem(merged), bad = invalid(it);
      if (bad) { return fail('invalid', bad); }
      var next = rec.items.slice(); next[i] = it;
      var lim = check(next);
      if (!lim.ok) { return fail('limit', lim.problems[0].message); }
      pushUndo(rec, { op: 'update', label: 'Changed ' + label(it), item: cur });
      rec.items = next; save(term, 'update');
      return { ok: true, item: JSON.parse(JSON.stringify(it)) };
    }
    /* addMany(list, {label}) -> {ok, added, updated} | {ok: false, error, message}. All or nothing: one limit check, one save and ONE undo step, so
     * "Edit 4 ticked sections" is undone in one click. A line for a class that already has one (same kind, course, class number, scope) is
     * replaced in place (the caller merges the two first); everything else is appended. */
    function addMany(list, opts) {
      var drop = opts && Array.isArray(opts.drop) ? opts.drop : [];
      list = Array.isArray(list) ? list : [];
      if (!list.length && !drop.length) { return fail('invalid', 'There is nothing to add.'); }
      var term = T((list[0] && list[0].term) || (opts && opts.term));
      if (!Data.manifest()) { return fail('not_ready', 'The board is still loading.'); }
      if (!Data.isOpen(term)) { return viewOnly(term); }
      if (isSent(term)) { return sentRefused(); }
      var rec = load(term), next = rec.items.slice(), added = [], before = [], dropped = [], seenId = {}, now = Date.now(), i, j, it, bad, dup;
      /* lines that leave the cart in the same step (a narrower removal swallowed by a wider one, an edit that went back to what SIS shows) */
      rec.items.forEach(function (x, ix) { if (drop.indexOf(x.id) >= 0) { dropped.push({ item: x, index: ix }); } });
      next = next.filter(function (x) { return drop.indexOf(x.id) < 0; });
      for (i = 0; i < list.length; i++) {
        it = cleanItem(Object.assign({}, list[i], { term: term, added: now }));
        bad = invalid(it);
        if (bad) { return fail('invalid', bad); }
        dup = -1;
        for (j = 0; j < next.length; j++) { if (sameLine(next[j], it)) { dup = j; break; } }
        if (dup >= 0) {
          if (!seenId[next[dup].id]) { seenId[next[dup].id] = 1; if (added.indexOf(next[dup].id) < 0) { before.push(next[dup]); } }
          next[dup] = Object.assign({}, it, { id: next[dup].id });
        } else { next.push(it); added.push(it.id); seenId[it.id] = 1; }
      }
      var lim = check(next);
      if (!lim.ok) { return fail('limit', lim.problems[0].message); }
      pushUndo(rec, { op: 'many', label: (opts && opts.label) || 'Changed the cart', added: added, before: before, dropped: dropped });
      rec.items = next; save(term, 'many');
      return { ok: true, added: added.length, updated: before.length, dropped: dropped.length };
    }
    /* the line(s) the last undoable step touched, for the cart bar's "latest change" */
    function latest(term) {
      var rec = load(T(term)), u = rec.undo[rec.undo.length - 1], ids = [], out = [];
      if (u) {
        if (u.op === 'add') { ids = [u.id]; }
        else if (u.op === 'many') { ids = u.added.concat(u.before.map(function (b) { return b.id; })); }   /* a dropped line is no longer in the cart, so it is not shown */
        else if (u.op === 'update') { ids = [u.item.id]; }
      }
      ids.forEach(function (id) { var i = indexOf(rec, id); if (i >= 0) { out.push(JSON.parse(JSON.stringify(rec.items[i]))); } });
      return { label: u ? u.label : '', op: u ? u.op : '', items: out };
    }
    function remove(id, term) {
      term = T(term);
      if (isSent(term)) { return sentRefused(); }
      var rec = load(term), i = indexOf(rec, id);
      if (i < 0) { return fail('not_found', 'That change is no longer in your cart.'); }
      var it = rec.items[i];
      pushUndo(rec, { op: 'remove', label: 'Removed ' + label(it), item: it, index: i });
      rec.items = rec.items.filter(function (x) { return x.id !== id; });
      save(term, 'remove');
      return { ok: true };
    }
    function clearAll(term) {
      term = T(term);
      if (isSent(term)) { return sentRefused(); }
      var rec = load(term);
      if (!rec.items.length) { return { ok: true }; }
      pushUndo(rec, { op: 'clear', label: 'Emptied the cart', items: rec.items, meta: rec.meta });
      rec.items = []; rec.meta = { urgent: false, why: '', msg: '' };
      save(term, 'clear');
      return { ok: true };
    }
    function meta(term) { return Object.assign({}, load(T(term)).meta); }
    function setMeta(patch, term) {
      term = T(term);
      if (!Data.isOpen(term)) { return viewOnly(term); }
      if (isSent(term)) { return sentRefused(); }
      var rec = load(term), before = Object.assign({}, rec.meta);
      var next = { urgent: patch.urgent === undefined ? rec.meta.urgent : !!patch.urgent, why: patch.why === undefined ? rec.meta.why : text(patch.why),
        msg: patch.msg === undefined ? rec.meta.msg : text(patch.msg) };
      if (next.urgent === before.urgent && next.why === before.why && next.msg === before.msg) { return { ok: true }; }
      rec.meta = next; save(term, 'meta');
      return { ok: true };
    }
    function canUndo(term) { return load(T(term)).undo.length > 0 && Data.isOpen(T(term)) && !isSent(term); }
    function undoLabel(term) { var u = load(T(term)).undo; return u.length ? u[u.length - 1].label : ''; }
    function undo(term) {
      term = T(term);
      var rec = load(term);
      if (!Data.isOpen(term)) { return viewOnly(term); }
      if (isSent(term)) { return sentRefused(); }
      if (!rec.undo.length) { return fail('empty', 'There is nothing to undo.'); }
      var u = rec.undo[rec.undo.length - 1], next = rec.items.slice(), meta = rec.meta, i;
      if (u.op === 'add') { next = next.filter(function (x) { return x.id !== u.id; }); }
      else if (u.op === 'remove') { if (indexOf({ items: next }, u.item.id) < 0) { next.splice(Math.min(u.index || 0, next.length), 0, u.item); } }
      else if (u.op === 'update') { i = indexOf({ items: next }, u.item.id); if (i >= 0) { next[i] = u.item; } }
      else if (u.op === 'many') {
        var gone = {};
        u.added.forEach(function (id) { gone[id] = 1; });
        next = next.filter(function (x) { return !gone[x.id]; });
        u.before.forEach(function (b) { i = indexOf({ items: next }, b.id); if (i >= 0) { next[i] = b; } });
        (u.dropped || []).slice().sort(function (a, b) { return a.index - b.index; }).forEach(function (d) { if (indexOf({ items: next }, d.item.id) < 0) { next.splice(Math.min(d.index, next.length), 0, d.item); } });
      }
      else if (u.op === 'clear') { next = u.items.slice(); meta = cleanMeta(u.meta); }
      rec.undo.pop();
      if (!check(next).ok) { save(term, 'undo'); return fail('limit', 'That cannot be undone: the cart would go over the limit for one send.'); }
      rec.items = next; rec.meta = meta;
      save(term, 'undo');
      return { ok: true, label: u.label };
    }
    /* A time change is one line, "Time: <old> to <new>", never a "Start time" and a separate "End time". The side the person did not touch comes from what the
     * section shows now (an edit) or from the section it copies (an added or offered section); if that is not known the two lines are left as they are. */
    function timeLine(it, lines) {
      var si = -1, ei = -1, base = null, dash = ' ' + String.fromCharCode(8211) + ' ';
      lines.forEach(function (l, i) { if (l.key === 'start_time') { si = i; } else if (l.key === 'end_time') { ei = i; } });
      if (si < 0 && ei < 0) { return lines; }
      function baseTimes() {
        if (base) { return base; }
        var c = it.kind === 'edit' ? (it.class_nbr ? Data.classOf(it.term, it.class_nbr) : null) : (it.model ? Data.classOf(it.model.t || it.term, it.model.n) : null), cur = c ? Edit.pure.current(c) : null;
        base = { s: cur ? cur.start : null, e: cur ? cur.end : null };
        return base;
      }
      function side(map, key, own) { var v = map[key]; return v !== undefined && v !== '' && v !== null ? Edit.util.readTime(v) : baseTimes()[own]; }
      var ns = side(it.fields, 'start_time', 's'), ne = side(it.fields, 'end_time', 'e'), os = side(it.was, 'start_time', 's'), oe = side(it.was, 'end_time', 'e');
      if (ns === null || ne === null || ns === undefined || ne === undefined) { return lines; }
      function span(a, b) { return Util.fmtTime(a) + dash + Util.fmtTime(b); }
      var merged = { key: 'time', label: 'Time', old: os !== null && oe !== null && os !== undefined && oe !== undefined ? span(os, oe) : '', 'new': span(ns, ne) }, out = [], at = Math.min(si < 0 ? ei : si, ei < 0 ? si : ei);
      lines.forEach(function (l, i) { if (i === at) { out.push(merged); } else if (i !== si && i !== ei) { out.push(l); } });
      return out;
    }
    /* what to show for a line: {kindLabel, title, sub, lines: [{key, label, old, new}], note, scope} */
    function describe(it) {
      var taking = it.fields.instructor_action === 'Remove';
      var lines = Object.keys(it.fields).map(function (k) {
        return { key: k, label: Fields.label(k), old: it.was[k] === undefined ? '' : Fields.valueText(k, it.was[k]),
          'new': k === 'ack' ? 'Confirmed: students may be enrolled and this cannot be undone' : (k === 'instructor' && taking ? 'Take ' + Fields.valueText(k, it.fields[k]) + ' off' : Fields.valueText(k, it.fields[k])) };
      });
      lines = timeLine(it, lines);
      var sub = [], gone = it.kind === 'remove' && it.targets;
      if (gone && it.scope === 'course') { sub.push('whole course'); }
      else if (gone && /^kind:/.test(it.scope || '')) { sub.push('all ' + Search.pure.compInfo(it.scope.slice(5)).many); }
      if (it.section) { sub.push('section ' + it.section); }
      if (it.class_nbr) { sub.push('class ' + it.class_nbr); }
      if (it.targets && !(gone && it.targets.length === 1 && it.scope === 'section')) { sub.push(Util.plural(it.targets.length, 'section')); }
      if (gone && it.enrolled > 0) { sub.push(it.enrolled + ' enrolled'); }
      var modeled = it.model ? 'Modeled on ' + it.course + (it.model.s ? ' sec ' + it.model.s : '') + ' (class ' + it.model.n + ')' : '';
      if (it.kind === 'offer') { modeled = it.model ? 'Modeled on ' + it.model.t + (it.model.s ? ' sec ' + it.model.s : '') + ' (class ' + it.model.n + ')' : 'No earlier section to copy from, so every detail is yours'; }
      else if (it.model && it.model.t && it.model.t !== it.term) { sub.push('copied from ' + it.model.t); }
      return { kindLabel: KIND_LABEL[it.kind], title: it.course + (it.title ? ' · ' + it.title : ''), sub: sub.join(', '), modeled: modeled, lines: lines, note: it.note, scope: it.scope };
    }
    /* the one readable line of an offer: "Offer BIOL-K 356 (modeled on FA-2026 sec 0001)" */
    function offerText(it) { return 'Offer ' + it.course + (it.model && it.model.t ? ' (modeled on ' + it.model.t + (it.model.s ? ' sec ' + it.model.s : '') + ')' : ' (no earlier section to copy)'); }
    /* lines that still need something before they can be sent (feeds the "to check" flag) */
    function review(term) {
      return load(T(term)).items.map(function (it) {
        var p = [];
        if (it.kind === 'remove') {
          if (!it.fields.reason) { p.push('Say why this should come off the schedule.'); }
          if (!it.fields.ack) { p.push('Tick the box to confirm students may be enrolled and this cannot be undone.'); }
        }
        if (it.kind === 'edit' && !Object.keys(it.fields).length) { p.push('Nothing is being changed.'); }
        if (cancelsClass(it)) { p.push(CANCEL_PTR + ' Take this line out.'); }
        return { id: it.id, problems: p };
      }).filter(function (r) { return r.problems.length; });
    }
    /* the machine-readable cart: version 2 of the cart -> intake contract */
    function wireItems(it) {
      var base = { k: WIRE_KIND[it.kind], t: it.term };
      var f = Forms.toColumns(it.kind, it.fields), w = Forms.toColumns(it.kind, it.was), wdays = Forms.column(it.kind, 'days');
      /* the days SIS showed go out as day letters ("MW"), the form intake's "SIS changed since you looked" check compares with; "Monday, Wednesday" would look like a change */
      if (wdays && w[wdays] !== undefined && it.was.days && !Fields.isNoMeet(it.was.days)) { w[wdays] = String(it.was.days); }
      /* an edit line never repeats its course in f: the line's own c, s and n are the truth and intake reads them from there. The other kinds need
       * a bracketed column so intake can tell which form a line belongs to. */
      if (it.kind !== 'edit' && !Object.keys(f).some(function (c) { return c.charAt(0) === '['; })) { f[Forms.ANCHOR[it.kind]] = it.course; }
      var targets = it.targets || [{ class_nbr: it.class_nbr, section: it.section, enrolled: it.enrolled }];
      return targets.map(function (tg) {
        var o = { k: base.k, t: base.t };
        if (it.course) { o.c = it.course; }
        if (tg.section) { o.s = tg.section; }
        if (tg.class_nbr) { o.n = tg.class_nbr; }
        o.f = f;
        if (Object.keys(w).length && it.kind !== 'add' && it.kind !== 'offer') { o.w = w; }   /* an added section or an offered course carries only what changed from its model, plus m */
        if (it.as_of) { o.a = it.as_of; }
        if (it.model) { o.m = { n: it.model.n, t: it.model.t }; }
        if (it.scope) { o.r = it.scope; }
        if (it.note) { o.x = it.note; }
        if (it.kind === 'remove' && tg.enrolled > 0) { o.e = tg.enrolled; }
        return o;
      });
    }
    /* the wire cart of one snapshot: its own sid sits at the top level, so the sid that is posted and the sid inside the data line are the same value */
    function wireOf(snap) {
      var out = [];
      snap.items.forEach(function (it) { out = out.concat(wireItems(it)); });
      return { v: 2, sid: snap.sid, term: snap.term, urgent: !!snap.meta.urgent, why: snap.meta.urgent ? snap.meta.why : '', msg: snap.meta.msg, items: out };
    }
    function wire(term) { return wireOf(snapshot(term)); }
    function encodeOf(snap) {
      if (!snap.items.length) { return Promise.reject(new Error('The cart is empty.')); }
      var lim = check(snap.items);
      if (!lim.ok) { return Promise.reject(new Error(lim.problems[0].message)); }
      var hold = holdsFor(snap.items)[0];
      if (hold) { return Promise.reject(new Error(HOLD_TEXT + ' (' + hold.course + ' has ' + hold.count + ' of ' + hold.max + '.)')); }
      return Wire.encodeWire(wireOf(snap));
    }
    function encode(term) { return encodeOf(snapshot(term)); }
    /* a persisted cart for a term that no longer exists, or a stale record, is dropped on demand */
    /* "Start a new cart": the cart, its undo history, its note and its sent record all go, and the next send gets a new submission id. Only an explicit click calls this. */
    function reset(term) { term = T(term); Util.store.del(key(term)); Util.store.del(KEYS.attempt + term); memo[term] = { raw: Util.store.get(key(term)), rec: blank() }; Bus.emit('cart', { term: term, reason: 'reset' }); }
    function isSent(term) { return !!load(T(term)).sent; }
    function sentRefused() { return fail('sent', 'This cart has already been sent, so it is read-only. On the checkout page, choose "Start a new cart" to make more changes.'); }
    /* the sent record, or null */
    function sentOf(term) { var s = load(T(term)).sent; return s ? Object.assign({}, s) : null; }
    /* Mark the cart as sent, keeping its lines and its submission id (written with persist, not save: save would give the cart a new id, and Send again must reuse this one).
     * info: {mode: 'web' | 'email', name}. Returns the record, or null for an empty cart.
     * snap (optional): the list that was actually sent. The record, the lines it counts and its request id come from the snapshot, and when the stored cart is no longer that
     * list nothing is recorded (null): the page must not call a cart sent that holds lines nobody sent. */
    function markSent(info, term, snap) {
      term = T(term);
      var rec = load(term);
      if (!rec.items.length) { return null; }
      if (snap && (snap.term !== term || !same(snap))) { return null; }
      info = info || {};
      var src = snap || { items: rec.items, meta: rec.meta, sid: sid(term) }, courses = {};
      src.items.forEach(function (it) { if (it.course) { courses[it.course] = 1; } });
      var att = snap ? attemptOf(term) : null;     /* a send that was dispatched earlier keeps its own time */
      rec.sent = cleanSent({ at: att && att.sid === src.sid ? att.at : new Date().toISOString(), sid: src.sid, lines: check(src.items).total, courses: Object.keys(courses).length, mode: info.mode, name: info.name,
        urgent: src.meta.urgent, why: src.meta.urgent ? src.meta.why : '' });
      persist(term, rec);
      Bus.emit('cart', { term: term, reason: 'sent' });
      return Object.assign({}, rec.sent);
    }
    /* ---- the dispatched attempt: what one POST carried, kept apart from the live cart ----
     * The moment a send is handed to the browser (the new tab, the "Open the send page" button, "Send again") what went out is written here, synchronously, under its own storage key:
     * the reviewed snapshot (lines, message, request id) and the very payload that was posted. The live cart is free to change afterwards (another tab can add a line before this page
     * hears back from the new tab), and that never turns the send back into "nothing was sent": its receipt and the way out of a send that did not land are built from this record,
     * under its own request id. It is written without any repaint, so it is safe to call inside the submit event (taking the form out of the page there would cancel the POST). */
    var amemo = {};
    function cleanAttempt(raw, term) {
      if (!raw || typeof raw !== 'object' || raw.v !== 1 || raw.term !== term) { return null; }
      var id = typeof raw.sid === 'string' && SID_RE.test(raw.sid) ? raw.sid : '', at = text(raw.at, 32);
      if (!id || !at || !Array.isArray(raw.items) || !raw.items.length || raw.items.length > LIMITS.MAX_CART_ITEMS) { return null; }
      var seen = {}, items = [], courses = {}, i, it;
      for (i = 0; i < raw.items.length; i++) {
        it = liveItem(raw.items[i], term);
        if (!it || seen[it.id]) { return null; }          /* an unreadable line: the record is not trusted at all, never half-shown */
        seen[it.id] = 1; items.push(it);
        if (it.course) { courses[it.course] = 1; }
      }
      var meta = cleanMeta(raw.meta), snap = build(term, items, meta, id);
      var rec = cleanSent({ at: at, sid: id, lines: check(items).total, courses: Object.keys(courses).length, mode: 'web', name: raw.name, urgent: meta.urgent, why: meta.urgent ? meta.why : '' });
      var pl = raw.payload, payload = null;
      if (pl && typeof pl === 'object' && pl.sid === id && typeof pl.list === 'string' && typeof pl.summary === 'string' && typeof pl.termLabel === 'string' && typeof pl.name === 'string' && pl.list.length <= 60000) {
        payload = { sid: id, name: pl.name, termLabel: pl.termLabel, list: pl.list, summary: pl.summary };
      }
      return rec ? freeze({ at: at, sid: id, term: term, snap: snap, rec: rec, payload: payload }) : null;
    }
    /* the send that was last dispatched for the term, or null: {at, sid, snap (the frozen reviewed list), rec (receipt fields, as Cart.sent gives them), payload (what was posted, or null)} */
    function attemptOf(term) {
      term = T(term);
      var raw = Util.store.get(KEYS.attempt + term), m = amemo[term];
      if (m && m.raw === raw) { return m.rec; }
      var rec = null;
      try { rec = raw ? cleanAttempt(JSON.parse(raw), term) : null; } catch (e) { rec = null; }
      amemo[term] = { raw: raw, rec: rec };
      return rec;
    }
    /* Record that the payload of this snapshot has been handed to the browser. info: {name, payload}. The same request id twice keeps the first record (a repeat send is the same send). */
    function dispatched(snap, info) {
      try {
        if (!snap || !Array.isArray(snap.items) || !snap.items.length || typeof snap.sid !== 'string' || !SID_RE.test(snap.sid)) { return null; }
        var have = attemptOf(snap.term);
        if (have && have.sid === snap.sid) { return have; }
        info = info || {};
        var p = info.payload && info.payload.sid === snap.sid ? info.payload : null;
        Util.store.set(KEYS.attempt + snap.term, JSON.stringify({ v: 1, term: snap.term, sid: snap.sid, at: new Date().toISOString(), name: text(info.name, 200), items: snap.items, meta: snap.meta,
          payload: p ? { sid: p.sid, name: String(p.name || ''), termLabel: String(p.termLabel || ''), list: String(p.list || ''), summary: String(p.summary || '') } : null }));
        var made = attemptOf(snap.term);
        try { ledgerAdd(snap, made ? made.at : new Date().toISOString()); } catch (e2) { /* the warning is a courtesy: the send itself is already on record */ }
        return made;
      } catch (e) { return null; }
    }
    /* ---- the "already sent" ledger: what every dispatched send carried, kept apart from the receipt record ----
     * One small record per term: {v, entries: [{sid, at, fps}]}, a fingerprint for each dispatched line. Closing a receipt, starting a new cart and reloading never touch it, so Review
     * can keep warning about a line that already went (it would reach BigBoard a second time under a new request id). Entries older than 14 days are dropped. */
    var LEDGER_DAYS = 14;
    function fingerprint(it) {
      var s = JSON.stringify(it), h1 = 0x811c9dc5, h2 = 5381, i, c;
      for (i = 0; i < s.length; i++) { c = s.charCodeAt(i); h1 = Math.imul(h1 ^ c, (1 << 24) | 0x193) >>> 0; h2 = (Math.imul(h2, 33) ^ c) >>> 0; }
      return String(it.id) + ':' + h1.toString(36) + h2.toString(36);
    }
    function ledgerRead(term) {
      term = T(term);
      var raw = Util.store.get(KEYS.ledger + term), list = [], keep, old = Date.now() - LEDGER_DAYS * 24 * 60 * 60 * 1000;
      try { var o = raw ? JSON.parse(raw) : null; list = o && o.v === 1 && Array.isArray(o.entries) ? o.entries : []; } catch (e) { list = []; }
      keep = list.filter(function (en) { return en && typeof en.sid === 'string' && SID_RE.test(en.sid) && typeof en.at === 'string' && Date.parse(en.at) > old && Array.isArray(en.fps); });
      if (raw && keep.length !== list.length) { ledgerWrite(term, keep); }
      return keep;
    }
    function ledgerWrite(term, entries) {
      if (entries.length) { Util.store.set(KEYS.ledger + term, JSON.stringify({ v: 1, entries: entries })); } else { Util.store.del(KEYS.ledger + term); }
    }
    function ledgerAdd(snap, at) {
      var list = ledgerRead(snap.term);
      if (list.some(function (en) { return en.sid === snap.sid; })) { return; }
      list.push({ sid: snap.sid, at: at, fps: snap.items.map(fingerprint) });
      ledgerWrite(snap.term, list);
    }
    /* the cart's lines (default: the term's live ones) that match a line some earlier send carried: [{id, sid, at}], the newest send first */
    function alreadySent(term, items) {
      term = T(term);
      var list = ledgerRead(term).slice().sort(function (a, b) { return Date.parse(b.at) - Date.parse(a.at); }), out = [];
      (items || load(term).items).forEach(function (it) {
        var f = fingerprint(it), en = list.filter(function (e) { return e.fps.indexOf(f) >= 0; })[0];
        if (en) { out.push({ id: it.id, sid: en.sid, at: en.at }); }
      });
      return out;
    }
    /* the person closed the receipt of a send whose cart has moved on: the record goes, the live cart is untouched. Start a new cart (reset) clears it too. */
    function clearAttempt(term) { term = T(term); Util.store.del(KEYS.attempt + term); }
    /* the cart's lines grouped by course, in the order each course first appears: [{course, title, items}]. An offer of a course is a group of its own. */
    function groupsOf(items) {
      var out = [], by = {};
      items.forEach(function (it) {
        var k = it.kind === 'offer' ? 'offer\x01' + it.id : courseKey(it.course), g = by[k];
        if (!g) { g = by[k] = { course: it.course, title: it.title || '', items: [] }; out.push(g); }
        if (!g.title && it.title) { g.title = it.title; }
        g.items.push(JSON.parse(JSON.stringify(it)));
      });
      return out;
    }
    function groups(term) { return groupsOf(load(T(term)).items); }
    /* another tab changed a cart: the next read sees the new text (the memo is keyed by it); tell the badge and any open cart view */
    window.addEventListener('storage', function (ev) {
      var isAttempt = ev.key !== null && ev.key.indexOf(KEYS.attempt) === 0;
      if (ev.key !== null && ev.key.indexOf(KEYS.cart) !== 0 && !isAttempt) { return; }
      Bus.emit('cart', { term: ev.key === null ? null : ev.key.slice((isAttempt ? KEYS.attempt : KEYS.cart).length), reason: 'storage' });
    });
    return { items: items, count: count, get: get, add: add, addMany: addMany, latest: latest, update: update, remove: remove, clear: clearAll, meta: meta, setMeta: setMeta, undo: undo,
      canUndo: canUndo, undoLabel: undoLabel, check: check, checkWire: checkWire, holds: holds, holdsFor: holdsFor, ticketCounts: ticketCounts, holdText: HOLD_TEXT, sid: sid, lineCount: function (term) { return check(load(T(term)).items).total; }, describe: describe, offerText: offerText,
      review: review, cancelsClass: cancelsClass, cancelPointer: CANCEL_PTR, wire: wire, wireOf: wireOf, encode: encode, encodeOf: encodeOf, snapshot: snapshot, revision: revision, itemsRevision: itemsRevision, same: same, groupsOf: groupsOf, reset: reset, isSent: isSent, sent: sentOf, markSent: markSent, attempt: attemptOf, dispatched: dispatched, alreadySent: alreadySent, clearAttempt: clearAttempt, groups: groups, limits: function () { return { maxLines: LIMITS.MAX_LINES, maxPerCourse: LIMITS.MAX_PER_COURSE, maxPerTicket: LIMITS.MAX_ITEMS_PER_TICKET, maxTickets: LIMITS.MAX_TICKETS, maxCancels: LIMITS.MAX_CANCELS, maxScopes: LIMITS.MAX_SCOPES, undo: LIMITS.UNDO }; } };
  })();

  /* ======================================================================= 6  WIRE */
  /* "CORKBOARD-DATA v2 " + base64url(deflate-raw(UTF-8 JSON)), unpadded. Encoding is async (CompressionStream) and rejects when the
   * browser cannot compress: it never emits a v2 prefix over data that is not deflate-raw. */
  var Wire = (function () {
    function deflateRaw(bytes) {
      if (typeof CompressionStream === 'undefined') { return Promise.reject(new Error('This browser cannot pack the list. Use the Copy or Download option instead.')); }
      var stream = new Blob([bytes]).stream().pipeThrough(new CompressionStream('deflate-raw'));
      return new Response(stream).arrayBuffer().then(function (b) { return new Uint8Array(b); });
    }
    function inflateRaw(bytes) {
      if (typeof DecompressionStream === 'undefined') { return Promise.reject(new Error('This browser cannot unpack the list.')); }
      var stream = new Blob([bytes]).stream().pipeThrough(new DecompressionStream('deflate-raw'));
      return new Response(stream).arrayBuffer().then(function (b) { return new Uint8Array(b); });
    }
    function encodeWire(obj) {
      var bytes = new TextEncoder().encode(JSON.stringify(obj));
      return deflateRaw(bytes).then(function (z) { return DATA_PREFIX + Util.bytesToB64url(z); });
    }
    function decodeLine(line) {
      var s = String(line || ''), i = s.indexOf(DATA_PREFIX);
      if (i < 0) { return Promise.reject(new Error('That is not a CorkBoard v2 data line.')); }
      var payload = s.slice(i + DATA_PREFIX.length).split(/\s/)[0];
      return inflateRaw(Util.b64urlToBytes(payload)).then(function (bytes) { return JSON.parse(new TextDecoder().decode(bytes)); });
    }
    /* the readable list that goes above the data line in an email, a downloaded file or the web-app send: one numbered line per change, a course's lines together.
     * src is a term (the stored cart as it stands) or a snapshot (Cart.snapshot): checkout always passes the snapshot, so every artifact is built from one list.
     * name (optional) adds a "From:" line, for the email and the file; the web-app send carries the name as its own field.
     * withId puts "Request id: <sid>" on the first line, for the email, Copy and Download ONLY (the web app writes that line itself when it appends the row, so the POSTed list never has it). */
    function readable(src, name, withId) {
      var snap = Cart.snapshot(src || State.term), term = snap.term;
      var info = Data.termInfo(term), meta = snap.meta, out = [], n = 0;
      if (withId && snap.sid) { out.push('Request id: ' + snap.sid); }
      out.push('CorkBoard request for ' + (info ? info.label : term) + ': ' + Util.plural(snap.items.length, 'change'));
      if (name) { out.push('From: ' + name); }
      out.push('');
      Cart.groupsOf(snap.items).forEach(function (g) {
        g.items.forEach(function (it) {
          var d = Cart.describe(it);
          n += 1;
          if (it.kind === 'offer') { out.push(n + '. ' + Cart.offerText(it)); if (it.title) { out.push('   ' + it.title); } }
          else {
            out.push(n + '. ' + d.kindLabel + ': ' + d.title + (d.sub ? ' (' + d.sub + ')' : ''));
            if (d.modeled) { out.push('   ' + d.modeled); }
          }
          d.lines.forEach(function (l) { out.push('   ' + l.label + ': ' + (l.old ? l.old + ' -> ' : '') + l['new']); });
          if (d.note) { out.push('   Note: ' + d.note); }
        });
      });
      if (meta.urgent) { out.push('', 'Time sensitive: ' + (meta.why || 'yes')); }
      if (meta.msg) { out.push('', 'Message: ' + meta.msg); }
      return out.join('\n');
    }
    /* mailto fallback: readable list + data line; if that is too long for a mailto, the readable list + "attach the file"; else '' */
    function mailto(email, src, name) {
      var snap = Cart.snapshot(src || State.term), term = snap.term;
      var info = Data.termInfo(term), text = readable(snap, name, true);
      var pre = 'mailto:' + (email || '') + '?subject=' + encodeURIComponent('CorkBoard request (' + (info ? info.label : term) + ')') + '&body=';
      return Cart.encodeOf(snap).then(function (line) {
        var full = pre + encodeURIComponent(text + '\n\n' + line);
        if (full.length <= LIMITS.MAILTO_MAX) { return { url: full, includesData: true, line: line }; }
        /* too long for a mailto link: keep as much of the readable list as fits and ask them to attach the file */
        var ATTACH = '\n\n(The full list is in the file you downloaded. Please attach it.)';
        var plain = pre + encodeURIComponent(text + ATTACH);
        if (plain.length <= LIMITS.MAILTO_MAX) { return { url: plain, includesData: false, line: line }; }
        var lines = text.split('\n'), keep = lines[0];
        for (var i = 1; i < lines.length; i++) {
          if ((pre + encodeURIComponent(keep + '\n' + lines[i] + '\n...' + ATTACH)).length > LIMITS.MAILTO_MAX) { keep += '\n...'; break; }
          keep += '\n' + lines[i];
        }
        return { url: pre + encodeURIComponent(keep + ATTACH), includesData: false, line: line };
      }, function () { return { url: '', includesData: false, line: '' }; });
    }
    /* the only place Send may post to: our own Apps Script web app, https://script.google.com/macros/s/<id>/exec */
    var WEBAPP_RE = /^https:\/\/script\.google\.com\/macros\/s\/[A-Za-z0-9_-]+\/exec$/;
    function validWebappUrl(u) { return typeof u === 'string' && WEBAPP_RE.test(u); }
    return { encodeWire: encodeWire, decodeLine: decodeLine, readable: readable, mailto: mailto, validWebappUrl: validWebappUrl };
  })();

  /* ======================================================================= 6b  TRANSPORT */
  /* Sending. Transport.send is the ONE function that sends: it posts the list to our own Apps Script web app (manifest.form.webapp_url) as a top-level form
   * navigation into a new tab, with the fields sid, name, term, list (the readable list, a blank line, then the CORKBOARD-DATA v2 line) and summary
   * (JSON {courses, lines}). No fetch and no XHR: the page never reads the answer, so all it can know is that the form was handed to a new tab. The person
   * signs in to Google in that tab, so the verified email comes from Google and never from this page. Without a valid web-app address (absent, or not
   * https://script.google.com/macros/s/<id>/exec) there is no send, and the checkout offers the email fallback instead (Transport.fallback). */
  var Transport = (function () {
    var CELL_MAX = 49000;        /* one Google Sheets cell holds 50,000 characters, and the whole list lands in one cell */
    var BYTES_MAX = 64 * 1024;   /* the web app refuses a list larger than this */
    var NAME_MAX = 200;
    /* the web-app address from the manifest if it is the one place a send may go, else '' */
    function url() { var m = Data.manifest(), f = m && m.form; return f && Wire.validWebappUrl(f.webapp_url) ? f.webapp_url : ''; }
    /* the manifest names an address that is not ours to post to (a typo, or someone else's script): worth saying, not worth sending to */
    function urlRejected() { var m = Data.manifest(), f = m && m.form; return !!(f && f.webapp_url && !Wire.validWebappUrl(f.webapp_url)); }
    function cleanName(raw) { return String(raw === null || raw === undefined ? '' : raw).replace(/\s+/g, ' ').trim(); }
    /* why a name cannot be sent, or '': the web app refuses an empty name, one over 200 characters, and one that starts like a spreadsheet formula */
    function nameProblem(raw) {
      var n = cleanName(raw);
      if (!n) { return 'Type your full name so BigBoard knows who this is from.'; }
      if (n.length > NAME_MAX) { return 'That name is too long. Use up to ' + NAME_MAX + ' characters.'; }
      if (/^[=+\-@]/.test(n)) { return 'Start your name with a letter.'; }
      return '';
    }
    function termLabel(term) { var i = Data.termInfo(term); return i ? i.label : term; }
    function summary(src) {
      var items = Cart.snapshot(src || State.term).items, seen = {}, courses = [];
      items.forEach(function (it) { if (it.course && !seen[it.course]) { seen[it.course] = 1; courses.push(it.course); } });
      return { courses: courses, lines: Cart.check(items).total };
    }
    /* said when the stored cart is no longer the list that was reviewed: nothing leaves, and the person goes back to Review */
    var CHANGED = 'The list changed after you reviewed it, so nothing was sent. Review the changes again, then send.';
    /* why this list cannot be sent as it stands, or '' */
    function listProblem(p) {
      if (p.chars > CELL_MAX || p.bytes > BYTES_MAX) { return 'This list is too long for one send. Send part of it now and the rest in another send.'; }
      return '';
    }
    /* everything about the send except the person's name. Async, because the data line is compressed. The submission id is the one in the data line,
     * so the posted sid and the sid inside the cart JSON can never differ. */
    function prepare(src) {
      var snap = Cart.snapshot(src || State.term), term = snap.term, items = snap.items;
      if (!items.length) { return Promise.reject(new Error('The cart is empty.')); }
      var lim = Cart.check(items);
      if (!lim.ok) { return Promise.reject(new Error(lim.problems[0].message)); }
      var hold = Cart.holdsFor(items)[0];
      if (hold) { return Promise.reject(new Error(Cart.holdText + ' (' + hold.course + ' has ' + hold.count + ' of ' + hold.max + '.)')); }
      var w = Cart.wireOf(snap), text = Wire.readable(snap), sum = JSON.stringify(summary(snap));
      return Wire.encodeWire(w).then(function (line) {
        var list = text + '\n\n' + line;
        return { sid: snap.sid, rev: snap.rev, term: term, termLabel: termLabel(term), list: list, line: line, summary: sum, chars: list.length, bytes: new TextEncoder().encode(list).length };
      });
    }
    /* The hidden form that is the send: POST to the web app, into a new tab. visible adds a plain submit button (for "nothing opened" and "Send again"). */
    function form(p, o) {
      o = o || {};
      var f = h('form', { method: 'post', action: o.action || url(), target: o.target || '_blank', 'accept-charset': 'utf-8', 'class': o.visible ? 'co-form' : null, hidden: o.visible ? null : true });
      [['sid', p.sid], ['name', p.name], ['term', p.termLabel], ['list', p.list], ['summary', p.summary]].forEach(function (kv) { f.appendChild(h('input', { type: 'hidden', name: kv[0], value: kv[1] })); });
      if (o.visible) { f.appendChild(h('button', { type: 'submit', 'class': 'btn' + (o.cls ? ' ' + o.cls : ''), text: o.text || 'Open the send page' })); }
      return f;
    }
    function shut(win) { try { if (win) { win.close(); } } catch (e) { /* ignore */ } }
    /* send({term, name, prepared}) -> Promise of one of
     *   {ok: true,  mode: 'sent', sid}        the form went into a new tab. The page cannot see the answer, so the caller treats the cart as sent.
     *   {ok: false, mode: 'blocked', payload} the browser would not open the new tab: nothing was sent, and payload builds a plain button that does it
     *   {ok: false, mode: 'fallback', reason} no valid web-app address ('absent' or 'invalid'): nothing was sent
     *   {ok: false, mode: 'invalid', message} the name or the list cannot be sent as it is
     *   {ok: false, mode: 'changed', message} the stored cart is no longer the snapshot that was reviewed: nothing was sent (checked before the tab opens and again right before the form goes)
     * Right before the form goes, the send is put on record (Cart.dispatched): the snapshot and the payload, apart from the live cart.
     * Call it straight from the click: the tab is opened before anything is awaited, so the browser counts it as the person's own action, and "no tab"
     * is a real answer instead of a guess. snap is the reviewed list (Cart.snapshot); prepared (from prepare) is used when it was built from that snapshot, otherwise the list is built
     * here from the same snapshot, never from the live cart. */
    function send(o) {
      o = o || {};
      var name = cleanName(o.name), action = url(), win = null;
      if (!action) { return Promise.resolve({ ok: false, mode: 'fallback', reason: urlRejected() ? 'invalid' : 'absent' }); }
      var bad = nameProblem(name);
      if (bad) { return Promise.resolve({ ok: false, mode: 'invalid', message: bad }); }
      /* everything that goes out is built from this one snapshot (the reviewed list, or the stored cart as it stands when none is given), never from the live cart */
      var snap = Cart.snapshot(o.snap || o.term || State.term);
      if (!Cart.same(snap)) { return Promise.resolve({ ok: false, mode: 'changed', message: CHANGED }); }
      var tab = 'cork-send-' + Date.now().toString(36);
      try { win = window.open('', tab); } catch (e) { win = null; }
      if (win) { try { win.opener = null; } catch (e2) { /* ignore */ } }
      var ready = o.prepared && o.prepared.rev === snap.rev && o.prepared.sid === snap.sid ? Promise.resolve(o.prepared) : prepare(snap);
      return ready.then(function (p0) {
        var p = Object.assign({}, p0, { name: name }), why = listProblem(p);
        if (why) { shut(win); return { ok: false, mode: 'invalid', message: why }; }
        /* the last look before anything leaves: encoding is asynchronous, so the stored cart must still be the very list this payload was built from */
        if (!Cart.same(snap)) { shut(win); return { ok: false, mode: 'changed', message: CHANGED }; }
        if (!win) { return { ok: false, mode: 'blocked', payload: p }; }
        var f = form(p, { target: tab, action: action });
        document.body.appendChild(f);
        Cart.dispatched(snap, { name: name, payload: p });        /* on record before the POST leaves: a later change to the cart can never make this send "not sent" */
        f.submit();
        window.setTimeout(function () { if (f.parentNode) { f.parentNode.removeChild(f); } }, 2000);
        return { ok: true, mode: 'sent', sid: p.sid, payload: p };
      }, function (err) { shut(win); return { ok: false, mode: 'invalid', message: String(err && err.message ? err.message : err) }; });
    }
    /* the email fallback: {contact, mailto, includesData, packed, text, filename}. The mailto carries the readable list and the data line (or the readable list
     * and "attach the file" when that is too long for a link); text is the whole list for Copy and Download. */
    function fallback(src, name) {
      var snap = Cart.snapshot(src || State.term), term = snap.term;
      name = cleanName(name);
      var contact = Data.contactEmail();
      return Wire.mailto(contact, snap, name).then(function (m) {
        /* Copy, Download and the email start with the request id; the POSTed list does not (the web app writes it) */
        var text = Wire.readable(snap, name, true) + (m.line ? '\n\n' + m.line : '');
        return { contact: contact, mailto: contact ? m.url : '', includesData: m.includesData, packed: !!m.line, text: text, filename: 'corkboard-' + term + '.txt', sid: snap.sid, rev: snap.rev };
      });
    }
    return { url: url, urlRejected: urlRejected, changedText: CHANGED, cleanName: cleanName, nameProblem: nameProblem, summary: summary, listProblem: listProblem, prepare: prepare, form: form, send: send, fallback: fallback,
      limits: { cell: CELL_MAX, bytes: BYTES_MAX, name: NAME_MAX } };
  })();

  /* ======================================================================= 7  PURE */
  /* Carried over from the first site, behaviour unchanged: calendar export and the free-room search. */
  var Pure = (function () {
    var pad2 = Util.pad2, toMin = Util.toMin, parseDate = Util.parseDate, dayList = Util.dayList;
    var ICS_DAY = { M: 'MO', T: 'TU', W: 'WE', R: 'TH', F: 'FR', S: 'SA', U: 'SU' };
    var TZID = 'America/Indiana/Indianapolis';

  function dayKey(d) {
    if (typeof d === 'number') { return ['', 'M', 'T', 'W', 'R', 'F', 'S', 'U'][d] || ''; }
    var s = String(d).toLowerCase();
    if (/^th/.test(s) || s === 'r') { return 'R'; }
    if (/^mo/.test(s) || s === 'm') { return 'M'; }
    if (/^tu/.test(s) || s === 't') { return 'T'; }
    if (/^we/.test(s) || s === 'w') { return 'W'; }
    if (/^fr/.test(s) || s === 'f') { return 'F'; }
    if (/^sa/.test(s) || s === 's') { return 'S'; }
    if (/^su/.test(s) || s === 'u') { return 'U'; }
    return '';
  }
  function approxStart(code) {
    var m = /^([A-Z]+)-(\d{4})$/.exec(code || ''), y = m ? +m[2] : new Date().getFullYear(), p = m ? m[1] : '';
    if (p === 'SP') { return { d: new Date(y, 0, 10), weeks: 15 }; }
    if (p === 'SU') { return { d: new Date(y, 4, 10), weeks: 8 }; }
    if (p === 'FA') { return { d: new Date(y, 7, 23), weeks: 15 }; }
    return { d: new Date(), weeks: 15 };
  }
  function icsEscape(s) { return String(s).replace(/\\/g, '\\\\').replace(/;/g, '\\;').replace(/,/g, '\\,').replace(/\n/g, '\\n'); }
  function ymd(d) { return d.getFullYear() + pad2(d.getMonth() + 1) + pad2(d.getDate()); }
  var VTIMEZONE = ['BEGIN:VTIMEZONE', 'TZID:' + TZID,
    'BEGIN:STANDARD', 'DTSTART:19701101T020000', 'TZOFFSETFROM:-0400', 'TZOFFSETTO:-0500', 'TZNAME:EST', 'RRULE:FREQ=YEARLY;BYMONTH=11;BYDAY=1SU', 'END:STANDARD',
    'BEGIN:DAYLIGHT', 'DTSTART:19700308T020000', 'TZOFFSETFROM:-0500', 'TZOFFSETTO:-0400', 'TZNAME:EDT', 'RRULE:FREQ=YEARLY;BYMONTH=3;BYDAY=2SU', 'END:DAYLIGHT', 'END:VTIMEZONE'];
  function nthSunday(y, m, n) { var d = new Date(Date.UTC(y, m, 1)); var off = (7 - d.getUTCDay()) % 7; return 1 + off + (n - 1) * 7; }
  function easternOffset(y, m, d) {
    var k = y * 10000 + m * 100 + d;
    return k >= y * 10000 + 2 * 100 + nthSunday(y, 2, 2) && k < y * 10000 + 10 * 100 + nthSunday(y, 10, 1) ? 4 : 5;
  }
  function icsUntil(d) {
    var off = easternOffset(d.getFullYear(), d.getMonth(), d.getDate());
    var u = new Date(Date.UTC(d.getFullYear(), d.getMonth(), d.getDate(), 23 + off, 59, 59));
    return u.getUTCFullYear() + pad2(u.getUTCMonth() + 1) + pad2(u.getUTCDate()) + 'T' + pad2(u.getUTCHours()) + pad2(u.getUTCMinutes()) + pad2(u.getUTCSeconds()) + 'Z';
  }
  function buildIcs(c, termCode, now) {
    var s = parseDate(c.sis && c.sis.start_date), e = parseDate(c.sis && c.sis.end_date), approx = false, weeks = 15;
    if (!s) { var a = approxStart(termCode); s = a.d; weeks = a.weeks; approx = true; }
    var stamp = now.getUTCFullYear() + pad2(now.getUTCMonth() + 1) + pad2(now.getUTCDate()) + 'T' + pad2(now.getUTCHours()) + pad2(now.getUTCMinutes()) + '00Z';
    var out = ['BEGIN:VCALENDAR', 'VERSION:2.0', 'PRODID:-//Corkboard//Biology scheduling//EN', 'CALSCALE:GREGORIAN'].concat(VTIMEZONE);
    var any = false;
    c.meetings.forEach(function (m, idx) {
      var days = dayList(m.days), st = toMin(m.start), en = toMin(m.end);
      if (!days.length || st === null || en === null) { return; }
      var first = new Date(s.getFullYear(), s.getMonth(), s.getDate());
      for (var g = 0; g < 7 && days.indexOf(['U', 'M', 'T', 'W', 'R', 'F', 'S'][first.getDay()]) < 0; g++) { first.setDate(first.getDate() + 1); }
      var rule = 'FREQ=WEEKLY;BYDAY=' + days.map(function (d) { return ICS_DAY[d]; }).join(',');
      rule += e ? ';UNTIL=' + icsUntil(e) : ';COUNT=' + (weeks * days.length);
      any = true;
      out.push('BEGIN:VEVENT', 'UID:corkboard-' + (termCode || 'x') + '-' + c.class_nbr + '-' + idx + '@corkboard',
        'DTSTAMP:' + stamp, 'DTSTART;TZID=' + TZID + ':' + ymd(first) + 'T' + pad2(Math.floor(st / 60)) + pad2(st % 60) + '00',
        'DTEND;TZID=' + TZID + ':' + ymd(first) + 'T' + pad2(Math.floor(en / 60)) + pad2(en % 60) + '00', 'RRULE:' + rule,
        'SUMMARY:' + icsEscape(c.course + ' ' + c.title + (c.component ? ' (' + c.component + ')' : '')));
      if (m.room) { out.push('LOCATION:' + icsEscape(m.room)); }
      out.push('DESCRIPTION:' + icsEscape('Class number ' + c.class_nbr + ', section ' + c.section), 'END:VEVENT');
    });
    out.push('END:VCALENDAR');
    return { text: out.join('\r\n') + '\r\n', approx: approx, any: any };
  }

  /* ---------- free rooms ---------- */
  function freeRooms(index, q) {
    var s = toMin(q.start), e = toMin(q.end), days = q.days.map(dayKey).filter(Boolean);
    var res = { free: [], close: [] };
    if (s === null || e === null || e <= s || !days.length) { return res; }
    (index.rooms || []).forEach(function (r) {
      if (q.seats && r.seats < q.seats) { return; }
      if (q.building && r.building !== q.building) { return; }
      var busy = [];
      days.forEach(function (d) {
        var hit = ((index.busy || {})[r.id] || []).some(function (b) { return dayKey(b[0]) === d && b[1] < e && b[2] > s; });
        if (hit) { busy.push(d); }
      });
      if (!busy.length) { res.free.push(r); } else if (busy.length === 1 && days.length > 1) { res.close.push({ room: r, busyDay: busy[0] }); }
    });
    res.free.sort(function (a, b) { return (a.seats - b.seats) || a.label.localeCompare(b.label); });
    res.close.sort(function (a, b) { return (a.room.seats - b.room.seats) || a.room.label.localeCompare(b.room.label); });
    return res;
  }

    return { dayKey: dayKey, approxStart: approxStart, buildIcs: buildIcs, icsUntil: icsUntil, freeRooms: freeRooms };
  })();

  /* ======================================================================= 8  UI */
  var UI = (function () {
    var s = Util.s;
    var ICONS = {
      mail: [['rect', { x: 3, y: 5, width: 18, height: 14, rx: 2 }], ['path', { d: 'M3 7l9 6 9-6' }]],
      back: [['path', { d: 'M15 5l-7 7 7 7' }]],
      x: [['path', { d: 'M6 6l12 12M18 6L6 18' }]],
      check: [['path', { d: 'M5 12l5 5 9-10' }]],
      chev: [['path', { d: 'M9 6l6 6-6 6' }]],
      undo: [['path', { d: 'M9 14L4 9l5-5' }], ['path', { d: 'M4 9h10a6 6 0 0 1 0 12h-3' }]],
      list: [['path', { d: 'M8 6h12M8 12h12M8 18h12M4 6h.01M4 12h.01M4 18h.01' }]],
      week: [['rect', { x: 3, y: 3, width: 18, height: 18, rx: 2 }], ['path', { d: 'M3 9h18M9 3v18M15 3v18' }]],
      filter: [['path', { d: 'M4 6h10M18 6h2M4 12h4M12 12h8M4 18h12M20 18h0' }], ['circle', { cx: 16, cy: 6, r: 2 }], ['circle', { cx: 10, cy: 12, r: 2 }], ['circle', { cx: 18, cy: 18, r: 2 }]],
      down: [['path', { d: 'M6 9l6 6 6-6' }]],
      lock: [['rect', { x: 5, y: 11, width: 14, height: 9, rx: 2 }], ['path', { d: 'M8 11V8a4 4 0 0 1 8 0v3' }]],
      warn: [['path', { d: 'M12 4l9 16H3z' }], ['path', { d: 'M12 10v4M12 17.5h.01' }]]
    };
    /* stroked icon that follows the text colour; decorative unless a label is given */
    function icon(name, size, label) {
      var svg = s('svg', { width: size || 20, height: size || 20, viewBox: '0 0 24 24', fill: 'none', stroke: 'currentColor', 'stroke-width': 2.2,
        'stroke-linecap': 'round', 'stroke-linejoin': 'round', 'class': 'icon' });
      if (label) { svg.setAttribute('role', 'img'); svg.setAttribute('aria-label', label); } else { svg.setAttribute('aria-hidden', 'true'); }
      (ICONS[name] || []).forEach(function (n) { svg.appendChild(s(n[0], n[1])); });
      return svg;
    }
    /* placeholder logo: a corkboard with sticky notes and pins */
    function logo() {
      return s('svg', { 'class': 'cblogo', width: 30, height: 26, viewBox: '0 0 30 26', 'aria-hidden': 'true', focusable: 'false' }, [
        s('rect', { x: 1, y: 1, width: 28, height: 24, rx: 2, fill: '#c39b68', stroke: '#6f4a2a', 'stroke-width': 2 }),
        s('rect', { x: 5, y: 5, width: 9, height: 8, fill: '#f5d96b', transform: 'rotate(-4 9 9)' }),
        s('rect', { x: 16, y: 8, width: 9, height: 9, fill: '#f4a9a0', transform: 'rotate(5 20 12)' }),
        s('rect', { x: 8, y: 15, width: 8, height: 6, fill: '#9bd36b', transform: 'rotate(-2 12 18)' }),
        s('circle', { cx: 9, cy: 5, r: 1.8, fill: '#d8343a' }),
        s('circle', { cx: 20, cy: 8, r: 1.8, fill: '#d8343a' })
      ]);
    }
    function btn(o) {
      var el = h('button', { type: o.type || 'button', 'class': 'btn' + (o.cls ? ' ' + o.cls : ''), onclick: o.onclick, title: o.title, 'aria-label': o.ariaLabel,
        disabled: o.disabled ? true : null, 'aria-describedby': o.describedBy });
      if (o.icon) { el.appendChild(icon(o.icon)); }
      if (o.text) { el.appendChild(document.createTextNode(o.text)); }
      return el;
    }
    function link(o) {
      var el = h('a', { href: o.href, 'class': (o.btn === false ? '' : 'btn ') + (o.cls || ''), title: o.title, 'aria-label': o.ariaLabel });
      if (o.icon) { el.appendChild(icon(o.icon)); }
      if (o.text) { el.appendChild(document.createTextNode(o.text)); }
      return el;
    }
    /* a paper note on the board. opts: {cls, tape: bool, pin: bool, tag: element name, tilt: bool} */
    function note(opts, kids) {
      opts = opts || {};
      var el = h(opts.tag || 'section', { 'class': 'note' + (opts.pin ? ' pinned' : '') + (opts.tilt ? ' tilt' : '') + (opts.cls ? ' ' + opts.cls : ''), id: opts.id });
      if (opts.tape) { el.appendChild(h('span', { 'class': 'tape', 'aria-hidden': 'true' })); }
      return Util.append(el, kids);
    }
    /* every board starts with one of these: an h1, a one-line lead, optional extra content */
    function titleNote(title, lead, opts) {
      opts = opts || {};
      return note({ cls: 'titlenote' + (opts.cls ? ' ' + opts.cls : ''), tape: opts.tape, tilt: true }, [h('h1', { text: title, id: 'page-title' }), lead ? h('p', { 'class': 'lead', text: lead }) : null, opts.extra]);
    }
    function back(href, text) { return h('a', { 'class': 'back', href: href || '#/' }, [icon('back'), text || 'Back to the menu']); }
    function badge(n, label) { return h('span', { 'class': 'badge', text: String(n), 'aria-label': label || null }); }
    function termStatus(code) {
      var t = Data.termInfo(code);
      if (!t) { return { cls: 'ro', head: 'Unknown term', text: '', more: '' }; }
      var closes = t.requests_close ? Util.fmtDate(t.requests_close) : '';
      if (t.status === 'open') {
        return { cls: 'open', open: true, head: 'Open for requests', text: closes ? 'Requests close ' + closes + '. ' : '', more: 'Everything you add goes into one cart. ' };
      }
      var opens = Data.keyDates(code, /requests open/i)[0];
      if (t.requests_close && t.requests_close >= Util.todayIso()) {
        return { cls: 'ro', head: 'Not open yet', text: (opens ? 'Requests open ' + Util.fmtDate(opens.date) + ' and close ' + closes : 'Requests close ' + closes) + '. ', more: 'You can browse what is scheduled. ' };
      }
      return { cls: 'ro', head: 'View only', text: 'This term is under way or finished. ', more: 'You can look at the Master schedule and open rooms, but not request changes here. ' };
    }
    /* the one-line status under the page title */
    function termNote(code) {
      code = code || State.term;
      var st = termStatus(code), info = Data.termInfo(code);
      return h('div', { 'class': 'termnote ' + st.cls, role: 'status' }, [h('b', { text: (info ? info.label : code) + ': ' + st.head + ' ' }),
        h('span', null, [st.text, h('span', { 'class': 'tn-more', text: st.more }), 'See the ', h('a', { href: Router.href('calendar'), text: 'Calendar' }), '.'])]);
    }
    /* shown wherever request actions are turned off for a view-only term */
    function viewOnly() {
      var info = Data.termInfo(State.term);
      return h('div', { 'class': 'warn', role: 'note' }, [h('span', null, [h('b', { text: (info ? info.label : 'This term') + ' is view-only. ' }),
        'Requests are turned off here. You can still look at the Master schedule, rooms and the Calendar. To ask for a change, pick a term that is open for requests in the Term list at the top.'])]);
    }
    function announce(msg) { var l = document.getElementById('live'); if (l) { l.textContent = ''; window.setTimeout(function () { l.textContent = msg; }, 30); } }
    var FOCUSABLE = 'a[href],button:not([disabled]),input:not([disabled]),select:not([disabled]),textarea:not([disabled]),[tabindex]:not([tabindex="-1"])';
    /* ---- one stack of modal layers (a drawer, a pop-up on top of a drawer, ...). Only the top layer handles the keyboard: Escape closes just
     * that layer, Tab is kept inside it, the layer beneath is inert, and the board is released only when the stack is empty. ---- */
    var layers = [];
    function setInert(el, on) {
      if (!el) { return; }
      if (on) { el.setAttribute('inert', ''); el.setAttribute('aria-hidden', 'true'); } else { el.removeAttribute('inert'); el.removeAttribute('aria-hidden'); }
    }
    function onLayerKey(ev) {
      var top = layers[layers.length - 1];
      if (!top) { return; }
      if (ev.key === 'Escape') { ev.preventDefault(); ev.stopPropagation(); top.close(); return; }
      if (ev.key !== 'Tab') { return; }
      var box = top.box, items = Array.prototype.slice.call(box.querySelectorAll(FOCUSABLE)).filter(function (n) { return n.offsetParent !== null || n === document.activeElement; });
      if (!items.length) { ev.preventDefault(); box.focus(); return; }
      var first = items[0], last = items[items.length - 1], at = document.activeElement;
      if (ev.shiftKey && (at === first || at === box || !box.contains(at))) { ev.preventDefault(); last.focus(); }
      else if (!ev.shiftKey && (at === last || !box.contains(at))) { ev.preventDefault(); first.focus(); }
    }
    function restoreFocus(L) {
      var t = L.prev;
      if (!t || t === document.body || !document.documentElement.contains(t)) { t = L.opts.returnTo ? L.opts.returnTo() : null; }
      if (t && t.focus) { t.focus(); }
    }
    /* overlay > box: the box is the dialog. opts: {onClose, returnTo: () => Element (when the opener was repainted), focus: Element} */
    function openLayer(overlay, box, opts) {
      var L = { overlay: overlay, box: box, opts: opts, prev: document.activeElement, done: false };
      L.close = function (silent) {
        if (L.done) { return; }
        L.done = true;
        var i = layers.indexOf(L);
        if (i >= 0) { layers.splice(i, 1); }
        if (overlay.parentNode) { overlay.parentNode.removeChild(overlay); }
        if (layers.length) { setInert(layers[layers.length - 1].overlay, false); }
        else { document.removeEventListener('keydown', onLayerKey, true); setInert(document.getElementById('board'), false); document.documentElement.classList.remove('layer-open'); }
        if (silent !== false) { restoreFocus(L); }
        if (opts.onClose) { opts.onClose(); }
      };
      overlay.appendChild(box);
      overlay.addEventListener('mousedown', function (ev) { if (ev.target === overlay) { L.close(); } });
      if (layers.length) { setInert(layers[layers.length - 1].overlay, true); }
      else { document.addEventListener('keydown', onLayerKey, true); setInert(document.getElementById('board'), true); document.documentElement.classList.add('layer-open'); }
      layers.push(L);
      document.body.appendChild(overlay);
      (opts.focus || box).focus();
      return L;
    }
    /* a route or term change leaves no overlay behind */
    function closeLayers() { while (layers.length) { layers[layers.length - 1].close(false); } }
    /* A modal pop-up: focus moves in and is trapped, Escape and the backdrop close it, focus returns to where it was. The pin sits on the box
     * and the body scrolls inside it, so the pin is never clipped.
     * dialog({title, sub, body: Node|Node[], closeText, xClose, onClose, cls}) -> {close(), el} */
    function dialog(opts) {
      var id = Util.uid('dlg'), L = null;
      var overlay = h('div', { 'class': 'overlay' });
      var foot = h('div', { 'class': 'dialog-foot' });
      var head = h('div', { 'class': 'dialog-head' }, [h('div', { 'class': 'dh-t' }, [h('h2', { id: id + '-t', text: opts.title }), opts.sub ? h('p', { 'class': 'dh-sub mono', text: opts.sub }) : null]),
        opts.xClose ? btn({ icon: 'x', ariaLabel: 'Close', cls: 'dh-x', onclick: function () { L.close(); } }) : null]);
      var bodyEl = h('div', { 'class': 'dialog-body' }, opts.body);
      /* a long body is a labelled, focusable scroll region, so the keyboard can scroll it (Page Down, arrows) from the moment the pop-up opens */
      if (opts.scroll) { bodyEl.setAttribute('tabindex', '0'); bodyEl.setAttribute('role', 'region'); bodyEl.setAttribute('aria-labelledby', id + '-t'); }
      var box = h('div', { 'class': 'dialog note pinned' + (opts.cls ? ' ' + opts.cls : ''), role: 'dialog', 'aria-modal': 'true', 'aria-labelledby': id + '-t', tabindex: '-1' }, [head, bodyEl, foot]);
      foot.appendChild(btn({ text: opts.closeText || 'Close', cls: 'primary', onclick: function () { L.close(); } }));
      var first = null;
      L = openLayer(overlay, box, { onClose: opts.onClose, returnTo: opts.returnTo, focus: null });
      first = opts.scroll ? bodyEl : (bodyEl.querySelector(FOCUSABLE) || foot.querySelector('button'));
      (first || box).focus();
      return { close: L.close, el: box };
    }
    /* A side drawer (a bottom sheet on a phone). The box is focused when it opens, so a screen reader reads its title first.
     * drawer({title, sub, body, foot, cls, onClose, returnTo}) -> {close(), el, setContent({title, sub, body, foot})} */
    function drawer(opts) {
      var id = Util.uid('drw'), L = null;
      var overlay = h('div', { 'class': 'overlay drawer-wrap' });
      var title = h('h2', { id: id + '-t', text: opts.title }), sub = h('p', { 'class': 'dh-sub mono', text: opts.sub || '' });
      var bodyEl = h('div', { 'class': 'dr-body' }, opts.body), footEl = h('div', { 'class': 'dr-foot' }, opts.foot);
      var x = btn({ icon: 'x', text: 'Close', cls: 'dr-x', onclick: function () { L.close(); } });
      var box = h('aside', { 'class': 'drawer note pinned' + (opts.cls ? ' ' + opts.cls : ''), role: 'dialog', 'aria-modal': 'true', 'aria-labelledby': id + '-t', tabindex: '-1' },
        [h('div', { 'class': 'dr-head' }, [h('div', { 'class': 'dh-t' }, [title, sub]), x]), bodyEl, footEl]);
      L = openLayer(overlay, box, { onClose: opts.onClose, returnTo: opts.returnTo });
      return { close: L.close, el: box, body: bodyEl, setContent: function (o) {
        title.textContent = o.title; sub.textContent = o.sub || '';
        Util.clear(bodyEl); Util.append(bodyEl, o.body); Util.clear(footEl); Util.append(footEl, o.foot);
        bodyEl.scrollTop = 0;
      } };
    }
    return { icon: icon, logo: logo, btn: btn, link: link, note: note, titleNote: titleNote, back: back, badge: badge, termStatus: termStatus, termNote: termNote,
      viewOnly: viewOnly, announce: announce, dialog: dialog, drawer: drawer, closeLayers: closeLayers, layerCount: function () { return layers.length; } };
  })();

  /* ======================================================================= 9  SHELL */
  /* The header (brand, term picker, jump links, envelope, cart) is built once; the cart badge and term picker are kept in sync by events. */
  var Shell = (function () {
    var els = {};
    function mailHref() { return 'mailto:' + (Data.contactEmail() || '') + '?subject=Corkboard%20question'; }
    function mount() {
      els.head = document.getElementById('head'); els.main = document.getElementById('main');
      Util.clear(els.head);
      /* the skip link must not touch the hash: the hash is the route */
      var skip = document.querySelector('.skip');
      if (skip && !skip.getAttribute('data-bound')) {
        skip.setAttribute('data-bound', '1');
        skip.addEventListener('click', function (ev) { ev.preventDefault(); els.main.focus(); });
      }
      var select = h('select', { id: 'term', 'class': 'termsel', onchange: function () { Cork.setTerm(select.value); } },
        Data.terms().map(function (t) { return h('option', { value: t.code, text: t.label }); }));
      els.select = select;
      els.tag = h('span', { 'class': 'tag soft termtag', text: 'View only', hidden: true });
      els.badge = h('span', { 'class': 'badge', 'aria-hidden': 'true', text: '0' });
      els.cart = h('a', { 'class': 'btn cartbtn', href: '#/checkout' }, [UI.icon('list', 22), h('span', { 'class': 'cartlbl', text: 'Cart of changes' }), els.badge]);
      els.jump = h('nav', { 'class': 'jump', 'aria-label': 'Quick links' }, [UI.link({ href: Router.href('master'), text: 'Master schedule' }), UI.link({ href: Router.href('rooms'), text: 'Rooms' }), UI.link({ href: Router.href('calendar'), text: 'Calendar' })]);
      Array.prototype.forEach.call(els.jump.children, function (a, i) { a.setAttribute('data-route', ['master', 'rooms', 'calendar'][i]); });
      Util.append(els.head, [
        h('a', { 'class': 'brand', href: '#/', 'aria-label': BRAND + ' home' }, [UI.logo(), BRAND]),
        h('span', { 'class': 'sub', text: 'Biology faculty' }),
        h('div', { 'class': 'termpick' }, [h('label', { 'class': 'termlbl', 'for': 'term', text: 'Term' }), select, els.tag]),
        els.jump,
        h('span', { 'class': 'sp' }),
        h('a', { 'class': 'btn mailbtn', href: mailHref(), title: 'Email a question', 'aria-label': 'Email a question' }, [UI.icon('mail', 16)]),
        els.cart
      ]);
      sync();
      Bus.on('cart', paintBadge);
      Bus.on('term', sync);
      Bus.on('route', paintJump);
    }
    /* the quick link of the page you are on is marked, for a screen reader (aria-current) and by sight (app.css) */
    function paintJump(cur) {
      if (!els.jump) { return; }
      Array.prototype.forEach.call(els.jump.querySelectorAll('a'), function (a) { if (cur && a.getAttribute('data-route') === cur.name) { a.setAttribute('aria-current', 'page'); } else { a.removeAttribute('aria-current'); } });
    }
    function paintBadge() {
      if (!els.badge) { return; }
      var n = State.term ? Cart.count(State.term) : 0;
      els.badge.textContent = String(n);
      els.cart.setAttribute('aria-label', 'Cart of changes, ' + Util.plural(n, 'change'));
    }
    function sync() {
      if (!els.select) { return; }
      els.select.value = State.term;
      var open = Data.isOpen(State.term);
      els.tag.hidden = open;
      document.body.setAttribute('data-term-status', open ? 'open' : 'view');
      paintBadge();
    }
    function setRoute(name) { document.body.setAttribute('data-route', name); }
    function mountPage(nodes, title, opts) {
      opts = opts || {};
      Util.clear(els.main || document.getElementById('main'));
      Util.append(els.main || document.getElementById('main'), nodes);
      document.title = title && title !== BRAND ? title + ' · ' + BRAND : BRAND + ': Biology scheduling';
      UI.announce(title || BRAND);
      if (!opts.keepFocus) { (els.main || document.getElementById('main')).focus({ preventScroll: true }); window.scrollTo(0, 0); }
    }
    /* a page we can show before (or without) the manifest */
    function fatal(err) {
      var head = document.getElementById('head'), main = document.getElementById('main');
      if (head && !head.firstChild) { Util.append(head, [h('a', { 'class': 'brand', href: '#/' }, [UI.logo(), BRAND]), h('span', { 'class': 'sub', text: 'Biology faculty' })]); }
      Util.clear(main);
      Util.append(main, [UI.titleNote('CorkBoard could not load', 'The schedule data did not arrive. Check your connection and try again.',
        { extra: h('p', { 'class': 'muted', text: String(err && err.message ? err.message : err) }) }),
        h('p', null, [UI.btn({ text: 'Try again', cls: 'primary', onclick: function () { window.location.reload(); } })])]);
      document.title = 'CorkBoard could not load';
    }
    return { mount: mount, sync: sync, paintBadge: paintBadge, setRoute: setRoute, mountPage: mountPage, fatal: fatal, mailHref: mailHref };
  })();

  /* ======================================================================= 10  ROUTER */
  /* Hash routes. #/  #/search?mode=edit|add|remove  #/checkout  #/offer  #/grid (the Master schedule; #/master is an alias)  #/rooms  #/dates (the Calendar; #/calendar is an alias)  #/class/<term>/<nbr>
   * A board is registered with Boards.register(name, {title, render(ctx), needsTerm}). render may return a Node, an array of Nodes, or a Promise of either.
   * ctx = {route, query, params, term (loaded term object or null), termInfo, cork}. */
  var Boards = (function () {
    var reg = {};
    return { register: function (name, spec) { reg[name] = spec; return spec; }, get: function (name) { return reg[name] || reg.notfound; }, names: function () { return Object.keys(reg); } };
  })();

  var Router = (function () {
    var ROUTES = [['home', ''], ['search', 'search'], ['checkout', 'checkout'], ['offer', 'offer'], ['master', 'grid'], ['master', 'master'], ['rooms', 'rooms'], ['calendar', 'dates'], ['calendar', 'calendar'], ['detail', 'class/:term/:nbr']];
    var token = 0, current = null;
    function parse(hash) {
      hash = String(hash === undefined ? window.location.hash : hash).replace(/^#/, '');
      var qi = hash.indexOf('?'), path = qi < 0 ? hash : hash.slice(0, qi), q = {};
      if (qi >= 0) {
        hash.slice(qi + 1).split('&').forEach(function (p) {
          if (!p) { return; }
          var kv = p.split('='), dec = function (x) { try { return decodeURIComponent(String(x || '').replace(/\+/g, ' ')); } catch (e) { return ''; } };
          q[dec(kv[0])] = dec(kv.slice(1).join('='));
        });
      }
      var segs = path.split('/').filter(Boolean).map(function (x) { try { return decodeURIComponent(x); } catch (e) { return x; } });
      return { hash: '#' + hash, path: path, segs: segs, query: q };
    }
    function match(p) {
      for (var i = 0; i < ROUTES.length; i++) {
        var want = ROUTES[i][1].split('/').filter(Boolean), params = {}, ok = want.length === p.segs.length;
        for (var j = 0; ok && j < want.length; j++) {
          if (want[j].charAt(0) === ':') { params[want[j].slice(1)] = p.segs[j]; } else if (want[j] !== p.segs[j]) { ok = false; }
        }
        if (ok) { return { name: ROUTES[i][0], params: params }; }
      }
      return { name: 'notfound', params: {} };
    }
    function href(name, params, query) {
      var row = ROUTES.filter(function (r) { return r[0] === name; })[0];
      var path = row ? row[1].replace(/:(\w+)/g, function (m, k) { return encodeURIComponent((params || {})[k] || ''); }) : '';
      var qs = Object.keys(query || {}).filter(function (k) { return query[k] !== undefined && query[k] !== null && query[k] !== ''; })
        .map(function (k) { return encodeURIComponent(k) + '=' + encodeURIComponent(query[k]); }).join('&');
      return '#/' + path + (qs ? '?' + qs : '');
    }
    function errorPage(err) {
      return [UI.back('#/', 'Back to the menu'), UI.titleNote('That page did not load', 'Something went wrong while loading the schedule for this term.',
        { extra: h('p', { 'class': 'muted', text: String(err && err.message ? err.message : err) }) }),
        h('p', null, [UI.btn({ text: 'Try again', cls: 'primary', onclick: function () { render(); } })])];
    }
    var painted = false;
    /* opts.keepFocus: leave keyboard focus where it is (a term change from the picker, or the very first paint) */
    function render(opts) {
      var keep = !!(opts && opts.keepFocus === true) || !painted;
      var p = parse(), m = match(p), my = ++token;
      UI.closeLayers();
      /* a route that names a term must name one the board has: an unknown term is a missing page, never the term picked in the header */
      if (m.params.term && !Data.termInfo(m.params.term)) { m = { name: 'notfound', params: {} }; }
      current = { name: m.name, params: m.params, query: p.query, hash: p.hash };
      if (m.name === 'search' && SEARCH_MODES.indexOf(p.query.mode) >= 0) { Cork.setMode(p.query.mode, true); }
      if (m.params.term && Data.termInfo(m.params.term) && m.params.term !== State.term) { Cork.setTerm(m.params.term, { silent: true }); }
      Shell.setRoute(m.name);
      var spec = Boards.get(m.name), ctx = { route: current, query: p.query, params: m.params, term: null, termInfo: Data.termInfo(State.term), cork: window.Cork };
      var needs = spec.needsTerm !== false;
      (needs ? Data.loadTerm(State.term) : Promise.resolve(null)).then(function (t) {
        if (my !== token) { return null; }
        ctx.term = t;
        return spec.render(ctx);
      }).then(function (out) {
        if (my !== token || out === null) { return; }
        var title = typeof spec.title === 'function' ? spec.title(ctx) : spec.title;
        Shell.mountPage(out, title, { keepFocus: keep });
        painted = true;
        Bus.emit('route', current);
      }).catch(function (err) {
        if (my !== token) { return; }
        Shell.mountPage(errorPage(err), 'That page did not load', { keepFocus: keep });
        painted = true;
      });
    }
    function go(hash, opts) {
      if (opts && opts.replace) { window.history.replaceState(null, '', hash); render(); return; }
      if (window.location.hash === hash) { render(); } else { window.location.hash = hash; }
    }
    function start() { window.addEventListener('hashchange', function () { render(); }); render(); }
    return { parse: parse, match: match, href: href, render: render, go: go, start: start, current: function () { return current; } };
  })();

  function setMode(mode, quiet) {
    if (SEARCH_MODES.indexOf(mode) < 0) { return false; }
    var changed = State.mode !== mode;
    State.mode = mode; Util.store.set(KEYS.mode, mode);
    if (changed && !quiet) { Bus.emit('mode', { mode: mode }); }
    return true;
  }
  function setTerm(code, opts) {
    if (!Data.termInfo(code)) { return false; }
    var changed = State.term !== code;
    State.term = code; Util.store.set(KEYS.term, code);
    Shell.sync();
    if (changed) {
      Bus.emit('term', { term: code });
      if (!(opts && opts.silent)) {
        var cur = Router.current();
        if (cur && cur.name === 'detail') { Router.go('#/'); } else { Router.render({ keepFocus: true }); }
      }
    }
    return true;
  }

  /* ======================================================================= 11  BOARDS */
  /* Shared helpers for boards. A real board replaces its stub by calling Boards.register(sameName, ...) later in this block. */
  function meetingText(m) {
    var d = Util.daysText(m.days), t = m.start ? Util.fmtTime(m.start) + ' to ' + Util.fmtTime(m.end) : '';
    return [d, t, m.room].filter(Boolean).join(', ') || 'No set meeting time';
  }
  function meetingsText(c) { return c.meetings && c.meetings.length ? c.meetings.map(meetingText).join('; ') : NO_MEET_TEXT; }

  /* ---- placeholder boards: navigation works, the content is built by a later package ---- */
  function stub(name, title, lead, next, opts) {
    opts = opts || {};
    Boards.register(name, { title: title, render: function (ctx) {
      var info = ctx.termInfo, rows = [['Board', name], ['Term', ctx.route.params.term || State.term + (info ? ' (' + info.status + ')' : '')]];
      if (name === 'search') { rows.push(['Mode', State.mode]); }
      var nodes = [UI.back('#/', 'Back to the menu'), UI.titleNote(title, lead, { tape: true })];
      if (opts.request && !Data.isOpen(State.term)) { nodes.push(UI.viewOnly()); }
      var extra = [h('h2', { text: 'Coming in the next package' }), h('p', { text: next }),
        h('dl', { 'class': 'devlist' }, rows.map(function (r) { return [h('dt', { text: r[0] }), h('dd', { text: r[1] })]; }))];
      if (name === 'search') {
        extra.push(h('p', null, SEARCH_MODES.map(function (m) {
          return h('a', { 'class': 'btn' + (m === State.mode ? ' primary' : ''), href: Router.href('search', {}, { mode: m }), 'aria-current': m === State.mode ? 'page' : null,
            text: { edit: 'Edit', add: 'Add a section', remove: 'Remove' }[m] });
        })));
      }
      nodes.push(UI.note({ cls: 'stubnote', pin: true }, extra));
      return nodes;
    } });
  }

  Boards.register('notfound', { title: 'Page not found', needsTerm: false, render: function () {
    return [UI.back('#/', 'Back to the menu'), UI.titleNote('We could not find that page', 'The link may be old. Start again from the menu.')];
  } });

  /* ---- home (Main board, and the phone menu at 390 wide: the same markup, restyled by app.css) ---- */
  var HOME_ICONS = (function () {
    var s = Util.s, ink = '#17140f';
    function svg(vb, kids) {
      return s('svg', { 'class': 'tile-ico', width: 52, height: 52, viewBox: vb, fill: 'none', stroke: ink, 'stroke-width': vb === '0 0 84 84' ? 2.5 : 1.6,
        'stroke-linecap': 'round', 'stroke-linejoin': 'round', 'aria-hidden': 'true', focusable: 'false' }, kids);
    }
    var W = '#fff', Y = '#f5d96b';
    return {
      edit: function () { return svg('0 0 84 84', [s('rect', { x: 8, y: 16, width: 48, height: 42, rx: 4, fill: W }), s('path', { d: 'M16 28h30M16 38h22M16 48h14' }),
        s('path', { d: 'M50 66l4-12 22-22 8 8-22 22z', fill: Y }), s('path', { d: 'M60 38l8 8' })]); },
      add: function () { return svg('0 0 84 84', [s('rect', { x: 8, y: 14, width: 46, height: 26, rx: 4, fill: W }), s('rect', { x: 8, y: 46, width: 46, height: 26, rx: 4, fill: W }),
        s('path', { d: 'M16 27h22M16 59h22' }), s('circle', { cx: 64, cy: 58, r: 16, fill: '#9bd36b' }), s('path', { d: 'M64 50v16M56 58h16' })]); },
      remove: function () { return svg('0 0 84 84', [s('rect', { x: 8, y: 14, width: 46, height: 26, rx: 4, fill: W }), s('rect', { x: 8, y: 46, width: 46, height: 26, rx: 4, fill: W, 'stroke-dasharray': '5 5' }),
        s('path', { d: 'M16 27h22' }), s('circle', { cx: 64, cy: 58, r: 16, fill: '#f4a9a0' }), s('path', { d: 'M57 51l14 14M71 51L57 65' })]); },
      offer: function () { return svg('0 0 84 84', [s('path', { d: 'M6 22h28a6 6 0 0 1 6 6v44a6 6 0 0 0-6-6H6zM78 22H50a6 6 0 0 0-6 6v44a6 6 0 0 1 6-6h28z', fill: W }),
        s('path', { d: 'M14 34h18M14 44h18M52 34h18M52 44h12' }), s('circle', { cx: 64, cy: 14, r: 9, fill: Y }), s('path', { d: 'M64 9v10M59 14h10' })]); },
      rooms: function () { return svg('0 0 84 84', [s('path', { d: 'M20 74V10h36v64M10 74h64' }), s('path', { d: 'M20 10h36v64H20z', fill: W }), s('circle', { cx: 48, cy: 44, r: 3, fill: ink }),
        s('circle', { cx: 66, cy: 26, r: 14, fill: '#f3b878' }), s('path', { d: 'M55 26c4-6 18-6 22 0-4 6-18 6-22 0z', fill: W }), s('circle', { cx: 66, cy: 26, r: 3, fill: ink })]); },
      master: function () { return svg('0 0 24 24', [s('rect', { x: 3, y: 3, width: 18, height: 18, rx: 2, fill: W }), s('path', { d: 'M3 9h18M3 15h18M9 3v18M15 3v18' }), s('rect', { x: 9, y: 9, width: 6, height: 6, fill: Y })]); },
      calendar: function () { return svg('0 0 24 24', [s('rect', { x: 3, y: 4, width: 18, height: 17, rx: 2, fill: W }), s('path', { d: 'M3 9h18M8 2v4M16 2v4' }), s('rect', { x: 13, y: 13, width: 5, height: 5, fill: Y })]); }
    };
  })();
  /* why the Change tiles are off: a view-only term never takes requests */
  function offReason(code) {
    var st = UI.termStatus(code);
    return st.head === 'Not open yet' ? 'Requests are not open yet for this term.' : 'This term is view only. Requests are turned off.';
  }
  function tile(o) {
    var id = Util.uid('tile');
    var kids = [h('span', { 'class': 'glue', 'aria-hidden': 'true' }), o.tag ? h('span', { 'class': 'tag' + (o.soft ? ' soft' : ''), text: o.tag }) : null,
      HOME_ICONS[o.icon](), h('h2', { id: id + '-t', text: o.title }), o.qual && !o.off ? h('p', { 'class': 'qual', text: o.qual }) : null, h('p', { 'class': o.off ? 'blurb tile-off' : 'blurb', id: id + '-d', text: o.off ? o.reason : o.blurb })];
    var cls = 'tile ' + o.hue + (o.off ? ' off' : ''), style = '--i:' + (o.i || 0);
    if (o.off) {
      /* focusable on purpose, so a keyboard or screen-reader user can reach the tile and hear why it is off */
      var el = h('div', { 'class': cls, style: style, tabindex: '0', role: 'group', 'aria-disabled': 'true', 'aria-labelledby': id + '-t ' + id + '-d', 'data-tile': o.key,
        onclick: function () { UI.announce(o.title + ' is unavailable. ' + o.reason); }, onkeydown: function (ev) {
          if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); UI.announce(o.title + ' is unavailable. ' + o.reason); }
        } }, kids);
      return el;
    }
    return h('a', { 'class': cls, href: o.href, style: style, title: o.blurb, 'data-tile': o.key }, kids);
  }
  function sheet(heading, tiles, cls) {
    var id = Util.uid('sheet');
    return h('section', { 'class': 'sheet ' + cls, 'aria-labelledby': id }, [h('span', { 'class': 'stape', 'aria-hidden': 'true' }), h('h2', { 'class': 'grp', id: id, text: heading }), tiles]);
  }
  Boards.register('home', { title: BRAND, render: function () {
    var open = Data.isOpen(State.term), reason = open ? '' : offReason(State.term);
    var change = [
      { key: 'edit', icon: 'edit', title: 'Edit a class', blurb: 'Edit one or many sections at once.', href: Router.href('search', {}, { mode: 'edit' }), hue: 's-blue' },
      { key: 'add', icon: 'add', title: 'Add a section', blurb: 'Add another section of a course.', href: Router.href('search', {}, { mode: 'add' }), hue: 's-green' },
      { key: 'remove', icon: 'remove', title: 'Remove a section', blurb: 'Take sections off the term.', href: Router.href('search', {}, { mode: 'remove' }), hue: 's-pink' },
      { key: 'offer', icon: 'offer', title: 'New Course', qual: 'Offer a course Biology already teaches', blurb: 'Teach a listed course that is not on this term\'s schedule yet.', href: Router.href('offer'), hue: 's-yellow' }
    ].map(function (t, i) { t.off = !open; t.reason = reason; t.tag = open ? 'New' : null; t.i = i; return tile(t); });
    var look = [
      { key: 'rooms', icon: 'rooms', title: 'See open rooms', blurb: 'See which rooms are free. Nothing is booked.', href: Router.href('rooms'), hue: 's-teal' },
      { key: 'master', icon: 'master', title: 'Master schedule', blurb: 'Every course and section this term.', href: Router.href('master'), hue: 's-orange' },
      { key: 'calendar', icon: 'calendar', title: 'Calendar', blurb: 'When registration and requests open and close.', href: Router.href('calendar'), hue: 's-pink' }
    ].map(function (t, i) { t.tag = 'View only'; t.soft = true; t.i = i + 4; return tile(t); });
    return [UI.titleNote('What do you need?', 'Check the schedule for the term you pick. If something needs to change, request it below: edit a class, add or remove a section, or create a new course.', { cls: 'home-title' }),
      UI.termNote(), h('div', { 'class': 'tiles' }, [sheet('Change the schedule', change, 'sheet-change'), sheet('Just looking (nothing is added to your cart)', look, 'sheet-look')])];
  } });

  /* ======================================================================= 11b  SEARCH */
  /* The search page, #/search?mode=edit|add|remove: one route, three modes. Stage 1 picks a course (level folders, stacked notes); stage 2
   * ticks its sections (lectures with their linked parts as a tree, or a Mon-Fri week grid). The edit / add / remove forms, the section
   * drawer and the bottom cart bar are built by later packages: they plug into Search.hooks and the two slots (#sp-actions, #sp-cartbar).
   * Ticks live in the session (per term) so they survive mode changes and route changes; the faculty member's name lives on the device. */
  var Search = (function () {
    var COMP = {
      LEC: { one: 'lecture', many: 'lectures', label: 'Lecture', order: 0 },
      SEM: { one: 'seminar', many: 'seminars', label: 'Seminar', order: 1 },
      LAB: { one: 'lab', many: 'labs', label: 'Laboratory', order: 2 },
      RCT: { one: 'recitation', many: 'recitations', label: 'Recitation', order: 3 },
      DIS: { one: 'discussion', many: 'discussions', label: 'Discussion', order: 3 },
      FLD: { one: 'field experience', many: 'field experiences', label: 'Field experience', order: 4 },
      IND: { one: 'independent study', many: 'independent studies', label: 'Independent study', order: 5 }
    };
    var COMP_BY_LABEL = { lecture: 'LEC', laboratory: 'LAB', lab: 'LAB', recitation: 'RCT', discussion: 'DIS', seminar: 'SEM', 'independent study': 'IND', 'field experience': 'FLD' };
    var LEVELS = [100, 200, 300, 400, 500];
    var WEEK = ['M', 'T', 'W', 'R', 'F'], WEEKEND = ['S', 'U'];
    var SMALL = { a: 1, an: 1, and: 1, as: 1, at: 1, but: 1, by: 1, 'for': 1, 'in': 1, of: 1, on: 1, or: 1, the: 1, to: 1, 'with': 1, vs: 1 };
    var ROMAN = /^(i{1,3}|iv|v|vi{1,3}|ix|x)$/;
    var ACRONYM = { dna: 1, rna: 1, hiv: 1, pcr: 1, aids: 1, stem: 1, gis: 1 };
    var MODES = [['edit', 'Edit'], ['add', 'Add a section'], ['remove', 'Remove']];
    var TITLES = {
      edit: ['Edit sections', 'Search and tick every section you want to edit. Then set the new day, time, room, instructor or seats once, and it applies to all the ticked sections. Everything lands in one cart that you send to BigBoard once.'],
      add: ['Add a section', 'Search for a course, tick the section the new one should be like, then add a section like it. Everything is copied except the section number, so you only change what is different. The new section goes into your cart.'],
      remove: ['Remove sections', 'Search, tick every section you want to take off the term, then review what goes. Nothing is removed until you add it to the cart.']
    };
    var STEP3 = { edit: 'Make the edits', add: 'Set up the new section', remove: 'Review what goes' };
    var ACTION = { edit: 'Edit the ticked sections', add: 'Add a section like this', remove: 'Remove from term' };
    var KEY_ME = 'cork2.me', KEY_TICKS = 'cork2.ticks.';
    var PX_HOUR = 48;

    /* ---------- pure helpers (exported for tests as Cork.search.pure) ---------- */
    /* the SIS titles arrive in capitals: show them in title case, keeping Roman numerals and a few acronyms */
    function titleCase(s) {
      s = String(s == null ? '' : s).trim();
      if (!s || /[a-z]/.test(s)) { return s; }
      var first = true;
      return s.toLowerCase().replace(/[a-z0-9']+/g, function (w) {
        var out;
        if (ROMAN.test(w) || ACRONYM[w] || (/\d/.test(w) && /[a-z]/.test(w))) { out = w.toUpperCase(); }
        else if (!first && SMALL[w]) { out = w; }
        else { out = w.charAt(0).toUpperCase() + w.slice(1); }
        first = false;
        return out;
      });
    }
    function subjectOf(course) { var s = String(course || '').replace(/\s*\d.*$/, '').trim(); return s || String(course || ''); }
    function numberOf(course) { var m = /(\d{2,4})\s*[A-Za-z]?\s*$/.exec(String(course || '')); return m ? parseInt(m[1], 10) : 0; }
    function levelOf(course) { var n = numberOf(course); return n >= 500 ? 500 : (n >= 100 ? Math.floor(n / 100) * 100 : 100); }
    function levelLabel(lv) { return lv >= 500 ? '500+ level' : lv + ' level'; }
    function hueOf(code) { var n = 0, i; code = String(code || ''); for (i = 0; i < code.length; i++) { n = (n * 31 + code.charCodeAt(i)) % 997; } return n % 8; }
    function compCode(c) {
      var x = c.component, code = '';
      if (typeof x === 'string' && /^[A-Z]{2,4}$/.test(x)) { code = x; }
      else if (c.sis && typeof c.sis.component === 'string' && /^[A-Z]{2,4}$/.test(c.sis.component)) { code = c.sis.component; }
      else if (typeof x === 'string') { code = COMP_BY_LABEL[x.toLowerCase()] || ''; }
      return code || 'OTH';
    }
    function compInfo(code) { return COMP[code] || { one: 'section', many: 'sections', label: code === 'OTH' ? 'Section' : code, order: 9 }; }
    function byLastName(a, b) {
      var la = a.split(/\s+/).pop().toLowerCase(), lb = b.split(/\s+/).pop().toLowerCase();
      return la < lb ? -1 : la > lb ? 1 : (a.toLowerCase() < b.toLowerCase() ? -1 : a.toLowerCase() > b.toLowerCase() ? 1 : 0);
    }
    function byComp(a, b) {
      var oa = compInfo(sx(a).comp).order, ob = compInfo(sx(b).comp).order;
      return oa - ob || (a.section < b.section ? -1 : a.section > b.section ? 1 : 0);
    }
    function bySection(a, b) { return a.section < b.section ? -1 : a.section > b.section ? 1 : 0; }
    /* per-section facts used by search, filters, the tree and the grid; cached on the class object */
    function sx(c) {
      if (c._x) { return c._x; }
      var names = (c.instructors || []).map(function (i) { return i.name; }).filter(Boolean);
      var ms = (c.meetings || []).map(function (m) { return { days: Util.dayList(m.days), s: Util.toMin(m.start), e: Util.toMin(m.end), room: m.room || '' }; });
      var topic = c.topic ? String(c.topic).trim() : '';
      var hay = [c.course, c.title, topic, c.class_nbr, c.section, names.join(' ')].join(' ').toLowerCase();
      c._x = { comp: compCode(c), names: names, nameKey: names.map(Util.norm), ms: ms, topic: topic, hay: hay, flat: Util.norm(hay) };
      return c._x;
    }
    function tokens(q) { return String(q || '').toLowerCase().split(/\s+/).filter(Boolean); }
    /* every word of the search must appear in the course code, title, topic, class number, section or an instructor name; "k322" finds "BIOL-K 322" */
    function matchQuery(c, q) {
      var toks = tokens(q);
      if (!toks.length) { return true; }
      var x = sx(c), flatQ = Util.norm(q);
      if (flatQ && x.flat.indexOf(flatQ) >= 0) { return true; }
      return toks.every(function (t) { return x.hay.indexOf(t) >= 0 || x.flat.indexOf(Util.norm(t)) >= 0; });
    }
    /* the Level write-in: 1 to 9 means hundreds; 100 to 999 is read as its hundred; anything else is ignored */
    function parseLevel(t) {
      var m = /\d+/.exec(String(t || ''));
      if (!m) { return null; }
      var n = parseInt(m[0], 10);
      if (n >= 1 && n <= 9) { return n * 100; }
      if (n >= 100 && n < 1000) { return Math.floor(n / 100) * 100; }
      return null;
    }
    /* "9:30 am", "930", "2 pm", "14:15": minutes after midnight, or null. Bare hours 1 to 6 are read as afternoon. */
    function parseTime(str) {
      var r = /^\s*(\d{1,2})(?:[:.]?(\d{2}))?\s*([ap])?\.?\s*m?\.?\s*$/i.exec(String(str == null ? '' : str));
      if (!r) { return null; }
      var h = +r[1], mi = r[2] ? +r[2] : 0, ap = r[3] && r[3].toLowerCase();
      if (mi > 59 || h > 23) { return null; }
      if (ap === 'p') { if (h > 12) { return null; } if (h < 12) { h += 12; } }
      else if (ap === 'a') { if (h > 12) { return null; } if (h === 12) { h = 0; } }
      else if (h >= 1 && h <= 6) { h += 12; }
      return h * 60 + mi;
    }
    /* f = {q, mine, me, levelN, type, instr, days[], fromM, toM}; every active condition must hold */
    function passes(c, f) {
      var x = sx(c);
      if (f.q && !matchQuery(c, f.q)) { return false; }
      if (f.mine && f.me && x.nameKey.indexOf(Util.norm(f.me)) < 0) { return false; }
      if (f.levelN != null && Math.floor(numberOf(c.course) / 100) * 100 !== f.levelN) { return false; }
      if (f.type) { var info = compInfo(x.comp); if ((x.comp + ' ' + info.label + ' ' + info.one).toLowerCase().indexOf(f.type.toLowerCase()) < 0) { return false; } }
      if (f.instr) { var nm = x.names.join(' ').toLowerCase(); if (!tokens(f.instr).every(function (w) { return nm.indexOf(w) >= 0; })) { return false; } }
      if (f.days && f.days.length && !x.ms.some(function (m) { return m.days.some(function (d) { return f.days.indexOf(d) >= 0; }); })) { return false; }
      if ((f.fromM != null || f.toM != null) && !x.ms.some(function (m) {
        return m.days.length && m.s !== null && (f.fromM == null || m.s >= f.fromM) && (f.toM == null || (m.e !== null && m.e <= f.toM));
      })) { return false; }
      return true;
    }
    var catTitles = null;
    function catalogTitle(code) {
      if (!catTitles) { catTitles = {}; Data.catalog().forEach(function (c) { if (c && c.course && c.title) { catTitles[c.course] = titleCase(String(c.title).toUpperCase()); } }); }
      return catTitles[code] || '';
    }
    function commonTitle(secs) {
      var n = {}, best = '', top = 0;
      secs.forEach(function (c) { var t = titleCase(String(c.title).toUpperCase()); n[t] = (n[t] || 0) + 1; if (n[t] > top) { top = n[t]; best = t; } });
      return best;
    }
    function groupSizes(secs) { var g = {}; secs.forEach(function (c) { if (c.group) { g[c.group] = (g[c.group] || 0) + 1; } }); return g; }
    function finishModel(m) {
      m.sections.sort(bySection);
      m.title = catalogTitle(m.code) || commonTitle(m.sections);
      var tops = {}, order = [];
      m.sections.forEach(function (c) { var tp = sx(c).topic, k = Util.norm(tp); if (tp && !tops[k]) { tops[k] = tp; order.push(k); } });
      /* only a course with two or more different topic titles is a special-topics course; one topic (often just the title again) is not */
      m.topics = order.length > 1 ? order.map(function (k) { return titleCase(tops[k]); }) : [];
      m.comps = {}; m.seats = 0;
      m.sections.forEach(function (c) { var k = sx(c).comp; m.comps[k] = (m.comps[k] || 0) + 1; m.seats += typeof c.cap === 'number' ? c.cap : 0; });
      var gs = groupSizes(m.sections);
      m.linked = Object.keys(gs).some(function (g) { return gs[g] > 1; });
    }
    /* the course index of one loaded term: courses sorted by subject and number, plus the instructor names on its classes */
    function indexTerm(t) {
      if (t._cb) { return t._cb; }
      var by = {}, list = [], names = {};
      t.classes.forEach(function (c) {
        var m = by[c.course];
        if (!m) { m = by[c.course] = { code: c.course, subject: subjectOf(c.course), number: numberOf(c.course), level: levelOf(c.course), sections: [], hue: hueOf(c.course) }; list.push(m); }
        m.sections.push(c);
        sx(c).names.forEach(function (n) { names[n] = 1; });
      });
      list.forEach(finishModel);
      list.sort(function (a, b) { return a.subject < b.subject ? -1 : a.subject > b.subject ? 1 : a.number - b.number; });
      t._cb = { list: list, by: by, names: Object.keys(names).sort(byLastName) };
      return t._cb;
    }
    function compCounts(m) {
      return Object.keys(m.comps).sort(function (a, b) { return compInfo(a).order - compInfo(b).order; });
    }
    /* "1 lecture / 8 labs / 2 recitations / 412 seats" */
    function summaryText(m) {
      var parts = [];
      if (m.topics.length) { parts.push(Util.plural(m.topics.length, 'topic')); }
      compCounts(m).forEach(function (k) { var i = compInfo(k); parts.push(Util.plural(m.comps[k], i.one, i.many)); });
      parts.push(Util.plural(m.seats, 'seat'));
      return parts.join(' / ');
    }
    function kindsText(m) { return compCounts(m).join(' + '); }
    function countsWord(list) {
      var n = {}, order = [];
      list.forEach(function (c) { var k = sx(c).comp; if (!n[k]) { n[k] = 0; order.push(k); } n[k] += 1; });
      order.sort(function (a, b) { return compInfo(a).order - compInfo(b).order; });
      return order.map(function (k) { var i = compInfo(k); return Util.plural(n[k], i.one, i.many); }).join(' and ');
    }
    /* sections of one course -> blocks (one per topic title in a special-topics course) -> linked groups (lecture first, parts under it) + loose sections */
    function buildTree(m, shown, byGroup) {
      var multi = m.topics.length > 0, by = {}, order = [];
      shown.forEach(function (c) {
        var tp = multi ? sx(c).topic : '', k = Util.norm(tp);
        if (!by[k]) { by[k] = { topic: tp ? titleCase(tp) : '', secs: [] }; order.push(k); }
        by[k].secs.push(c);
      });
      order.sort(function (a, b) { return !a ? 1 : !b ? -1 : (by[a].topic < by[b].topic ? -1 : by[a].topic > by[b].topic ? 1 : 0); });
      return order.map(function (k) {
        var gm = {}, gorder = [], loose = [];
        by[k].secs.forEach(function (c) { if (c.group) { if (!gm[c.group]) { gm[c.group] = []; gorder.push(c.group); } gm[c.group].push(c); } else { loose.push(c); } });
        var groups = gorder.map(function (id) {
          var mem = gm[id].slice().sort(byComp), all = ((byGroup && byGroup[id]) || mem).slice().sort(byComp);
          return { id: id, head: mem[0], kids: mem.slice(1), members: mem, all: all, total: all.length, lead: all[0] };
        });
        groups.sort(function (a, b) { return bySection(a.head, b.head); });
        return { topic: by[k].topic, groups: groups, loose: loose.sort(byComp) };
      });
    }
    /* class numbers linked (same class.group) to the given class numbers and not among them */
    function linkedOf(nbrs, term) {
      var have = {}, out = [];
      nbrs.forEach(function (n) { have[n] = 1; });
      nbrs.forEach(function (n) {
        var c = term.byNbr[n];
        if (c && c.group) { (term.byGroup[c.group] || []).forEach(function (o) { var k = String(o.class_nbr); if (!have[k]) { have[k] = 1; out.push(k); } }); }
      });
      return out;
    }
    /* Mon-Fri week model: blocks per weekday with side-by-side lanes for overlaps; sections that cannot be drawn go to "extra" */
    function weekModel(sections) {
      var cols = {}, extra = [], lo = 8 * 60, hi = 17 * 60, order = WEEK.slice();
      /* Sat and Sun columns appear only when some section in view really meets on a weekend */
      var weekend = sections.some(function (c) { return sx(c).ms.some(function (m) { return m.s !== null && m.days.some(function (d) { return WEEKEND.indexOf(d) >= 0; }); }); });
      if (weekend) { order = WEEK.concat(WEEKEND); }
      order.forEach(function (d) { cols[d] = []; });
      sections.forEach(function (c) {
        var placed = false, left = false;
        sx(c).ms.forEach(function (m) {
          if (m.s === null || !m.days.length) { left = true; return; }
          var wd = m.days.filter(function (d) { return order.indexOf(d) >= 0; });
          var end = m.e === null || m.e <= m.s ? m.s + 50 : m.e;
          wd.forEach(function (d) { cols[d].push({ c: c, s: m.s, e: end, room: m.room }); placed = true; });
          if (wd.length) { lo = Math.min(lo, Math.floor(m.s / 60) * 60); hi = Math.max(hi, Math.ceil(end / 60) * 60); }
        });
        if (!placed || left) { extra.push(c); }
      });
      var days = order.map(function (d) {
        var bl = cols[d].sort(function (a, b) { return a.s - b.s || a.e - b.e; }), lanes = 1, cluster = [], laneEnd = [], clusterEnd = -1;
        function flush() {
          var n = 0;
          cluster.forEach(function (b) { if (b.lane + 1 > n) { n = b.lane + 1; } });
          cluster.forEach(function (b) { b.lanes = n; });
          if (n > lanes) { lanes = n; }
          cluster = [];
        }
        bl.forEach(function (b) {
          if (b.s >= clusterEnd) { flush(); laneEnd = []; clusterEnd = -1; }
          var l = 0;
          while (laneEnd[l] !== undefined && laneEnd[l] > b.s) { l += 1; }
          b.lane = l; laneEnd[l] = b.e; clusterEnd = Math.max(clusterEnd, b.e); cluster.push(b);
        });
        flush();
        return { key: d, blocks: bl, lanes: lanes };
      });
      return { days: days, lo: lo, hi: hi, extra: extra };
    }
    function whenText(c) {
      var parts = sx(c).ms.map(function (m) {
        var d = m.days.length ? Util.daysText(m.days.join('')) : '', t = m.s !== null ? Util.fmtTime(m.s) + (m.e !== null ? ' to ' + Util.fmtTime(m.e) : '') : '';
        return [d, t].filter(Boolean).join(' ');
      }).filter(Boolean);
      return parts.join('; ') || 'No set meeting time';
    }
    function roomText(c) {
      var seen = {}, out = [];
      sx(c).ms.forEach(function (m) { if (m.room && !seen[m.room]) { seen[m.room] = 1; out.push(m.room); } });
      return out.join(', ');
    }
    function sectionLabel(c) {
      var x = sx(c);
      return c.course + ' ' + compInfo(x.comp).one + ' ' + c.section + (x.topic ? ' (' + titleCase(x.topic) + ')' : '') + ', class ' + c.class_nbr;
    }

    /* ---------- state: filters live for the page visit, ticks for the browser session (per term), the name on the device ---------- */
    var S = { q: '', mine: false, level: '', type: '', instr: '', days: [], from: '', to: '', adv: false, grp: true, kinds: true, view: 'list', course: null, jump: null, meOpen: false, folders: {}, wasFiltering: false, suggOff: false };
    var hooks = {}, ticksBy = {}, V = null, subscribed = false;
    var sess = (function () {
      var mem = {};
      return {
        get: function (k) { try { var v = window.sessionStorage.getItem(k); return v === null ? (mem[k] === undefined ? null : mem[k]) : v; } catch (e) { return mem[k] === undefined ? null : mem[k]; } },
        set: function (k, v) { mem[k] = v; try { window.sessionStorage.setItem(k, v); } catch (e) { /* memory only */ } }
      };
    })();
    function termObj() { return Data.term(State.term); }
    function canTick() { return Data.isOpen(State.term); }
    function loadTicks(code) {
      if (ticksBy[code]) { return ticksBy[code]; }
      var list = [], t = Data.term(code);
      try { var p = JSON.parse(sess.get(KEY_TICKS + code) || '[]'); if (Array.isArray(p)) { list = p; } } catch (e) { list = []; }
      ticksBy[code] = { list: list.filter(function (n) { return typeof n === 'string' && (!t || t.byNbr[n]); }) };
      return ticksBy[code];
    }
    function ticks() { return loadTicks(State.term).list.slice(); }
    function isTicked(n) { return loadTicks(State.term).list.indexOf(String(n)) >= 0; }
    /* tick or untick class numbers of the current term; refused for a view-only term. Returns true when something changed. */
    function setMany(nbrs, on) {
      if (!canTick()) { return false; }
      var rec = loadTicks(State.term), t = termObj(), changed = false;
      nbrs.forEach(function (n) {
        n = String(n);
        if (t && !t.byNbr[n]) { return; }
        var i = rec.list.indexOf(n);
        if (on && i < 0) { rec.list.push(n); changed = true; }
        else if (!on && i >= 0) { rec.list.splice(i, 1); changed = true; }
      });
      if (changed) { sess.set(KEY_TICKS + State.term, JSON.stringify(rec.list)); Bus.emit('ticks', { term: State.term, ticks: rec.list.slice() }); }
      return changed;
    }
    function setTicks(nbrs) { var keep = ticks(); setMany(keep, false); return setMany(nbrs, true) || keep.length > 0; }
    function tickedSections() { var t = termObj(); return t ? ticks().map(function (n) { return t.byNbr[n]; }).filter(Boolean) : []; }
    function getMe() { return Util.store.get(KEY_ME) || ''; }
    function setMe(name) { if (name) { Util.store.set(KEY_ME, name); } else { Util.store.del(KEY_ME); } }
    function filters(useQuery) {
      return { q: useQuery === false ? '' : S.q.trim(), mine: S.mine, me: getMe(), levelN: parseLevel(S.level), type: S.type.trim(), instr: S.instr.trim(), days: S.days,
        fromM: S.from.trim() ? parseTime(S.from) : null, toM: S.to.trim() ? parseTime(S.to) : null };
    }
    function advCount() { return ['level', 'type', 'instr', 'from', 'to'].filter(function (k) { return S[k].trim() !== ''; }).length + (S.days.length ? 1 : 0); }
    function isFiltering() { return !!(S.q.trim() || (S.mine && getMe()) || advCount()); }
    function jumpActive() { return !!(S.jump && S.q.trim() === S.jump); }
    function courseHits(t) {
      var f = filters(true), out = [];
      indexTerm(t).list.forEach(function (m) { var hit = m.sections.filter(function (c) { return passes(c, f); }); if (hit.length) { out.push({ m: m, hit: hit }); } });
      return out;
    }
    function sectionsShown(m) { var f = filters(!jumpActive()); return m.sections.filter(function (c) { return passes(c, f); }); }
    function say(msg) { UI.announce(msg); }
    function openSection(c, ev) {
      Bus.emit('section', { term: State.term, class_nbr: String(c.class_nbr) });
      if (hooks.openSection) { if (ev && ev.preventDefault) { ev.preventDefault(); } hooks.openSection(c, api()); }
    }
    function api() { return { term: State.term, mode: State.mode, ticks: ticks(), sections: tickedSections(), canRequest: canTick() }; }

    /* ---------- small builders ---------- */
    function chip(text, onclick) {
      return h('button', { type: 'button', 'class': 'chip', 'aria-pressed': 'false', onclick: onclick }, [h('span', { 'class': 'ck', 'aria-hidden': 'true' }, [UI.icon('check', 16)]), text]);
    }
    function setPressed(el, on) { el.setAttribute('aria-pressed', String(!!on)); el.className = el.className.replace(/\s*\bon\b/g, '') + (on ? ' on' : ''); }
    function field(id, label, input, hint, cls) {
      return h('div', { 'class': 'fld ' + (cls || '') }, [h('label', { 'class': 'lbl', 'for': id, text: label }), input, h('span', { 'class': 'fh', id: id + '-h', text: hint || '' })]);
    }
    function tickBox(c) {
      var n = String(c.class_nbr), on = isTicked(n);
      var input = h('input', { type: 'checkbox', 'data-tick': n, 'data-key': 'tick:' + n, disabled: canTick() ? null : true, onchange: function () { onTick(n, input.checked); } });
      input.checked = on;
      return h('label', { 'class': 'ckb' }, [input, h('span', { 'class': 'box', 'aria-hidden': 'true' }, [UI.icon('check', 18)]), h('span', { 'class': 'sr-only', text: 'Tick ' + sectionLabel(c) })]);
    }
    function statusTag(c) {
      var s = c.status || '';
      return s && !/^active$/i.test(s) ? h('span', { 'class': 'tag soft st', text: s }) : null;
    }
    /* one section as a row: tick box, kind, section link (opens the drawer when one is plugged in), when, room, instructors, seats */
    function rowNode(c, extraCls) {
      var x = sx(c), n = String(c.class_nbr), info = compInfo(x.comp), full = typeof c.cap === 'number' && c.cap > 0 && c.enrolled >= c.cap;
      var link = h('a', { 'class': 'seclink', href: Router.href('detail', { term: State.term, nbr: n }), 'aria-label': 'Details for ' + sectionLabel(c), onclick: function (ev) { openSection(c, ev); }, text: 'Section ' + c.section });
      var who = x.names.length ? x.names.join(', ') : 'No instructor listed', room = roomText(c);
      var li = h('li', { 'class': 'row k-' + x.comp + (isTicked(n) ? ' on' : '') + (extraCls ? ' ' + extraCls : ''), 'data-nbr': n }, [
        tickBox(c),
        h('div', { 'class': 'rbody' }, [
          h('div', { 'class': 'rwho' }, [h('span', { 'class': 'ctag k-' + x.comp, text: S.kinds ? info.label : 'Section' }), ' ', link, h('span', { 'class': 'rnum mono', text: ' class ' + n }),
            x.topic ? h('span', { 'class': 'tag soft topic', text: titleCase(x.topic) }) : null, statusTag(c), h('span', { 'class': 'tag incart', 'data-incart': n, hidden: true })]),
          h('div', { 'class': 'rwhen', text: whenText(c) }),
          h('div', { 'class': 'rroom' + (room ? '' : ' none'), text: room || 'No room listed' }),
          h('div', { 'class': 'rwhom' + (x.names.length ? '' : ' none'), text: who }),
          h('div', { 'class': 'rseat', text: typeof c.cap === 'number' ? (full ? 'Full, ' : '') + c.enrolled + ' of ' + c.cap + ' seats' : '' })
        ])
      ]);
      return li;
    }
    function listOf(rows) { return h('ul', { 'class': 'rows' }, rows); }
    /* a linked group: the lecture row with its labs and recitations nested under it (a tree) */
    function groupNode(g) {
      var head = rowNode(g.head, 'head');
      if (g.kids.length) { head.appendChild(h('ul', { 'class': 'kids' }, g.kids.map(function (k) { return rowNode(k, 'kid'); }))); }
      var members = g.members.map(function (c) { return String(c.class_nbr); });
      var title = null;
      if (g.total > 1) {
        title = h('div', { 'class': 'ghead' }, [
          h('h4', { text: headLabel(g.lead) + ' with ' + countsWord(g.all.slice(1)) }),
          g.members.length < g.total ? h('span', { 'class': 'muted', text: g.members.length + ' of ' + g.total + ' parts shown' }) : null,
          h('button', { type: 'button', 'class': 'btn sm', 'data-gtick': members.join(','), 'data-key': 'g:' + g.id, 'aria-pressed': 'false', disabled: canTick() ? null : true,
            onclick: function () { onTickMany(members, !members.every(isTicked)); } }, ['Tick this group'])
        ]);
      }
      return h('li', { 'class': 'group' }, [title, h('ul', { 'class': 'rows' }, [head])]);
    }
    function headLabel(c) { var i = compInfo(sx(c).comp); return i.label + ' ' + c.section; }

    /* ---------- stage 1: pick a course ---------- */
    function courseCard(m, hit, i) {
      var single = m.sections.length === 1, canT = canTick();
      var tags = [];
      if (m.linked) { tags.push(h('span', { 'class': 'tag soft', text: 'Linked components' })); }
      if (m.topics.length) { tags.push(h('span', { 'class': 'tag soft', text: Util.plural(m.topics.length, 'topic') })); }
      if (single) { tags.push(h('span', { 'class': 'tag soft', text: canT ? '1 section: opens ticked' : '1 section' })); }
      var meta = Util.plural(m.sections.length, 'section') + (S.kinds ? ' · ' + kindsText(m) : '');
      var cls = 'cc c' + m.hue + (m.sections.length > 1 ? ' stk' + Math.min(m.sections.length, 5) : '');
      return h('button', { type: 'button', 'class': cls, style: '--i:' + Math.min(i, 8), 'data-course': m.code, 'data-key': 'course:' + m.code, onclick: function () { pickCourse(m.code); } }, [
        h('b', { text: m.code }), h('span', { 'class': 'ct', text: m.title }), h('span', { 'class': 'mc', text: meta }),
        hit < m.sections.length ? h('span', { 'class': 'mc hits', text: hit === 1 ? '1 section matches' : hit + ' sections match' }) : null, tags.length ? h('span', { 'class': 'ctags' }, tags) : null
      ]);
    }
    function subjectGroups(cs) {
      var by = {}, order = [];
      cs.forEach(function (x) { if (!by[x.m.subject]) { by[x.m.subject] = []; order.push(x.m.subject); } by[x.m.subject].push(x); });
      order.sort();
      return order.map(function (sub) {
        var n = 0;
        return h('div', { 'class': 'subj' }, [h('h4', { 'class': 'subh', text: sub }),
          h('div', { 'class': 'cgrid' }, by[sub].map(function (x) { return courseCard(x.m, x.hit.length, n++); }))]);
      });
    }
    function renderStage1(t) {
      var hits = courseHits(t), filtering = isFiltering(), nodes = [];
      nodes.push(h('h2', { 'class': 'stephd', id: 'sp-stage1' }, [h('span', { 'class': 'stepn', text: '1' }), 'Pick a course']));
      var secs = 0;
      hits.forEach(function (x) { secs += x.hit.length; });
      V.els.count.textContent = Util.plural(hits.length, 'course') + ', ' + Util.plural(secs, 'section') + ' shown';
      if (!hits.length) {
        var why = S.mine && getMe() && !S.q.trim() && !advCount() ? 'Nothing is listed for that name in this term.' : 'Check the spelling, or clear the search and the filters above.';
        nodes.push(h('div', { 'class': 'card nomatch', role: 'status' }, [h('b', { text: 'No course matches. ' }), why]));
        return nodes;
      }
      if (!S.grp) {
        nodes.push(h('div', { 'class': 'lvls' }, [h('section', { 'class': 'lvl flat' }, [h('h3', { 'class': 'lvlh flatname' }, [h('span', { 'class': 'lvln', text: 'All courses' }), h('span', { 'class': 'lvlc', text: Util.plural(hits.length, 'course') })]),
          h('div', { 'class': 'lvlbody' }, subjectGroups(hits))])]));
        return nodes;
      }
      var folders = [];
      LEVELS.forEach(function (lv) {
        var cs = hits.filter(function (x) { return x.m.level === lv; });
        if (!cs.length) { return; }
        var open = S.folders[lv] !== undefined ? S.folders[lv] : filtering, id = 'lvl-' + lv;
        var chev = UI.icon('chev', 22);
        chev.setAttribute('class', 'icon chev' + (open ? ' open' : ''));
        var btn = h('button', { type: 'button', 'class': 'lvlb', 'aria-expanded': String(open), 'aria-controls': id, 'data-key': 'lvl:' + lv,
          onclick: function () { S.folders[lv] = !open; paintResults('lvl:' + lv); } }, [chev, h('span', { 'class': 'lvln', text: levelLabel(lv) }), h('span', { 'class': 'lvlc', text: Util.plural(cs.length, 'course') })]);
        folders.push(h('section', { 'class': 'lvl' + (open ? ' open' : ''), 'data-level': lv }, [h('h3', { 'class': 'lvlh' }, [btn]), h('div', { 'class': 'lvlbody', id: id, hidden: open ? null : true }, open ? subjectGroups(cs) : null)]));
      });
      nodes.push(h('div', { 'class': 'lvls' }, folders));
      return nodes;
    }

    /* ---------- stage 2: tick the sections ---------- */
    function renderTree(m, shown, t) {
      var out = [], blocks = buildTree(m, shown, t.byGroup);
      blocks.forEach(function (b) {
        var sec = [];
        if (m.topics.length) { sec.push(h('h4', { 'class': 'thead' }, [b.topic ? 'Topic: ' + b.topic : 'No topic title', h('span', { 'class': 'pill', text: Util.plural(b.groups.reduce(function (n, g) { return n + g.members.length; }, b.loose.length), 'section') })])); }
        if (b.groups.length) { sec.push(h('ul', { 'class': 'groups' }, b.groups.map(groupNode))); }
        if (b.loose.length) {
          if (b.groups.length) { sec.push(h('h4', { 'class': 'lhead', text: 'Sections not linked to other parts (' + b.loose.length + ')' })); }
          sec.push(listOf(b.loose.map(function (c) { return rowNode(c); })));
        }
        out.push(h('section', { 'class': 'tblock' }, sec));
      });
      return out;
    }
    function dayName(k) { var i = Util.dayInfo(k); return i ? i[1] : k; }
    /* a section with no set time, as a chip under the grid: the main button ticks it like a grid block, the small i opens the drawer */
    function chipNode(c, canT) {
      var x = sx(c), n = String(c.class_nbr), info = compInfo(x.comp), on = isTicked(n);
      var full = c.course + ' ' + info.label + ' ' + c.section + (x.topic ? ', ' + titleCase(x.topic) : '') + ', class ' + n + ', ' + whenText(c);
      var main = h('button', { type: 'button', 'class': 'chipmain', 'data-tick': n, 'data-key': 'chip:' + n, 'aria-pressed': String(on), disabled: canT ? null : true, title: full,
        'aria-label': (canT ? 'Tick ' : '') + full, onclick: function () { onTick(n, !isTicked(n)); } }, [
        h('span', { 'class': 'bk', 'aria-hidden': 'true' }, [UI.icon('check', 14)]), info.label + ' ' + c.section, x.topic ? ' ' + titleCase(x.topic) : '']);
      var more = h('a', { 'class': 'chipinfo', href: Router.href('detail', { term: State.term, nbr: n }), 'aria-label': 'Details for ' + sectionLabel(c), title: 'Details', onclick: function (ev) { openSection(c, ev); }, text: 'i' });
      return h('li', { 'class': 'chip k-' + x.comp + (on ? ' on' : ''), 'data-nbr': n }, [main, more]);
    }
    function renderGrid(m, shown) {
      var wm = weekModel(shown), canT = canTick(), hours = (wm.hi - wm.lo) / 60, hpx = hours * PX_HOUR, out = [];
      /* nothing in view has a time, so an empty week would only be a blank table: show the "No set time" chips alone */
      if (!wm.days.some(function (d) { return d.blocks.length; })) {
        if (wm.extra.length) {
          out.push(h('p', { 'class': 'hint', text: 'None of these sections has a set meeting time, so there is no week to draw. Tick the ones you want below.' }),
            h('h4', { 'class': 'lhead', id: 'sp-offgrid', text: 'No set time (online / arranged) (' + wm.extra.length + ')' }),
            h('ul', { 'class': 'chips untimed', 'aria-labelledby': 'sp-offgrid' }, wm.extra.sort(byComp).map(function (c) { return chipNode(c, canT); })));
        }
        return out;
      }
      var cols = ['54px'].concat(wm.days.map(function (d) { return 'minmax(' + Math.max(118, d.lanes * 70) + 'px,1fr)'; }));
      var grid = h('div', { 'class': 'wk', style: 'grid-template-columns:' + cols.join(' ') });
      grid.appendChild(h('div', { 'class': 'wkh corner', 'aria-hidden': 'true' }));
      wm.days.forEach(function (d) { grid.appendChild(h('div', { 'class': 'wkh', text: dayName(d.key) })); });
      var times = h('div', { 'class': 'wkt', style: 'height:' + hpx + 'px', 'aria-hidden': 'true' });
      for (var i = 0; i < hours; i++) { times.appendChild(h('span', { style: 'top:' + (i * PX_HOUR) + 'px', text: Util.fmtTime(wm.lo + i * 60).replace(':00', '') })); }
      grid.appendChild(times);
      wm.days.forEach(function (d) {
        var body = h('div', { 'class': 'wkbody', style: 'height:' + hpx + 'px', 'data-day': d.key });
        d.blocks.forEach(function (b) {
          var c = b.c, x = sx(c), n = String(c.class_nbr), info = compInfo(x.comp), on = isTicked(n);
          var top = (b.s - wm.lo) * PX_HOUR / 60, ht = Math.max(36, (b.e - b.s) * PX_HOUR / 60 - 3), who = x.names.length ? x.names.map(function (nm) { return nm.split(/\s+/).pop(); }).join(', ') : '';
          /* extra lines under the "LEC 0100" line, most useful first: the topic title (when the course has topics), then room, then who; as many as the block is tall enough for */
          var extra = (x.topic ? [titleCase(x.topic)] : []).concat(b.room ? [b.room] : [], who ? [who] : []).slice(0, Math.max(0, Math.floor((ht - 6) / 14) - 1));
          var full = c.course + ' ' + info.label + ' ' + c.section + (x.topic ? ', ' + titleCase(x.topic) : '') + ', class ' + n + ', ' + dayName(d.key) + ' ' + Util.fmtTime(b.s) + ' to ' + Util.fmtTime(b.e) + (b.room ? ', ' + b.room : '');
          var main = h('button', { type: 'button', 'class': 'blkmain', 'data-tick': n, 'data-key': 'blk:' + d.key + ':' + n, 'aria-pressed': String(on), disabled: canT ? null : true, title: full,
            'aria-label': (canT ? 'Tick ' : '') + full, onclick: function () { onTick(n, !isTicked(n)); } }, [
            h('span', { 'class': 'bt' }, [h('span', { 'class': 'bk', 'aria-hidden': 'true' }, [UI.icon('check', 14)]), x.comp + ' ' + c.section]),
            extra.map(function (s, k) { return h('span', { 'class': 'bl' + (x.topic && k === 0 ? ' bw' : ''), text: s }); })]);
          var info2 = h('a', { 'class': 'blkinfo', href: Router.href('detail', { term: State.term, nbr: n }), 'aria-label': 'Details for ' + sectionLabel(c), title: 'Details', onclick: function (ev) { openSection(c, ev); }, text: 'i' });
          body.appendChild(h('div', { 'class': 'blk k-' + x.comp + (on ? ' on' : ''), 'data-nbr': n, style: 'top:' + top + 'px;height:' + ht + 'px;left:calc(' + (b.lane * 100 / b.lanes) + '% + 2px);width:calc(' + (100 / b.lanes) + '% - 4px)' }, [main, info2]));
        });
        grid.appendChild(body);
      });
      out.push(h('div', { 'class': 'wkscroll', tabindex: '0', role: 'region', 'aria-label': 'Week grid for ' + m.code + '. Scrolls sideways on a small screen.' }, [grid]));
      var kinds = {}; shown.forEach(function (c) { kinds[sx(c).comp] = 1; });
      var legend = h('ul', { 'class': 'legend', 'aria-label': 'Colours' }, Object.keys(kinds).sort(function (a, b) { return compInfo(a).order - compInfo(b).order; }).map(function (k) {
        return h('li', null, [h('i', { 'class': 'sw k-' + k, 'aria-hidden': 'true' }), compInfo(k).label]);
      }));
      out.push(legend, h('p', { 'class': 'hint', text: 'Click a block to tick it. Labs are striped and recitations are dotted. The small i opens the details. Weekend columns show only when a section meets then.' }));
      if (wm.extra.length) {
        out.push(h('h4', { 'class': 'lhead', id: 'sp-offgrid', text: 'No set time (online / arranged) (' + wm.extra.length + ')' }),
          h('ul', { 'class': 'chips untimed', 'aria-labelledby': 'sp-offgrid' }, wm.extra.sort(byComp).map(function (c) { return chipNode(c, canT); })));
      }
      return out;
    }
    function renderStage2(t, m) {
      var shown = sectionsShown(m), nodes = [], canT = canTick();
      nodes.push(h('h2', { 'class': 'stephd', id: 'sp-stage2', tabindex: '-1' }, [h('span', { 'class': 'stepn', text: '2' }), 'Tick the sections']));
      nodes.push(h('div', { 'class': 'crumb2' }, [
        h('button', { type: 'button', 'class': 'btn', 'data-key': 'back', onclick: backToCourses }, [UI.icon('back', 20), 'All courses']),
        h('h3', { 'class': 'cname', id: 'sp-course' }, [h('span', { 'class': 'mono', text: m.code }), ' ' + m.title]),
        h('span', { 'class': 'pill', text: summaryText(m) })
      ]));
      V.els.count.textContent = Util.plural(shown.length, 'section') + ' shown';
      var notes = [];
      if (m.sections.length === 1) { notes.push(canT ? 'This course has one section, so it is already ticked for you.' : 'This course has one section.'); }
      if (m.topics.length) { notes.push('This number covers ' + m.topics.length + ' different topics. They are grouped by topic title.'); }
      if (shown.length < m.sections.length && shown.length) { notes.push('Showing ' + shown.length + ' of ' + m.sections.length + ' sections, because the search or a filter is on.'); }
      notes.forEach(function (s) { nodes.push(h('p', { 'class': 'hint stagenote', text: s })); });
      if (!shown.length) {
        nodes.push(h('div', { 'class': 'card nomatch', role: 'status' }, [h('b', { text: 'No sections match. ' }), 'Check the spelling, or clear the search and the filters above.']));
        return nodes;
      }
      var allOn = shown.every(function (c) { return isTicked(c.class_nbr); });
      nodes.push(h('div', { 'class': 'selrow', role: 'group', 'aria-label': 'Ticking sections' }, [
        h('button', { type: 'button', 'class': 'btn sm', 'data-act': 'tickall', 'aria-pressed': String(allOn), disabled: canT ? null : true, onclick: function () { onTickMany(shown.map(function (c) { return String(c.class_nbr); }), !shown.every(function (c) { return isTicked(c.class_nbr); })); } }, ['Tick all shown (' + shown.length + ')']),
        h('button', { type: 'button', 'class': 'btn sm', 'data-act': 'linked', hidden: true, disabled: canT ? null : true, onclick: addLinked }, ['Add linked components']),
        h('button', { type: 'button', 'class': 'btn sm', 'data-act': 'whole', disabled: canT ? null : true, onclick: function () { onTickMany(m.sections.map(function (c) { return String(c.class_nbr); }), true); } }, ['Add every section of the course']),
        h('button', { type: 'button', 'class': 'btn sm', 'data-act': 'clear', onclick: function () { onTickMany(ticks(), false); } }, ['Clear all ticks'])
      ]));
      var body = S.view === 'week' ? renderGrid(m, shown) : renderTree(m, shown, t);
      return nodes.concat(body);
    }

    /* ---------- the page frame: built once per render, painted in place afterwards (typing and ticking never remount the page) ---------- */
    function build() {
      var els = {};
      els.h1 = h('h1', { id: 'page-title' });
      els.lead = h('p', { 'class': 'lead' });
      els.seg = h('div', { 'class': 'seg', role: 'group', 'aria-label': 'What do you want to do?' }, MODES.map(function (m) {
        return h('button', { type: 'button', 'data-mode': m[0], 'aria-pressed': 'false', onclick: function () { switchMode(m[0]); }, text: m[1] });
      }));
      els.title = UI.note({ cls: 'titlenote', tape: true, tilt: true }, [els.h1, els.lead, els.seg, h('p', { 'class': 'muted switchhint', text: 'You can switch at any time. Your ticks and your cart stay.' })]);
      els.steps = [0, 1, 2, 3].map(function (i) {
        var nd = h('span', { 'class': 'nd' }), lab = h('span', { 'class': 'sl' });
        var b = h('button', { type: 'button', 'class': 'yb', 'data-step': String(i + 1), onclick: function () { goStep(i + 1); } }, [nd, lab]);
        return { li: h('li', null, [b]), b: b, nd: nd, lab: lab };
      });
      els.path = h('ol', { 'class': 'ypath', 'aria-label': 'Your path' }, els.steps.map(function (s) { return s.li; }));
      /* the search tool note */
      els.q = h('input', { id: 'sp-q', type: 'search', autocomplete: 'off', spellcheck: 'false', 'aria-describedby': 'sp-count',
        placeholder: 'Search courses: cell biology, K 322, a class number or an instructor name', value: S.q, oninput: onQuery, onkeydown: onQueryKey });
      els.sugg = h('div', { 'class': 'sugg', role: 'group', 'aria-label': 'Instructors that match', hidden: true, onkeydown: onSuggKey });
      els.btnList = h('button', { type: 'button', 'aria-pressed': 'true', onclick: function () { setView('list'); } }, [UI.icon('list', 20), 'List']);
      els.btnWeek = h('button', { type: 'button', 'aria-pressed': 'false', onclick: function () { setView('week'); } }, [UI.icon('week', 20), 'Week grid']);
      els.viewSeg = h('span', { 'class': 'seg', role: 'group', 'aria-label': 'View', hidden: true }, [els.btnList, els.btnWeek]);
      els.mine = chip('Only my sections', onMine);
      els.grp = chip('Group by level', function () { S.grp = !S.grp; paintTool(); paintResults(); });
      els.kinds = chip('Show meeting types', function () { S.kinds = !S.kinds; paintTool(); paintResults(); });
      els.count = h('span', { 'class': 'muted shown', id: 'sp-count', role: 'status', 'aria-live': 'polite' });
      els.meNote = h('span', { 'class': 'menote', hidden: true });
      els.advBadge = h('span', { 'class': 'badge', hidden: true });
      els.advBtn = h('button', { type: 'button', 'class': 'btn', 'aria-expanded': 'false', 'aria-controls': 'sp-adv', onclick: toggleAdv }, [UI.icon('filter', 20), 'Advanced filtering', els.advBadge, UI.icon('down', 18)]);
      els.clear = h('button', { type: 'button', 'class': 'btn', hidden: true, onclick: clearFilters, text: 'Clear filters' });
      els.adv = buildAdv(els);
      els.me = buildMe(els);
      els.tool = h('div', { 'class': 'note tool' }, [
        h('span', { 'class': 'tape', 'aria-hidden': 'true' }),
        h('label', { 'class': 'lbl', 'for': 'sp-q', text: 'Search by course title, course number, class number or instructor' }), els.q, els.sugg,
        h('div', { 'class': 'togs' }, [els.viewSeg, els.mine, els.grp, els.kinds, els.count]), els.meNote,
        h('div', { 'class': 'advrow' }, [els.advBtn, els.clear]), els.adv, els.me
      ]);
      els.results = h('div', { 'class': 'results', id: 'sp-results' });
      /* the panel slot sits below the sections and is never repainted by the search page: a form being filled in survives every tick and keystroke above it */
      els.panel = h('div', { 'class': 'panelslot', id: 'sp-panel', 'data-hook': 'panel' });
      els.actions = h('div', { 'class': 'actions', id: 'sp-actions', 'data-hook': 'actions' });
      els.cartbar = h('div', { 'class': 'cartslot', id: 'sp-cartbar', 'data-hook': 'cartbar' });
      var nodes = [UI.back('#/', 'Back to the menu'), els.title, els.path];
      if (!canTick()) { nodes.push(UI.viewOnly()); }
      nodes.push(els.tool, els.results, els.panel, els.actions, els.cartbar);
      return { els: els, nodes: nodes };
    }
    function buildAdv(els) {
      var t = termObj(), names = t ? indexTerm(t).names : [];
      var lv = h('input', { id: 'f-level', type: 'text', inputmode: 'numeric', maxlength: '3', autocomplete: 'off', placeholder: '300', 'aria-describedby': 'f-level-h', value: S.level, oninput: function (ev) { S.level = ev.target.value; filtersChanged(); } });
      var ty = h('input', { id: 'f-type', type: 'text', autocomplete: 'off', list: 'f-type-l', placeholder: 'Lecture, lab', 'aria-describedby': 'f-type-h', value: S.type, oninput: function (ev) { S.type = ev.target.value; filtersChanged(); } });
      var tyL = h('datalist', { id: 'f-type-l' }, ['Lecture', 'Laboratory', 'Recitation', 'Seminar', 'Independent study'].map(function (s) { return h('option', { value: s }); }));
      var inn = h('input', { id: 'f-instr', type: 'text', autocomplete: 'off', list: 'f-instr-l', placeholder: 'Name', 'aria-describedby': 'f-instr-h', value: S.instr, oninput: function (ev) { S.instr = ev.target.value; filtersChanged(); } });
      var inL = h('datalist', { id: 'f-instr-l' }, names.map(function (s) { return h('option', { value: s }); }));
      var fr = h('input', { id: 'f-from', type: 'text', autocomplete: 'off', placeholder: '9:30 am', 'aria-describedby': 'f-from-h', value: S.from, oninput: function (ev) { S.from = ev.target.value; filtersChanged(); } });
      var to = h('input', { id: 'f-to', type: 'text', autocomplete: 'off', placeholder: '2:15 pm', 'aria-describedby': 'f-to-h', value: S.to, oninput: function (ev) { S.to = ev.target.value; filtersChanged(); } });
      els.days = DAYS.map(function (d) {
        var cb = h('input', { type: 'checkbox', 'data-day': d[0], 'aria-label': d[2], onchange: function () { S.days = cb.checked ? S.days.concat([d[0]]) : S.days.filter(function (x) { return x !== d[0]; }); filtersChanged(); } });
        cb.checked = S.days.indexOf(d[0]) >= 0;
        return h('label', { 'class': 'daybox' + (cb.checked ? ' on' : '') }, [cb, h('span', { 'aria-hidden': 'true', text: d[1] })]);
      });
      var box = h('div', { 'class': 'adv', id: 'sp-adv', role: 'group', 'aria-label': 'Advanced filtering', hidden: !S.adv ? true : null, onkeydown: function (ev) { if (ev.key === 'Escape') { ev.stopPropagation(); S.adv = false; paintTool(); els.advBtn.focus(); } } }, [
        field('f-level', 'Level', lv, '', 'w-lv'), field('f-type', 'Meeting type', ty, '', 'w-ty'), field('f-instr', 'Instructor', inn, '', 'w-in'), tyL, inL,
        h('fieldset', { 'class': 'days' }, [h('legend', { 'class': 'lbl', text: 'Meets on' }), h('div', { 'class': 'dayrow' }, els.days)]),
        h('div', { 'class': 'timepair' }, [field('f-from', 'Starts at or after', fr, '', 'w-tm'), field('f-to', 'Ends at or before', to, '', 'w-tm')])
      ]);
      return box;
    }
    function buildMe(els) {
      els.meIn = h('input', { id: 'sp-me-q', type: 'search', autocomplete: 'off', placeholder: 'Type part of your name', 'aria-describedby': 'sp-me-h', oninput: paintMeList });
      els.meList = h('div', { 'class': 'sugg melist', role: 'group', 'aria-label': 'Instructor names' });
      return h('div', { 'class': 'mepick', id: 'sp-me', role: 'group', 'aria-labelledby': 'sp-me-t', hidden: true, onkeydown: function (ev) { if (ev.key === 'Escape') { ev.stopPropagation(); closeMe(true); } } }, [
        h('h3', { id: 'sp-me-t', text: 'Pick your name' }),
        h('p', { 'class': 'hint', id: 'sp-me-h', text: 'These are the instructor names on this term\'s classes. We remember your pick on this device, so you only do this once.' }),
        h('label', { 'class': 'lbl', 'for': 'sp-me-q', text: 'Your name' }), els.meIn, els.meList,
        h('div', { 'class': 'mebtns' }, [h('button', { type: 'button', 'class': 'btn', onclick: function () { closeMe(true); }, text: 'Cancel' }),
          h('button', { type: 'button', 'class': 'btn', 'data-act': 'forget', onclick: function () { setMe(''); S.mine = false; closeMe(true); afterFilterChange(); say('Your name is forgotten on this device.'); }, text: 'Forget my name' })])
      ]);
    }

    /* ---------- painting ---------- */
    function paintTitle() {
      var els = V.els, mode = State.mode, tt = TITLES[mode];
      els.h1.textContent = tt[0]; els.lead.textContent = tt[1];
      Array.prototype.forEach.call(els.seg.children, function (b) { setPressed(b, b.getAttribute('data-mode') === mode); });
      document.title = tt[0] + ' · ' + BRAND;
    }
    function stepState() {
      var nt = ticks().length, cartN = Cart.count(State.term);
      var cur = !S.course ? 1 : (nt === 0 ? (cartN > 0 ? 4 : 2) : 3);
      return { cur: cur, done: [!!S.course || nt > 0, nt > 0 || cartN > 0, cartN > 0, false] };
    }
    function paintSteps() {
      var st = stepState(), labels = ['Pick a course', 'Tick the sections', STEP3[State.mode], 'Check and send'];
      V.els.steps.forEach(function (s, i) {
        var isCur = st.cur === i + 1, isDone = st.done[i] && !isCur;
        s.li.className = isCur ? 'cur' : (isDone ? 'done' : '');
        s.lab.textContent = labels[i];
        Util.clear(s.nd);
        if (isDone) { s.nd.appendChild(UI.icon('check', 18)); } else { s.nd.textContent = String(i + 1); }
        if (isCur) { s.b.setAttribute('aria-current', 'step'); } else { s.b.removeAttribute('aria-current'); }
        s.b.setAttribute('aria-label', 'Step ' + (i + 1) + ': ' + labels[i] + (isDone ? ', done' : '') + (isCur ? ', you are here' : ''));
      });
    }
    function setHint(id, text) { var e = document.getElementById(id); if (e) { e.textContent = text; } }
    function paintTool() {
      var els = V.els, me = getMe(), n = advCount();
      setPressed(els.mine, S.mine && !!me); setPressed(els.grp, S.grp); setPressed(els.kinds, S.kinds);
      els.viewSeg.hidden = !S.course; setPressed(els.btnList, S.view === 'list'); setPressed(els.btnWeek, S.view === 'week');
      els.adv.hidden = !S.adv; els.advBtn.setAttribute('aria-expanded', String(S.adv));
      els.advBadge.hidden = !n; els.advBadge.textContent = String(n); els.clear.hidden = !n;
      els.advBtn.setAttribute('aria-label', 'Advanced filtering' + (n ? ', ' + Util.plural(n, 'filter') + ' on' : ''));
      var lvN = parseLevel(S.level), fr = S.from.trim() ? parseTime(S.from) : null, to = S.to.trim() ? parseTime(S.to) : null;
      setHint('f-level-h', !S.level.trim() ? '100 to 600' : (lvN == null ? 'Try 100, 200 or 300' : lvN + ' level'));
      setHint('f-type-h', 'Lecture, lab, recitation');
      setHint('f-instr-h', 'Part of a name');
      setHint('f-from-h', !S.from.trim() ? 'Any time' : (fr == null ? 'Try 9:30 am' : 'From ' + Util.fmtTime(fr)));
      setHint('f-to-h', !S.to.trim() ? 'Any time' : (to == null ? 'Try 2:15 pm' : 'Until ' + Util.fmtTime(to)));
      els.days.forEach(function (lab) { lab.className = 'daybox' + (lab.firstChild.checked ? ' on' : ''); });
      els.meNote.hidden = !(S.mine && me);
      if (S.mine && me) {
        Util.clear(els.meNote);
        els.meNote.appendChild(document.createTextNode('Showing sections taught by ' + me + '. '));
        els.meNote.appendChild(h('button', { type: 'button', 'class': 'linkbtn', onclick: openMe, text: 'Change name' }));
      }
    }
    function paintSugg() {
      var els = V.els, t = termObj(), q = S.q.trim(), list = [];
      if (t && !S.suggOff && q.length >= 2 && !/^\d+$/.test(q)) {
        var toks = tokens(q);
        list = indexTerm(t).names.filter(function (nm) { var l = nm.toLowerCase(); return l !== q.toLowerCase() && toks.every(function (w) { return l.indexOf(w) >= 0; }); }).slice(0, 6);
      }
      Util.clear(els.sugg);
      els.sugg.hidden = !list.length;
      list.forEach(function (nm, i) {
        els.sugg.appendChild(h('button', { type: 'button', 'class': 'sg', 'data-sugg': String(i), onclick: function () { S.q = nm; els.q.value = nm; S.jump = null; S.suggOff = true; afterFilterChange(); els.q.focus(); } }, [nm, h('span', { 'class': 'muted', text: ' instructor' })]));
      });
    }
    function paintMeList() {
      var els = V.els, t = termObj(), q = els.meIn.value.trim().toLowerCase(), toks = q.split(/\s+/).filter(Boolean);
      Util.clear(els.meList);
      var names = t ? indexTerm(t).names.filter(function (nm) { return toks.every(function (w) { return nm.toLowerCase().indexOf(w) >= 0; }); }) : [];
      if (!names.length) { els.meList.appendChild(h('p', { 'class': 'hint', text: 'No instructor name matches. Check the spelling.' })); return; }
      names.slice(0, 40).forEach(function (nm) {
        els.meList.appendChild(h('button', { type: 'button', 'class': 'sg', onclick: function () { setMe(nm); S.mine = true; closeMe(false); afterFilterChange(); V.els.mine.focus(); say('Showing only sections taught by ' + nm + '.'); }, text: nm }));
      });
      if (names.length > 40) { els.meList.appendChild(h('p', { 'class': 'hint', text: 'Type more of your name to narrow the list.' })); }
    }
    function openMe() { var els = V.els; els.me.hidden = false; S.meOpen = true; els.meIn.value = ''; paintMeList(); els.meIn.focus(); }
    function closeMe(refocus) { var els = V.els; els.me.hidden = true; S.meOpen = false; if (refocus) { els.mine.focus(); } }
    function paintResults(focusKey, fresh) {
      var els = V.els, t = termObj(), nodes;
      els.results.className = 'results' + (fresh ? ' fresh' : '');
      Util.clear(els.results);
      if (!t) { return; }
      var idx = indexTerm(t);
      if (S.course && !idx.by[S.course]) { S.course = null; S.jump = null; }
      var filtering = isFiltering();
      if (filtering !== S.wasFiltering) { S.folders = {}; S.wasFiltering = filtering; }
      if (!idx.list.length) {
        els.count.textContent = '';
        Util.append(els.results, h('div', { 'class': 'card nomatch', role: 'status' }, [h('b', { text: 'No classes are listed for this term yet. ' }), 'Check back after the department has loaded the schedule.']));
        return;
      }
      nodes = S.course ? renderStage2(t, idx.by[S.course]) : renderStage1(t);
      Util.append(els.results, nodes);
      syncTickUI(); syncCart();
      if (focusKey) { focusKeyed(focusKey); }
      var found = jumpActive() ? els.results.querySelector('[data-nbr="' + S.jump + '"]') : null;
      if (found) { found.className += ' found'; found.scrollIntoView({ block: 'nearest' }); }
    }
    function focusKeyed(key) {
      var els = V.els.results.querySelectorAll('[data-key]'), i;
      for (i = 0; i < els.length; i++) { if (els[i].getAttribute('data-key') === key) { els[i].focus(); return true; } }
      return false;
    }
    /* tick states are repainted in place so focus stays where it is */
    function syncTickUI() {
      var els = V.els, on = {}, each = Array.prototype.forEach, t = termObj();
      ticks().forEach(function (n) { on[n] = 1; });
      each.call(els.results.querySelectorAll('[data-tick]'), function (el) {
        var n = el.getAttribute('data-tick'), isOn = !!on[n];
        if (el.tagName === 'INPUT') { el.checked = isOn; } else { el.setAttribute('aria-pressed', String(isOn)); }
        var host = el.closest('[data-nbr]');
        if (host) { host.className = host.className.replace(/\s*\bon\b/g, '') + (isOn ? ' on' : ''); }
      });
      each.call(els.results.querySelectorAll('[data-gtick]'), function (b) {
        var m = b.getAttribute('data-gtick').split(',');
        b.setAttribute('aria-pressed', String(m.every(function (n) { return on[n]; })));
      });
      var tickall = els.results.querySelector('[data-act="tickall"]');
      if (tickall && S.course && t) {
        var shown = sectionsShown(indexTerm(t).by[S.course]);
        tickall.setAttribute('aria-pressed', String(shown.length > 0 && shown.every(function (c) { return on[String(c.class_nbr)]; })));
      }
      var linked = els.results.querySelector('[data-act="linked"]');
      if (linked && t) { linked.hidden = !linkedOf(ticks(), t).length; }
      var clear = els.results.querySelector('[data-act="clear"]');
      if (clear) { clear.disabled = !ticks().length; }
    }
    function syncCart() {
      if (!V) { return; }
      var map = {}, label = { edit: 'In cart: edit', remove: 'In cart: removal', add: 'In cart: a new section like this' };
      Cart.items(State.term).forEach(function (it) {
        if (!label[it.kind]) { return; }
        if (it.kind === 'add') { if (it.model && it.model.t === State.term && it.model.n) { map[it.model.n] = label.add; } return; }
        (it.targets ? it.targets.map(function (x) { return x.class_nbr; }) : [it.class_nbr]).forEach(function (n) { if (n) { map[n] = label[it.kind]; } });
      });
      Array.prototype.forEach.call(V.els.results.querySelectorAll('[data-incart]'), function (el) {
        var txt = map[el.getAttribute('data-incart')] || '';
        el.hidden = !txt; el.textContent = txt;
      });
    }
    function paintActions() {
      var els = V.els, n = ticks().length, mode = State.mode, hook = { edit: 'editTicked', add: 'addLike', remove: 'reviewRemove' }[mode];
      Util.clear(els.actions);
      if (!canTick() || (!S.course && !n)) { return; }
      var ready = !!hooks[hook] && n > 0;
      var btn = h('button', { type: 'button', 'class': 'btn primary big', 'data-act': hook, disabled: ready ? null : true, onclick: function () { if (hooks[hook]) { hooks[hook](api()); } } }, [ACTION[mode]]);
      els.actions.appendChild(h('div', { 'class': 'note actnote', role: 'region', 'aria-label': 'What to do with the ticked sections' }, [
        h('b', { 'class': 'actn', text: Util.plural(n, 'section') + ' ticked' }), btn,
        h('span', { 'class': 'muted', text: !n ? 'Tick at least one section first.' : (hooks[hook] ? '' : 'This step is not available yet.') })]));
    }
    function paintAll() { paintTitle(); paintTool(); paintSugg(); paintResults(null, true); paintActions(); paintSteps(); }

    /* ---------- actions ---------- */
    function afterFilterChange() { paintTool(); paintSugg(); paintResults(); paintActions(); paintSteps(); }
    function filtersChanged() { S.jump = null; afterFilterChange(); }
    function afterTicks() { syncTickUI(); paintActions(); paintSteps(); say(Util.plural(ticks().length, 'section') + ' ticked.'); }
    function onTick(n, on) { setMany([n], on); afterTicks(); }
    function onTickMany(nbrs, on) { setMany(nbrs, on); afterTicks(); }
    function addLinked() {
      var t = termObj(), more = t ? linkedOf(ticks(), t) : [];
      setMany(more, true); afterTicks();
      say('Added ' + Util.plural(more.length, 'linked part') + '.');
    }
    function clearFilters() { S.level = ''; S.type = ''; S.instr = ''; S.from = ''; S.to = ''; S.days = []; S.jump = null; ['f-level', 'f-type', 'f-instr', 'f-from', 'f-to'].forEach(function (id) { var e = document.getElementById(id); if (e) { e.value = ''; } });
      V.els.days.forEach(function (l) { l.firstChild.checked = false; }); afterFilterChange(); }
    function toggleAdv() { S.adv = !S.adv; paintTool(); if (S.adv) { var f = document.getElementById('f-level'); if (f) { f.focus(); } } }
    function setView(v) { S.view = v; paintTool(); paintResults(); }
    function onMine() {
      if (!getMe()) { openMe(); return; }
      S.mine = !S.mine; S.jump = null; afterFilterChange();
      say(S.mine ? 'Showing only your sections.' : 'Showing everyone\'s sections.');
    }
    /* a class number that exists in this term jumps straight to its section: its course opens with that section ticked */
    function maybeJump() {
      var t = termObj(), q = S.q.trim();
      if (S.jump && q !== S.jump) { S.course = null; S.jump = null; }
      if (!t || !/^\d{4,6}$/.test(q) || !t.byNbr[q]) { return false; }
      var c = t.byNbr[q];
      S.course = c.course; S.jump = q;
      if (canTick()) { setMany([q], true); }
      return true;
    }
    function onQuery(ev) {
      S.q = ev.target.value; S.suggOff = false;
      var jumped = maybeJump();
      afterFilterChange();
      if (jumped) { var t = termObj(), c = t.byNbr[S.jump]; say('Class ' + S.jump + ' is ' + sectionLabel(c) + (canTick() ? '. It is ticked.' : '.')); }
    }
    function onQueryKey(ev) {
      var first = V.els.sugg.querySelector('button');
      if (ev.key === 'ArrowDown' && first && !V.els.sugg.hidden) { ev.preventDefault(); first.focus(); }
      else if (ev.key === 'Escape' && !V.els.sugg.hidden) { ev.preventDefault(); S.suggOff = true; paintSugg(); }
    }
    function onSuggKey(ev) {
      var btns = Array.prototype.slice.call(V.els.sugg.querySelectorAll('button')), i = btns.indexOf(document.activeElement);
      if (ev.key === 'ArrowDown' && i < btns.length - 1) { ev.preventDefault(); btns[i + 1].focus(); }
      else if (ev.key === 'ArrowUp') { ev.preventDefault(); if (i > 0) { btns[i - 1].focus(); } else { V.els.q.focus(); } }
      else if (ev.key === 'Escape') { ev.preventDefault(); S.suggOff = true; paintSugg(); V.els.q.focus(); }
    }
    function pickCourse(code) {
      var t = termObj(), m = indexTerm(t).by[code];
      S.course = code; S.jump = null;
      if (m && m.sections.length === 1 && canTick()) { setMany([String(m.sections[0].class_nbr)], true); }
      paintTool(); paintResults(); paintActions(); paintSteps();
      var h2 = document.getElementById('sp-stage2');
      if (h2) { h2.focus({ preventScroll: true }); h2.scrollIntoView({ block: 'start' }); }
      if (m) { say(m.code + ' ' + m.title + ': ' + summaryText(m) + '.'); }
    }
    function backToCourses() {
      var code = S.course;
      S.course = null; S.jump = null;
      paintTool(); paintResults('course:' + code, true); paintActions(); paintSteps();
    }
    function switchMode(mode) {
      if (!setMode(mode)) { return; }
      try { window.history.replaceState(null, '', Router.href('search', {}, { mode: mode })); } catch (e) { /* the hash is only a bookmark */ }
      paintTitle(); paintActions(); paintSteps();
      say(TITLES[mode][0] + '. Your ticks and your cart stay.');
    }
    function goStep(i) {
      var els = V.els;
      if (i === 1) { S.course = null; S.jump = null; paintTool(); paintResults(); paintActions(); paintSteps(); els.q.focus(); els.results.scrollIntoView({ block: 'start' }); }
      else if (i === 2) {
        var h2 = document.getElementById('sp-stage2');
        if (h2) { h2.focus({ preventScroll: true }); h2.scrollIntoView({ block: 'start' }); } else { say('Pick a course first.'); els.q.focus(); }
      } else if (i === 3) {
        if (hooks.step3 && hooks.step3(api()) !== false) { return; }   /* a hook that does not handle this mode returns false and the default below runs */
        var b = els.actions.querySelector('button');
        if (!ticks().length) { say('Tick at least one section first.'); (els.results.querySelector('input[type=checkbox]') || els.q).focus(); }
        else { els.actions.scrollIntoView({ block: 'center' }); say(els.actions.textContent.replace(/\s+/g, ' ').trim()); if (b) { b.focus(); } }
      } else { Router.go(Router.href('checkout')); }
    }
    function subscribe() {
      if (subscribed) { return; }
      subscribed = true;
      Bus.on('term', function () { S.course = null; S.jump = null; S.folders = {}; });
      Bus.on('cart', function () { if (V && document.body.getAttribute('data-route') === 'search') { syncCart(); paintSteps(); } });
    }
    var BOARD = { title: function () { return TITLES[State.mode][0]; }, render: function (ctx) {
      subscribe();
      if (typeof ctx.query.q === 'string' && ctx.query.q !== '') { S.q = ctx.query.q; S.suggOff = true; maybeJump(); }
      V = build();
      paintAll();
      if (hooks.cartBar) { hooks.cartBar(V.els.cartbar, api()); }
      return V.nodes;
    } };
    Boards.register('search', BOARD);

    return {
      hooks: hooks, state: function () { return JSON.parse(JSON.stringify(S)); }, ticks: ticks, isTicked: isTicked, sections: tickedSections, canTick: canTick,
      tick: function (n, on) { var ok = setMany([n], on !== false); if (V) { afterTicks(); } return ok; },
      setTicks: function (list) { var ok = setTicks(list); if (V) { afterTicks(); } return ok; },
      linked: function () { var t = termObj(); return t ? linkedOf(ticks(), t) : []; },
      repaint: function () { if (V) { paintAll(); } }, slot: function (name) { return V ? (V.els[name === 'actions' ? 'actions' : (name === 'panel' ? 'panel' : 'cartbar')] || null) : null; },
      me: getMe, setMe: setMe, modes: MODES.map(function (m) { return m[0]; }), levels: LEVELS,
      pure: { levelLabel: levelLabel, hueOf: hueOf, sx: sx, compInfo: compInfo, roomText: roomText, sectionLabel: sectionLabel, titleCase: titleCase, subjectOf: subjectOf, numberOf: numberOf, levelOf: levelOf, parseLevel: parseLevel, parseTime: parseTime, compCode: compCode, matchQuery: matchQuery,
        passes: passes, indexTerm: indexTerm, summaryText: summaryText, buildTree: buildTree, weekModel: weekModel, linkedOf: linkedOf, whenText: whenText }
    };
  })();

  /* ======================================================================= 11c  DETAIL */
  /* The section drawer (opened from a section on the search page), the "All details, including SIS fields" pop-up, and the #/class/<term>/<nbr> page.
   * All three read the same pure helpers below, and the pop-up is driven entirely by manifest.fields: nothing about a field is hard-coded here except
   * which value is never shown. fieldRows(c) is the one place a field turns into text. */
  var Detail = (function () {
    var sp = Search.pure, WK = ['M', 'T', 'W', 'R', 'F'], PX = 26;
    /* groups that get a column of their own; every other group (basic, grading, notes, anything new) goes in the full-width "everything else" section */
    var COLUMN_GROUPS = ['simple', 'enrollment', 'meeting', 'structure'];
    var HIDDEN_WHY = {
      notes: 'Hidden for now. Class notes stay off CorkBoard until they are confirmed as public.',
      notes_to_registrar: 'Faculty can request a Registrar note; existing notes are not shown here.'
    };
    /* a value is shown only for a field the manifest calls public; class notes are held back on top of that (the backend sends null, the site does not rely on it) */
    function isHidden(f) { return !f.public || f.key === 'notes'; }
    function hiddenText(f) { return HIDDEN_WHY[f.key] || 'Not shown here.'; }
    /* "5.00" -> "5 credit hours"; "1.00 - 3.00" -> "1 to 3 credit hours"; null -> "Not recorded" */
    function creditsText(v) {
      if (v === null || v === undefined || String(v).trim() === '') { return 'Not recorded'; }
      var m = /^\s*(\d+(?:\.\d+)?)\s*(?:-|to)?\s*(\d+(?:\.\d+)?)?\s*$/.exec(String(v));
      if (!m) { return String(v); }
      var a = Number(m[1]), b = m[2] === undefined ? null : Number(m[2]);
      if (b === null || b === a) { return a + (a === 1 ? ' credit hour' : ' credit hours'); }
      return a + ' to ' + b + ' credit hours';
    }
    function linkedOf(c, term) { return c.group && term && term.byGroup[c.group] ? term.byGroup[c.group] : [c]; }
    /* the plain value of a catalog key for one class: class.sis[key] first, then the same fact kept on the class itself */
    function rawValue(c, key, term) {
      var sis = c.sis || {}, v = sis[key];
      if (v !== undefined && v !== null && v !== '' && !(Array.isArray(v) && !v.length)) { return v; }
      var m0 = (c.meetings || [])[0] || {}, x = sp.sx(c);
      switch (key) {
        case 'days': return m0.days || null;
        case 'start_time': return m0.start || null;
        case 'end_time': return m0.end || null;
        case 'room': return m0.room || null;
        case 'cap': return typeof c.cap === 'number' ? c.cap : null;
        case 'enrolled': return typeof c.enrolled === 'number' ? c.enrolled : null;
        case 'instructor': return x.names.length ? x.names.join('; ') : null;
        case 'component': return /^[A-Z]{2,4}$/.test(x.comp) ? x.comp : null;
        case 'topic': return c.topic || null;
        case 'group': return c.group || null;
        case 'combined_with': return c.combined_with && c.combined_with.length ? c.combined_with : null;
        default: return null;
      }
    }
    /* the words a person reads for one field of one class */
    function fieldText(c, f, term) {
      var v = rawValue(c, f.key, term);
      if (v === null) { return 'Not recorded'; }
      if (f.key === 'credits') { return creditsText(v); }
      if (f.key === 'topic') { return sp.titleCase(String(v)); }
      if (f.key === 'group') { var n = linkedOf(c, term).length; return n > 1 ? 'Linked with ' + Util.plural(n - 1, 'other part') + ' (group ' + String(v).split('#').pop() + ')' : 'Not linked to other parts'; }
      if (f.key === 'days') { return Fields.daysFull(v) || Fields.valueText(f.key, v); }
      return Fields.valueText(f.key, v);
    }
    /* every manifest field, in manifest order: {key, label, group, explain, requestable, hidden, text} */
    function fieldRows(c, term) {
      return Fields.all().map(function (f) {
        /* instructor_role is not a public SIS column, but each person's role comes with the class, so it is shown as "Name - Role" */
        var people = f.key === 'instructor_role' ? peopleList(c) : null, hid = isHidden(f) && !people;
        if (people) { return { key: f.key, label: f.label, group: f.group, kind: f.kind, explain: f.explain || '', requestable: !!f.requestable, hidden: false, text: people.length ? people.join('; ') : 'Not recorded' }; }
        return { key: f.key, label: f.label, group: f.group, kind: f.kind, explain: f.explain || '', requestable: !!f.requestable, hidden: hid, text: hid ? hiddenText(f) : fieldText(c, f, term) };
      });
    }
    /* [{id, label, rows}]: the four column groups first, then the rest, each in the manifest's group order; an unknown group still shows, under its own name */
    function groupRows(rows) {
      var ids = Fields.groups.map(function (g) { return g.id; }), labels = {}, out = [];
      Fields.groups.forEach(function (g) { labels[g.id] = g.label; });
      rows.forEach(function (r) { if (ids.indexOf(r.group) < 0) { ids.push(r.group); labels[r.group] = r.group ? r.group.charAt(0).toUpperCase() + r.group.slice(1) : 'Other'; } });
      ids.forEach(function (id) { var rs = rows.filter(function (r) { return r.group === id; }); if (rs.length) { out.push({ id: id, label: labels[id], rows: rs }); } });
      return { columns: out.filter(function (g) { return COLUMN_GROUPS.indexOf(g.id) >= 0; }), rest: out.filter(function (g) { return COLUMN_GROUPS.indexOf(g.id) < 0; }) };
    }
    function seatsInfo(c) {
      var cap = c.cap, enr = typeof c.enrolled === 'number' ? c.enrolled : null;
      if (typeof cap !== 'number' || cap <= 0 || enr === null) {
        return { line: enr === null ? 'Seats not recorded' : enr + ' enrolled, no seat limit recorded', pct: null, note: '' };
      }
      var open = cap - enr, note = open > 0 ? open + ' open' : (open === 0 ? 'full' : 'over by ' + (-open));
      return { line: enr + ' of ' + cap + ' seats filled', pct: Math.max(0, Math.min(100, Math.round(100 * enr / cap))), note: note, full: open <= 0 };
    }
    /* open to enroll, or needs somebody's permission, in words (never invents a value: no consent recorded says so) */
    function permission(c) {
      var v = (c.sis || {}).consent;
      if (v === null || v === undefined || v === '') { return { open: null, head: 'Not recorded', text: '' }; }
      var ch = Fields.choice('consent', v), open = String(v) === 'N';
      if (!ch) { return { open: open, head: open ? 'Open' : 'Permission needed', text: String(v) }; }
      return { open: open, head: open ? 'Open' : 'Permission needed', text: open ? ch.explain || ch.label : ch.label + '. ' + (ch.explain || '') };
    }
    /* "Name - Primary instructor" for each person, from class.instructors[].role (the manifest's choice label when the role is a code); no role -> just the name */
    function peopleList(c) {
      return (c.instructors || []).filter(function (i) { return i && i.name; }).map(function (i) {
        var r = i.role, ch = r ? Fields.choice('instructor_role', r) : null, label = ch ? ch.label : r;
        return label ? i.name + ' - ' + label : i.name;
      });
    }
    function enrlStatusText(c) { var v = (c.sis || {}).enrl_status; return v ? Fields.valueText('enrl_status', v) : ''; }
    function titleOf(c) { return sp.titleCase(c.topic || c.title) || c.course; }
    function subOf(c) { return c.course + ' · Section ' + c.section + ' · ' + sp.compInfo(sp.sx(c).comp).label + ' · Class ' + c.class_nbr; }

    /* ---------- the course week: this class and the parts linked to it, drawn over the rest of the course ---------- */
    function miniWeek(c, term) {
      var all = (term && term.byCourse[c.course]) || [c], linked = linkedOf(c, term), have = {};
      linked.forEach(function (o) { have[String(o.class_nbr)] = 1; });
      var wm = sp.weekModel(linked), range = sp.weekModel(all.length <= 80 ? all : linked), lo = Math.min(wm.lo, range.lo), hi = Math.max(wm.hi, range.hi);
      var drawn = wm.days.some(function (d) { return d.blocks.length; });
      if (!drawn) { return h('p', { 'class': 'muted', text: 'This section has no set weekday meeting time, so there is nothing to draw.' }); }
      var hours = (hi - lo) / 60, ht = hours * PX, cur = String(c.class_nbr);
      var times = h('div', { 'class': 'mt', 'aria-hidden': 'true' }, [h('div', { 'class': 'mh' })]);
      for (var i = 0; i < hours; i++) { times.appendChild(h('div', { 'class': 'mtt', style: 'height:' + PX + 'px', text: Util.fmtTime(lo + i * 60).replace(':00', '') })); }
      var cols = wm.days.map(function (d) {
        var info = Util.dayInfo(d.key), body = h('div', { 'class': 'mb', style: 'height:' + ht + 'px' });
        if (all.length <= 80) {
          all.forEach(function (o) {
            if (have[String(o.class_nbr)]) { return; }
            sp.sx(o).ms.forEach(function (m) {
              if (m.s === null || m.days.indexOf(d.key) < 0) { return; }
              var e = m.e === null || m.e <= m.s ? m.s + 50 : m.e, a = Math.max(m.s, lo), b = Math.min(e, hi);
              if (b > a) { body.appendChild(h('div', { 'class': 'bb', style: 'top:' + ((a - lo) * PX / 60) + 'px;height:' + Math.max(3, (b - a) * PX / 60) + 'px' })); }
            });
          });
        }
        d.blocks.forEach(function (b) {
          var x = sp.sx(b.c), on = String(b.c.class_nbr) === cur, top = (b.s - lo) * PX / 60, bh = Math.max(18, (b.e - b.s) * PX / 60 - 2);
          body.appendChild(h('div', { 'class': 'blk mw k-' + x.comp + (on ? ' on' : ''), style: 'top:' + top + 'px;height:' + bh + 'px;left:calc(' + (b.lane * 100 / b.lanes) + '% + 2px);width:calc(' + (100 / b.lanes) + '% - 4px)',
            text: x.comp + ' ' + b.c.section }));
        });
        return h('div', { 'class': 'mc' }, [h('div', { 'class': 'mh', text: info ? info[1] : d.key }), body]);
      });
      return h('div', { 'class': 'mwk', 'aria-hidden': 'true' }, [times].concat(cols));
    }
    /* the same linked parts as words: this is what a screen reader and a keyboard use. pick(c) opens another part. */
    function partsList(c, term, pick) {
      var linked = linkedOf(c, term).slice().sort(function (a, b) { return a === c ? -1 : b === c ? 1 : 0; });
      var items = linked.map(function (o) {
        var x = sp.sx(o), info = sp.compInfo(x.comp), here = o === c;
        var line = [h('span', { 'class': 'ctag k-' + x.comp, text: info.label }), ' Section ' + o.section + ', ' + sp.whenText(o) + (sp.roomText(o) ? ', ' + sp.roomText(o) : '')];
        if (here) { return h('li', { 'class': 'part here' }, [line, h('b', { 'class': 'thisone', text: ' (this section)' })]); }
        return h('li', { 'class': 'part' }, [h('button', { type: 'button', 'class': 'linkbtn', 'data-part': String(o.class_nbr), 'aria-label': 'Open ' + sp.sectionLabel(o), onclick: function () { pick(o); } }, line)]);
      });
      return h('ul', { 'class': 'parts', 'aria-label': linked.length > 1 ? 'This section and the parts linked to it' : 'This section' }, items);
    }

    /* ---------- the drawer / page body ---------- */
    function fact(label, value) { return h('div', { 'class': 'fct' }, [h('dt', { text: label }), h('dd', null, value)]); }
    function bodyNodes(c, term, pick) {
      var x = sp.sx(c), seats = seatsInfo(c), perm = permission(c), room = sp.roomText(c), status = enrlStatusText(c), credit = Fields.get('credits') ? fieldText(c, Fields.get('credits'), term) : creditsText((c.sis || {}).credits);
      var seatNodes = [h('span', { 'class': 'seatline', text: seats.line }), ' ', seats.note ? h('span', { 'class': 'tag soft seatnote' + (seats.full ? ' full' : ''), text: seats.note }) : null, ' ',
        status ? h('span', { 'class': 'tag soft', text: 'Enrollment ' + status.toLowerCase() }) : null];
      if (seats.pct !== null) {
        seatNodes.push(h('div', { 'class': 'meter', role: 'progressbar', 'aria-valuemin': '0', 'aria-valuemax': '100', 'aria-valuenow': String(seats.pct), 'aria-label': 'Seats filled' }, [h('i', { style: 'width:' + seats.pct + '%' })]));
      }
      var wl = (c.sis || {}).wait_cap;
      if (typeof wl === 'number' && wl > 0) { seatNodes.push(h('span', { 'class': 'muted waitl', text: 'The wait list holds up to ' + wl + '.' })); }
      var permNodes = perm.open === null ? [h('span', { 'class': 'muted', text: 'Not recorded' })]
        : [h('span', { 'class': 'tag permtag ' + (perm.open ? 'open' : 'ask'), text: perm.head }), ' ', perm.text];
      var facts = h('dl', { 'class': 'facts' }, [
        fact('When', sp.whenText(c)), fact('Room', room || 'No room listed'), fact('Taught by', x.names.length ? peopleList(c).join('; ') : 'No instructor listed'),
        fact('Seats', seatNodes), fact('Open or permission', permNodes), fact('Credit hours', credit)]);
      var notes = [];
      if (x.topic) { notes.push(h('p', { 'class': 'dn' }, [h('b', { text: 'Topic: ' }), sp.titleCase(x.topic)])); }
      if (c.combined_with && c.combined_with.length) { notes.push(h('p', { 'class': 'dn' }, [h('b', { text: 'Also taught as: ' }), c.combined_with.join(', ') + ' (combined with this class)'])); }
      notes.push(h('p', { 'class': 'dn hiddennote' }, [h('b', { text: 'Class notes: ' }), HIDDEN_WHY.notes]));
      var linkedN = linkedOf(c, term).length, wkId = Util.uid('dwk'), ntId = Util.uid('dnt'), wk = miniWeek(c, term);
      return [facts,
        h('section', { 'class': 'dsec', 'aria-labelledby': wkId }, [h('h3', { id: wkId, text: 'The course week' }),
          wk.classList.contains('mwk') ? h('p', { 'class': 'muted dhint', text: linkedN > 1 ? 'This section and its ' + Util.plural(linkedN - 1, 'linked part') + ' are shaded. Grey is the rest of the course.' : 'This section is shaded. Grey is the rest of the course.' }) : null,
          wk, partsList(c, term, pick)]),
        h('section', { 'class': 'dsec', 'aria-labelledby': ntId }, [h('h3', { id: ntId, text: 'About this class' }), notes])];
    }

    /* ---------- the All details pop-up body: every manifest field, label + value + plain-language explanation ---------- */
    function fieldNode(r) {
      var kids = [h('dt', null, [h('span', { 'class': 'fl', text: r.label }), ' ', h('span', { 'class': 'fbadge ' + (r.requestable ? 'req' : 'ro'), text: r.requestable ? 'Can request' : 'View only' })]),
        h('dd', { 'class': 'fv' + (r.hidden ? ' hid' : (r.text === 'Not recorded' ? ' none' : '')), text: r.text })];
      if (r.explain) { kids.push(h('dd', { 'class': 'fx', text: r.explain })); }
      return h('div', { 'class': 'fld2', 'data-field': r.key }, kids);
    }
    function groupNode(g) {
      var id = Util.uid('fg');
      return h('section', { 'class': 'fgrp', 'data-group': g.id, 'aria-labelledby': id }, [h('h3', { id: id, text: g.label }), h('dl', null, g.rows.map(fieldNode))]);
    }
    function fieldsNode(c, term) {
      var g = groupRows(fieldRows(c, term)), id = Util.uid('fall'), kids = [
        h('p', { 'class': 'fintro', text: 'This is everything SIS keeps for this class, in plain words. Fields marked Can request can be changed by sending a request to BigBoard. View only fields cannot.' }),
        h('div', { 'class': 'fcols' }, g.columns.map(groupNode))];
      if (g.rest.length) {
        kids.push(h('section', { 'class': 'fall', 'aria-labelledby': id }, [h('h3', { id: id, text: 'Everything else SIS can change' }), h('div', { 'class': 'fcols' }, g.rest.map(groupNode))]));
      }
      return h('div', { 'class': 'fdetail' }, kids);
    }
    function openAll(c, o) {
      var term = Data.term(State.term);
      return UI.dialog({ title: 'All details, including SIS fields', sub: subOf(c), cls: 'details-dialog', scroll: true, xClose: true, closeText: 'Close', body: fieldsNode(c, term), returnTo: o && o.returnTo });
    }

    /* ---------- the drawer ---------- */
    function triggerFor(nbr) { return document.querySelector('.row[data-nbr="' + nbr + '"] .seclink, .blk[data-nbr="' + nbr + '"] .blkinfo, .chip[data-nbr="' + nbr + '"] .chipinfo'); }
    function open(c, o) {
      o = o || {};
      var term = Data.term(State.term), cur = c, from = String(c.class_nbr), d = null, tickBtn = null, allBtn = null;
      function ticked() { return Search.isTicked(String(cur.class_nbr)); }
      function paintTick() {
        if (!tickBtn) { return; }
        var on = ticked();
        tickBtn.setAttribute('aria-pressed', String(on));
        tickBtn.textContent = on ? 'Ticked. Untick this section' : 'Tick this section';
      }
      function content(cc) {
        cur = cc;
        var foot = [];
        if (o.tick && Search.canTick()) {
          tickBtn = UI.btn({ cls: 'primary', onclick: function () { Search.tick(String(cur.class_nbr), !ticked()); paintTick(); UI.announce(ticked() ? 'Ticked.' : 'Unticked.'); } });
          foot.push(tickBtn);
          paintTick();
        } else { tickBtn = null; }
        allBtn = UI.btn({ text: 'All details, including SIS fields', icon: 'list', onclick: function () { openAll(cur); } });
        foot.push(allBtn);
        var extra = o.note ? o.note(cc, switchTo) : null;   /* a board may put its own note (a collision, sections that meet together) above the facts */
        return { title: titleOf(cc), sub: subOf(cc), body: (extra ? [extra] : []).concat(bodyNodes(cc, term, switchTo)), foot: foot };
      }
      function switchTo(o2) { d.setContent(content(o2)); d.el.focus(); UI.announce('Showing ' + sp.sectionLabel(o2) + '.'); }
      var first = content(c);
      d = UI.drawer({ title: first.title, sub: first.sub, body: first.body, foot: first.foot, cls: 'secdrawer', returnTo: function () { return (o.returnTo && o.returnTo(cur)) || triggerFor(from); } });
      UI.announce('Details for ' + sp.sectionLabel(c) + '.');
      return d;
    }

    /* ---------- the #/class/<term>/<nbr> page, in the same look ---------- */
    Boards.register('detail', { title: function (ctx) { var c = Data.classOf(ctx.params.term, ctx.params.nbr); return c ? c.course + ' ' + titleOf(c) : 'Class not found'; }, render: function (ctx) {
      var rt = ctx.params.term, c = Data.classOf(rt, ctx.params.nbr), label = ctx.termInfo ? ctx.termInfo.label : rt;
      if (!c) {
        return [UI.back('#/search', 'Back to find sections'), UI.titleNote('We could not find that class', 'Class ' + ctx.params.nbr + ' is not on the ' + label + ' schedule.', { tape: true })];
      }
      var term = ctx.term, nodes = [UI.back('#/search', 'Back to find sections'), UI.titleNote(titleOf(c), subOf(c) + ' · ' + label, { tape: true })];
      if (!Data.isOpen(rt)) { nodes.push(UI.viewOnly()); }
      var allBtn = UI.btn({ text: 'All details, including SIS fields', icon: 'list', cls: 'primary', onclick: function () { openAll(c, { returnTo: function () { return allBtn; } }); } });
      nodes.push(UI.note({ cls: 'detailnote', pin: true, id: 'class-detail' }, bodyNodes(c, term, function (o) { Router.go(Router.href('detail', { term: rt, nbr: String(o.class_nbr) })); }).concat([h('div', { 'class': 'dr-foot inline' }, [allBtn,
        UI.link({ href: Router.href('search', {}, { q: c.course }), text: 'Find more sections of ' + c.course })])])));
      return nodes;
    } });

    Search.hooks.openSection = function (c, api) { open(c, { tick: api && api.canRequest }); };
    return { open: open, openAll: openAll, fieldRows: fieldRows, fieldsNode: fieldsNode, groupRows: groupRows, bodyNodes: bodyNodes, miniWeek: miniWeek, seatsInfo: seatsInfo, permission: permission, creditsText: creditsText,
      pure: { fieldRows: fieldRows, groupRows: groupRows, fieldText: fieldText, rawValue: rawValue, creditsText: creditsText, seatsInfo: seatsInfo, permission: permission, isHidden: isHidden, peopleList: peopleList } };
  })();


/* ======================================================================= 11d  EDIT */
  /* The edit panel (Edit mode of the search page) and the bottom cart bar, both plugged into Search.hooks.
   *   panel  "Edit N ticked sections" opens BELOW the sections (slot "panel"). Simple tab: days, start and stop time, room request, seat cap, instructor.
   *          Advanced tab: every requestable catalog field outside the Simple group, with its current value and what changing it does. What is set
   *          applies to every ticked section at once. Each edited section becomes ONE cart line (kind edit): f = only the fields that differ from SIS,
   *          w = what SIS shows now, a = the as-of date. Editing a section again merges into its line.
   *   bar    count, latest change, "to check" flag, Undo (last 15), Empty cart (asks first), Review and check out, and a clash / limit warning.
   * Warnings explain and never block; only a true error (unreadable or out-of-hours time, stop not after start, cap not 0 to 500, credits outside the
   * course's range, a typed name that is not on the list, nothing changed) keeps the Add button off. The pure logic is exported as Cork.edit.pure. */
  var Edit = (function () {
    var sp = Search.pure, det = Detail.pure, hooks = Search.hooks, DAY_ORDER = 'MTWRFSU';
    var T_LO = 7 * 60, T_HI = 21 * 60, CAP_MAX = 500, NUM_MAX = 9999, TEXT_MAX = 1000;
    var KEEP_HINT = 'A room is a request, not a guarantee. BigBoard checks the schedule and confirms or suggests another room.';
    var E = fresh(), P = null, wired = false;

    function fresh() { return { open: false, tab: 'simple', nomeet: false, days: [], start: '', stop: '', room: '', cap: '', who: '', whoQ: '', rm: '', role: 'Prim Instr', action: 'Replace', adv: {}, suggOff: false }; }
    function termObj() { return Data.term(State.term); }
    function ticked() { return Search.sections(); }
    function say(msg) { UI.announce(msg); }
    function shortLabel(c) { return c.course + ' ' + sp.compInfo(sp.sx(c).comp).one + ' ' + c.section; }

    /* ---------------------------------------------------------------- pure: times, days, numbers */
    /* "09:30" (what a time box gives), "9:30 am", "2 pm", "14:15": minutes after midnight, or null */
    function readTime(str) {
      var s = String(str == null ? '' : str).trim(), m;
      if (!s) { return null; }
      m = /^(\d{1,2}):(\d{2})(?::\d{2})?$/.exec(s);
      if (m) { return +m[1] < 24 && +m[2] < 60 ? (+m[1]) * 60 + (+m[2]) : null; }
      return sp.parseTime(s);
    }
    function hhmm(min) { return Util.pad2(Math.floor(min / 60)) + ':' + Util.pad2(min % 60); }
    /* one time box: {state: empty|ok|bad, ok, min, text}. kind is start or stop; startMin is the start the stop is compared with. */
    function timeBox(str, kind, startMin) {
      var s = String(str == null ? '' : str).trim(), min = readTime(s);
      if (!s) { return { state: 'empty', ok: true, min: null, text: kind === 'start' ? 'Type a time or click the clock. Empty keeps the current start. Classes run 7:00 AM to 9:00 PM.' : 'Empty keeps the current stop time.' }; }
      if (min === null) { return { state: 'bad', ok: false, min: null, text: 'I could not read that as a time.' }; }
      if (min < T_LO || min > T_HI) { return { state: 'bad', ok: false, min: min, text: 'That is outside normal class hours (7:00 AM to 9:00 PM).' }; }
      if (kind === 'stop' && startMin !== null && startMin !== undefined && min <= startMin) { return { state: 'bad', ok: false, min: min, text: 'The stop time must be after the start time.' }; }
      return { state: 'ok', ok: true, min: min, text: 'Read as ' + Util.fmtTime(min) + (kind === 'stop' && startMin !== null && startMin !== undefined ? ', ' + (min - startMin) + ' minutes long.' : '.') };
    }
    function sortDays(list) { return DAY_ORDER.split('').filter(function (d) { return list.indexOf(d) >= 0; }).join(''); }
    function capCheck(str) {
      var s = String(str == null ? '' : str).trim();
      if (s === '') { return { empty: true }; }
      if (!/^\d+$/.test(s) || Number(s) > CAP_MAX) { return { bad: true, text: 'Use a whole number from 0 to ' + CAP_MAX + '.' }; }
      return { n: Number(s) };
    }
    /* credit hours "3", "1-3", "1 to 3" -> {min, max} or null */
    function creditsOf(v) {
      var m = /^\s*(\d+(?:\.\d+)?)\s*(?:-|to)?\s*(\d+(?:\.\d+)?)?\s*$/.exec(String(v == null ? '' : v));
      if (!m) { return null; }
      var a = Number(m[1]), b = m[2] === undefined ? a : Number(m[2]);
      return a <= b ? { min: a, max: b } : null;
    }
    function creditRange(c) {
      var cat = Data.catalog(), i, r;
      for (i = 0; i < cat.length; i++) { if (cat[i].course === c.course && cat[i].credits) { r = creditsOf(cat[i].credits); if (r) { return r; } } }
      r = creditsOf((c.sis || {}).credits);
      return r && r.max > r.min ? r : null;
    }
    function rangeText(r) { return r.min === r.max ? r.min + ' credit hours' : r.min + ' to ' + r.max + ' credit hours'; }
    function roomInfo(label) { var rs = Data.rooms(), i; for (i = 0; i < rs.length; i++) { if (rs[i].label === label) { return rs[i]; } } return null; }
    function advFields() { return Fields.all().filter(function (f) { return f.requestable && f.group !== 'simple'; }); }
    function listedName(names, name) { var i; for (i = 0; i < names.length; i++) { if (Util.norm(names[i]) === Util.norm(name)) { return names[i]; } } return ''; }
    function listsName(names, name) { return !!listedName(names, name); }
    /* the instructors who can be taken off: those named on a ticked section that has two or more, in first-seen order */
    function removable(secs) {
      var out = [];
      secs.forEach(function (c) { var n = current(c).names; if (n.length >= 2) { n.forEach(function (nm) { if (!listsName(out, nm)) { out.push(nm); } }); } });
      return out;
    }
    function hasValues(f) { return !!(f.values && f.values.length); }

    /* one Advanced value as the form gives it -> {value} | {error}; '' means "leave it alone" and never gets here */
    function advNorm(f, raw) {
      var s = String(raw == null ? '' : raw).trim(), i;
      if (hasValues(f)) {
        for (i = 0; i < f.values.length; i++) { if (String(f.values[i].code) === s) { return { value: String(f.values[i].code) }; } }
        return { error: f.label + ': pick one of the choices.' };
      }
      if (f.kind === 'number') { return /^\d+$/.test(s) && Number(s) <= NUM_MAX ? { value: Number(s) } : { error: f.label + ': use a whole number from 0 to ' + NUM_MAX + '.' }; }
      if (f.kind === 'date') { var d = Util.parseDate(s); return d && /^\d{4}-\d{2}-\d{2}$/.test(s) ? { value: s } : { error: f.label + ': pick a date.' }; }
      if (f.kind === 'room') { return roomInfo(s) ? { value: s } : { error: f.label + ': pick a room from the list.' }; }
      if (f.key === 'credits') { return creditsOf(s) && creditsOf(s).max > 0 ? { value: s.replace(/\s+/g, ' ') } : { error: 'Credit hours: use a number such as 3, or a range such as 1 to 3.' }; }
      if (s.length > TEXT_MAX) { return { error: f.label + ': keep it under ' + TEXT_MAX + ' characters.' }; }
      return { value: s };
    }

    /* ---------------------------------------------------------------- pure: what a section shows now */
    function current(c) {
      var x = sp.sx(c), m0 = x.ms[0] || null;
      return { days: m0 ? sortDays(m0.days) : '', start: m0 && m0.s !== null ? m0.s : null, end: m0 && m0.e !== null ? m0.e : null, room: m0 ? m0.room : '',
        cap: typeof c.cap === 'number' ? c.cap : null, enrolled: typeof c.enrolled === 'number' ? c.enrolled : null, names: x.names, meets: x.ms.some(function (m) { return m.days.length > 0; }) };
    }
    /* the value SIS shows now for a catalog key, in the form the cart stores it (number, 24-hour time, day letters, plain code) or null */
    function curOf(c, key, term, cur) {
      cur = cur || current(c);
      switch (key) {
        case 'days': return cur.days || null;
        case 'start_time': return cur.start === null ? null : hhmm(cur.start);
        case 'end_time': return cur.end === null ? null : hhmm(cur.end);
        case 'room': return cur.room || null;
        case 'cap': return cur.cap;
        case 'instructor': return cur.names.length ? cur.names.join('; ') : null;
        default: var v = det.rawValue(c, key, term); return v === undefined || v === '' || typeof v === 'object' ? null : v;
      }
    }
    function differs(key, cv, nv, cur) {
      if (key === 'days' && nv === NO_MEET) { return cur.meets; }
      if (key === 'credits') { var a = creditsOf(cv), b = creditsOf(nv); if (a && b) { return a.min !== b.min || a.max !== b.max; } }
      if (typeof nv === 'number' || (typeof cv === 'number' && /^\d+$/.test(String(nv)))) { return cv === null || Number(cv) !== Number(nv); }
      return String(cv === null || cv === undefined ? '' : cv).trim() !== String(nv).trim();
    }
    /* candidate fields -> the ones that really differ from SIS, plus what SIS shows now for each (w) */
    function finishLine(c, cand, term) {
      var cur = current(c), fields = {}, was = {};
      Object.keys(cand).forEach(function (k) {
        if (k === 'instructor_role' || k === 'instructor_action') { return; }
        var cv = curOf(c, k, term, cur);
        if (!differs(k, cv, cand[k], cur)) { return; }
        fields[k] = cand[k];
        if (cv !== null && cv !== '') { was[k] = cv; }
      });
      if (fields.instructor !== undefined) { ['instructor_role', 'instructor_action'].forEach(function (k) { if (cand[k] !== undefined) { fields[k] = cand[k]; } }); }
      if (fields.days === NO_MEET) { if (cur.start !== null) { was.start_time = hhmm(cur.start); } if (cur.end !== null) { was.end_time = hhmm(cur.end); } }
      return { fields: fields, was: was };
    }
    /* the catalog keys the form has something in */
    function touchedKeys(f) {
      var k = [];
      if (f.nomeet) { k.push('days', 'start_time', 'end_time'); }
      else {
        if (f.days && f.days.length) { k.push('days'); }
        if (String(f.start || '').trim()) { k.push('start_time'); }
        if (String(f.stop || '').trim()) { k.push('end_time'); }
      }
      if (f.room) { k.push('room'); }
      if (String(f.cap == null ? '' : f.cap).trim() !== '') { k.push('cap'); }
      if (f.who || f.rm) { k.push('instructor', 'instructor_role', 'instructor_action'); }
      Object.keys(f.adv || {}).forEach(function (key) { if (f.adv[key] !== '' && f.adv[key] !== undefined && k.indexOf(key) < 0) { k.push(key); } });
      return k;
    }
    function omit(o, keys) { var out = {}; Object.keys(o || {}).forEach(function (k) { if (keys.indexOf(k) < 0) { out[k] = o[k]; } }); return out; }

    /* ---------------------------------------------------------------- pure: the plan
     * plan(sections, form, ctx) -> {rows, same, errors, warnings, fieldErrors, touched, any, asOf}
     *   form {nomeet, days[], start, stop, room, cap, who, whoQ, role, action, adv{key: value}}; ctx {term, asOf, lines: {class_nbr: existing edit line}}
     *   rows: one per section that gets a new or changed line: {c, action: add|update|remove, fields, was, prior}
     *   same: sections the form leaves exactly as they are
     *   errors block adding; warnings only explain. */
    function plan(sections, f, ctx) {
      ctx = ctx || {};
      var term = ctx.term || termObj(), asOf = ctx.asOf || (term && term.sis_as_of) || Util.todayIso(), lines = ctx.lines || {};
      var errors = [], warnings = [], rows = [], same = [], fe = {}, seenW = {}, touched = touchedKeys(f), advVals = {}, adv = f.adv || {};
      function err(key, text) { errors.push({ key: key, text: text }); if (!fe[key]) { fe[key] = text; } }
      function warn(key, text) { if (!seenW[text]) { seenW[text] = 1; warnings.push({ key: key, text: text }); } }
      /* a warning that can hit every ticked section is said once with a few examples, not once per section */
      var many = {};
      function warnMany(key, item) { (many[key] = many[key] || []).push(item); }
      function flushMany() {
        Object.keys(many).forEach(function (key) {
          var list = many[key], total = sections.length, first = list[0];
          if (list.length <= 3) { list.forEach(function (it) { warn(key, it.one); }); return; }
          warn(key, first.few(list.length, total, list.slice(0, 2)));
        });
      }
      var tb = f.nomeet ? null : timeBox(f.start, 'start'), te = f.nomeet ? null : timeBox(f.stop, 'stop', tb && tb.state === 'ok' ? tb.min : null);
      if (tb && !tb.ok) { err('start_time', tb.text); }
      if (te && !te.ok) { err('end_time', te.text); }
      var sMin = tb && tb.state === 'ok' ? tb.min : null, eMin = te && te.state === 'ok' ? te.min : null;
      var cc = capCheck(f.cap), capN = cc.n === undefined ? null : cc.n;
      if (cc.bad) { err('cap', cc.text); }
      if (!f.who && String(f.whoQ || '').trim()) { err('instructor', 'Pick a name from the list, or clear the box. A typed name is not accepted.'); }
      if (f.who && Data.instructors().indexOf(f.who) < 0) { err('instructor', 'That name is not on the BigBoard faculty list.'); }
      /* taking an instructor off: the name must be one the ticked sections list, on a section that keeps another instructor (the only one is changed with Replace) */
      if (f.rm && !f.who && !sections.some(function (c) { var n = current(c).names; return n.length >= 2 && listsName(n, f.rm); })) {
        err('instructor_rm', f.rm + ' is not one of two or more instructors on the ticked sections. To remove the only instructor of a section, use Replace.');
      }
      advFields().forEach(function (fd) {
        var raw = adv[fd.key];
        if (raw === undefined || raw === '') { return; }
        var r = advNorm(fd, raw);
        if (r.error) { err(fd.key, r.error); } else { advVals[fd.key] = r.value; }
      });
      sections.forEach(function (c) {
        var cur = current(c), lab = shortLabel(c), n = String(c.class_nbr), cand = {};
        if (f.nomeet) { cand.days = NO_MEET; }
        else {
          if (f.days && f.days.length) { cand.days = sortDays(f.days); }
          if (sMin !== null) { cand.start_time = hhmm(sMin); }
          if (eMin !== null) { cand.end_time = hhmm(eMin); }
          if (cand.days !== undefined || sMin !== null || eMin !== null) {
            var days = cand.days !== undefined ? cand.days : cur.days, s = sMin !== null ? sMin : cur.start, e = eMin !== null ? eMin : cur.end;
            if (s !== null && e !== null && e <= s) { err('time:' + n, lab + ': the stop time (' + Util.fmtTime(e) + ') would not be after the start time (' + Util.fmtTime(s) + '). Set the stop time you want as well.'); }
            else if (days && (s === null || e === null)) {
              warnMany('time:' + (s === null ? 'start' : 'stop'), { one: lab + ' has no ' + (s === null ? 'start' : 'stop') + ' time on file. BigBoard will ask for it.',
                few: function (k, t) { return k + ' of the ' + t + ' ticked sections have no ' + (s === null ? 'start' : 'stop') + ' time on file. BigBoard will ask for it.'; } });
            } else if (!days && (s !== null || e !== null)) {
              warnMany('time:days', { one: lab + ' has no meeting days on file. Tick the days too, or BigBoard will ask.',
                few: function (k, t) { return k + ' of the ' + t + ' ticked sections have no meeting days on file. Tick the days too, or BigBoard will ask.'; } });
            }
          }
        }
        if (f.room) {
          cand.room = f.room;
          var rm = roomInfo(f.room);
          if (f.room !== cur.room && rm && rm.seats && cur.enrolled !== null && rm.seats < cur.enrolled) {
            var rseats = (rm.seats_est ? 'about ' : '') + rm.seats;
            warnMany('room', { one: lab + ' has ' + cur.enrolled + ' students enrolled, and ' + f.room + ' seats ' + rseats + '.',
              few: function (k, t, ex) { return k + ' of the ' + t + ' ticked sections have more students enrolled than ' + f.room + ' seats (' + rseats + '), for example ' + shortLabel(ex[0].c) + ' with ' + ex[0].n + '.'; }, c: c, n: cur.enrolled });
          }
        }
        if (capN !== null) {
          cand.cap = capN;
          if (capN !== cur.cap && cur.enrolled !== null && capN < cur.enrolled) {
            warnMany('cap', { one: lab + ': the new cap (' + capN + ') is below the ' + cur.enrolled + ' students already enrolled. Students would need to be moved in BigBoard.',
              few: function (k, t, ex) { return 'The new cap (' + capN + ') is below the number already enrolled in ' + k + ' of the ' + t + ' ticked sections, for example ' + shortLabel(ex[0].c) + ' (' + ex[0].n + ' enrolled). Students would need to be moved in BigBoard.'; }, c: c, n: cur.enrolled });
          }
        }
        if (f.rm && !f.who && !fe.instructor) {
          var hit = listedName(cur.names, f.rm);
          if (cur.names.length < 2) {
            warnMany('instructor', { one: lab + ' has only one instructor, so no one can be taken off it. To change who teaches it, use Replace.',
              few: function (k, t) { return k + ' of the ' + t + ' ticked sections have only one instructor, so no one can be taken off them. To change who teaches one, use Replace.'; } });
          } else if (!hit) {
            warnMany('instructor', { one: lab + ' does not list ' + f.rm + ', so it is left as it is.', few: function (k, t) { return k + ' of the ' + t + ' ticked sections do not list ' + f.rm + ', so they are left as they are.'; } });
          } else { cand.instructor = hit; cand.instructor_action = 'Remove'; }
        }
        if (f.who && !fe.instructor) {
          var has = cur.names.some(function (nm) { return Util.norm(nm) === Util.norm(f.who); }), act = cur.names.length ? f.action : 'Add';
          if (!(has && (act === 'Add' || cur.names.length === 1))) {
            cand.instructor = f.who; cand.instructor_role = f.role; cand.instructor_action = act;
            if (act === 'Replace' && cur.names.length > 1) {
              warnMany('instructor', { one: lab + ' lists ' + cur.names.length + ' instructors. BigBoard will confirm which one is replaced.',
                few: function (k, t) { return k + ' of the ' + t + ' ticked sections list more than one instructor. BigBoard will confirm which one is replaced.'; } });
            }
          }
        }
        Object.keys(advVals).forEach(function (k) {
          var nv = advVals[k];
          cand[k] = nv;
          if (k === 'credits') { var rg = creditRange(c); var nr = creditsOf(nv); if (rg && nr && (nr.min < rg.min || nr.max > rg.max)) { err('credits', c.course + ' is listed for ' + rangeText(rg) + '. Pick credit hours inside that range.'); } }
          if (k === 'class_status' && Cart.cancelsClass({ kind: 'edit', fields: { class_status: nv } })) { err(k, Cart.cancelPointer); }
          if (k === 'min_enrollment' && cur.cap !== null && Number(nv) > cur.cap) { warn(k, lab + ': the minimum enrollment (' + nv + ') is above its cap (' + cur.cap + ').'); }
        });
        if (advVals.start_date !== undefined || advVals.end_date !== undefined) {
          var sd = advVals.start_date !== undefined ? advVals.start_date : curOf(c, 'start_date', term, cur), ed = advVals.end_date !== undefined ? advVals.end_date : curOf(c, 'end_date', term, cur);
          if (sd && ed && String(ed) < String(sd)) { err('end_date', lab + ': the class would end (' + Util.fmtDate(ed, true) + ') before it starts (' + Util.fmtDate(sd, true) + ').'); }
        }
        /* merge with a line already in the cart for this class: keys this form touched are decided afresh, the rest stay */
        var prior = lines[n] || null, union = Object.assign({}, prior ? omit(prior.fields, touched) : {}, cand), fin = finishLine(c, union, term);
        var priorFields = prior ? prior.fields : {}, nfields = Object.keys(fin.fields);
        if (!nfields.length) { if (prior && touched.length) { rows.push({ c: c, action: 'remove', fields: {}, was: {}, prior: prior }); } else { same.push(c); } return; }
        if (prior && JSON.stringify(fin.fields) === JSON.stringify(priorFields) && JSON.stringify(fin.was) === JSON.stringify(prior.was)) { same.push(c); return; }
        rows.push({ c: c, action: prior ? 'update' : 'add', fields: fin.fields, was: fin.was, prior: prior });
      });
      flushMany();
      return { rows: rows, same: same, errors: errors, warnings: warnings, fieldErrors: fe, touched: touched, any: touched.length > 0, asOf: asOf };
    }
    /* the cart line a row becomes */
    function lineOf(row, term, asOf) {
      var c = row.c;
      return { kind: 'edit', term: term, course: c.course, title: sp.titleCase(c.topic || c.title) || c.course, section: c.section, class_nbr: String(c.class_nbr),
        fields: row.fields, was: row.was, as_of: asOf, note: row.prior ? row.prior.note : '' };
    }

    /* ---------------------------------------------------------------- pure: clashes and limits for the cart bar */
    function effective(c, line) {
      var cur = current(c), o = { days: cur.days, s: cur.start, e: cur.end, room: cur.room, names: cur.names.slice() }, f = line && line.fields;
      if (f) {
        if (f.days !== undefined) { o.days = f.days === NO_MEET ? '' : f.days; }
        if (f.start_time !== undefined) { o.s = readTime(f.start_time); }
        if (f.end_time !== undefined) { o.e = readTime(f.end_time); }
        if (f.room !== undefined) { o.room = f.room; }
        if (f.instructor !== undefined) {
          o.names = f.instructor_action === 'Remove' ? o.names.filter(function (nm) { return Util.norm(nm) !== Util.norm(f.instructor); })
            : (f.instructor_action === 'Replace' && o.names.length === 1 ? [f.instructor] : o.names.concat([f.instructor]));
        }
      }
      return o;
    }
    function realRoom(r) { return r && !/^(online|tba|arr|none|no room)/i.test(String(r).trim()) ? String(r).trim() : ''; }
    function tagOf(c) { return c.course + ' ' + sp.compInfo(sp.sx(c).comp).label.toLowerCase() + ' ' + c.section; }
    function whenOf(days, a, b) { return Util.daysText(days) + ' ' + Util.fmtTime(Math.max(a.s, b.s)); }
    /* [{kind: room|who, text, a, b}]: a room or an instructor used twice at once, where one side is changed by the cart. Combined sections are skipped. */
    function clashes(term, items) {
      var out = [], seen = {};
      if (!term) { return out; }
      var lines = {}, gone = {}, virtual = [];
      (items || []).forEach(function (it) {
        if (it.kind === 'edit' && it.class_nbr) { lines[it.class_nbr] = it; }
        else if (it.kind === 'remove') { (it.targets || [{ class_nbr: it.class_nbr }]).forEach(function (t) { if (t.class_nbr) { gone[t.class_nbr] = 1; } }); }
        else if (it.kind === 'add' || it.kind === 'offer') {
          var base = it.model ? Data.classOf(it.model.t || term.code, it.model.n) : null, v = base ? effective(base, null) : { days: '', s: null, e: null, room: '', names: [] }, f = it.fields || {};
          if (f.days !== undefined) { v.days = f.days === NO_MEET ? '' : f.days; }
          if (f.start_time !== undefined) { v.s = readTime(f.start_time); }
          if (f.end_time !== undefined) { v.e = readTime(f.end_time); }
          if (f.room !== undefined) { v.room = f.room; }
          if (f.instructor !== undefined) { v.names = [f.instructor]; }
          virtual.push({ id: 'new:' + it.id, tag: it.kind === 'offer' ? 'the offered course ' + it.course : 'a new section of ' + it.course, course: it.course, eff: v });
        }
      });
      var changed = [];
      Object.keys(lines).forEach(function (n) { if (term.byNbr[n] && !gone[n]) { changed.push({ id: n, tag: tagOf(term.byNbr[n]), course: term.byNbr[n].course, eff: effective(term.byNbr[n], lines[n]), c: term.byNbr[n] }); } });
      virtual.forEach(function (v) { changed.push(v); });
      function pair(a, b) {
        if (!a.eff.days || a.eff.s === null || a.eff.e === null || !b.eff.days || b.eff.s === null || b.eff.e === null) { return; }
        var shared = Util.dayList(a.eff.days).filter(function (d) { return Util.dayList(b.eff.days).indexOf(d) >= 0; });
        if (!shared.length || !(a.eff.s < b.eff.e && b.eff.s < a.eff.e)) { return; }
        var when = whenOf(shared.join(''), a.eff, b.eff), ra = realRoom(a.eff.room), key;
        if (ra && ra === realRoom(b.eff.room)) {
          key = 'r|' + [a.id, b.id].sort().join('|');
          if (!seen[key]) { seen[key] = 1; out.push({ kind: 'room', a: a.id, b: b.id, text: 'Room ' + ra + ' is used twice on ' + when + ': ' + a.tag + ' and ' + b.tag + '.' }); }
        }
        var who = a.eff.names.filter(function (nm) { return b.eff.names.some(function (o) { return Util.norm(o) === Util.norm(nm); }); })[0];
        if (who) {
          key = 'w|' + [a.id, b.id].sort().join('|');
          if (!seen[key]) { seen[key] = 1; out.push({ kind: 'who', a: a.id, b: b.id, text: who + ' would teach two sections on ' + when + ': ' + a.tag + ' and ' + b.tag + '.' }); }
        }
      }
      changed.forEach(function (a) {
        term.classes.forEach(function (o) {
          var on = String(o.class_nbr);
          if (on === a.id || gone[on]) { return; }
          if (a.c && (a.c.combined_with || []).indexOf(o.course) >= 0 && o.course !== a.c.course) { return; }
          pair(a, { id: on, tag: tagOf(o), eff: effective(o, lines[on] || null) });
        });
      });
      for (var i = 0; i < virtual.length; i++) { for (var j = i + 1; j < virtual.length; j++) { pair(virtual[i], virtual[j]); } }
      return out;
    }
    /* how close the cart is to what one send takes */
    function limitWarnings(items) {
      var lim = Cart.check(items), L = Cart.limits(), out = [];
      if (lim.total >= L.maxLines) { out.push('The cart is full: ' + lim.total + ' of ' + L.maxLines + ' changes. One send holds at most ' + L.maxLines + ', so send these first and add the rest afterwards.'); }
      else if (lim.total >= Math.round(L.maxLines * 0.8)) { out.push(lim.total + ' of ' + L.maxLines + ' changes are in your cart. One send holds at most ' + L.maxLines + '.'); }
      Object.keys(lim.byCourse).forEach(function (cname) {
        if (lim.byCourse[cname] >= Math.round(L.maxPerCourse * 0.8)) { out.push(cname + ' has ' + lim.byCourse[cname] + ' of ' + L.maxPerCourse + ' changes one send holds for a single course.'); }
      });
      lim.problems.forEach(function (p) { out.push(p.message); });
      return out;
    }
    /* smart lookup over a closed list: every word typed must be inside the name */
    function matchNames(q, names, max) {
      var toks = String(q || '').toLowerCase().split(/\s+/).filter(Boolean);
      if (!toks.length) { return { list: [], total: 0 }; }
      var all = names.filter(function (nm) { var low = nm.toLowerCase(); return toks.every(function (t) { return low.indexOf(t) >= 0; }); });
      return { list: all.slice(0, max || 6), total: all.length };
    }
    function lineText(it) {
      var d = Cart.describe(it), parts = d.lines.map(function (l) { return l.label.toLowerCase() + ' ' + (l.old ? l.old + ' to ' : '') + l['new']; });
      if (it.kind === 'add') { return d.kindLabel + ' ' + it.course + (it.model && it.model.s ? ', like sec ' + it.model.s : '') + (parts.length ? ': ' + parts.join('; ') : ', no changes'); }
      if (it.kind === 'offer') { return Cart.offerText(it) + (parts.length ? ': ' + parts.join('; ') : ', no changes'); }
      if (it.kind === 'remove' && it.targets) { return d.kindLabel + ' ' + it.course + (d.sub ? ' (' + d.sub + ')' : ''); }
      return d.kindLabel + ' ' + it.course + (it.section ? ' ' + it.section : '') + (parts.length ? ': ' + parts.join('; ') : '');
    }

    /* ---------------------------------------------------------------- the panel */
    function ctxNow() {
      var term = State.term, byNbr = {};
      Cart.items(term).forEach(function (it) { if (it.kind === 'edit' && it.class_nbr) { byNbr[it.class_nbr] = it; } });
      return { term: termObj(), asOf: (termObj() && termObj().sis_as_of) || Util.todayIso(), lines: byNbr };
    }
    function fld(id, label, control, hintEl, cls) { return h('div', { 'class': 'fld ' + (cls || '') }, [h('label', { 'class': 'lbl', 'for': id, text: label }), control, hintEl]); }
    function roomOptions(keepText) {
      var rs = Data.rooms().slice().sort(function (a, b) { return (a.building || '') < (b.building || '') ? -1 : (a.building || '') > (b.building || '') ? 1 : (a.label < b.label ? -1 : 1); });
      var by = {}, order = [], opts = [h('option', { value: '', text: keepText })];
      rs.forEach(function (r) { var b = r.building || 'Other rooms'; if (!by[b]) { by[b] = []; order.push(b); } by[b].push(r); });
      order.forEach(function (b) {
        opts.push(h('optgroup', { label: b }, by[b].map(function (r) { return h('option', { value: r.label, text: r.label + (r.seats ? ' · ' + (r.seats_est ? 'about ' : '') + r.seats + ' seats' : '') }); })));
      });
      return opts;
    }
    function boxValue(el) { var v = el.value; return v === '' && el.validity && el.validity.badInput ? '?' : v; }
    function setHint(el, text, bad) { el.textContent = text; el.className = el.className.replace(/\s*\bbad\b/g, '') + (bad ? ' bad' : ''); }

    function buildSimple() {
      var els = {};
      els.nomeet = h('input', { type: 'checkbox', id: 'e_nomeet', onchange: function () { E.nomeet = els.nomeet.checked; refresh(); } });
      els.nmbox = h('label', { 'class': 'daybox nmbox' }, [els.nomeet, h('span', { text: NO_MEET_TEXT })]);
      els.days = DAYS.map(function (d) {
        var cb = h('input', { type: 'checkbox', 'data-day': d[0], 'aria-label': d[2], onchange: function () { E.days = cb.checked ? E.days.concat([d[0]]) : E.days.filter(function (x) { return x !== d[0]; }); refresh(); } });
        return { d: d[0], cb: cb, label: h('label', { 'class': 'daybox' }, [cb, h('span', { 'aria-hidden': 'true', text: d[1] })]) };
      });
      els.time = h('input', { id: 'e_time', type: 'time', min: '07:00', max: '21:00', step: '300', 'aria-describedby': 'e_timeh', oninput: function () { E.start = boxValue(els.time); refresh(); }, onchange: function () { E.start = boxValue(els.time); refresh(); } });
      els.stop = h('input', { id: 'e_stop', type: 'time', min: '07:00', max: '21:00', step: '300', 'aria-describedby': 'e_stoph', oninput: function () { E.stop = boxValue(els.stop); refresh(); }, onchange: function () { E.stop = boxValue(els.stop); refresh(); } });
      els.timeH = h('p', { 'class': 'hint', id: 'e_timeh', role: 'status' });
      els.stopH = h('p', { 'class': 'hint', id: 'e_stoph', role: 'status' });
      els.meet = h('div', { 'class': 'meetpart', id: 'e_meet' }, [
        h('fieldset', { 'class': 'dayset' }, [h('legend', { 'class': 'lbl', text: 'Days it meets' }), h('div', { 'class': 'opts' }, els.days.map(function (x) { return x.label; })),
          h('p', { 'class': 'hint', text: 'Leave all unticked to keep the current days.' })]),
        h('div', { 'class': 'timepair2' }, [fld('e_time', 'Start time', els.time, els.timeH, 'tbox'), fld('e_stop', 'Stop time', els.stop, els.stopH, 'tbox')])
      ]);
      els.room = h('select', { id: 'e_room', 'aria-describedby': 'e_roomh', onchange: function () { E.room = els.room.value; refresh(); } }, roomOptions('Keep the current room'));
      els.roomH = h('p', { 'class': 'hint', id: 'e_roomh', text: KEEP_HINT });
      /* instructor: a lookup over the BigBoard list only. Picking a name makes it a chip; the box itself never becomes a value. */
      els.chip = h('div', { 'class': 'opts whochip', hidden: true });
      els.iq = h('input', { id: 'e_iq', type: 'search', autocomplete: 'off', spellcheck: 'false', placeholder: 'Start typing a name', 'aria-describedby': 'e_iqh', oninput: onWhoInput, onkeydown: onWhoKey });
      els.iqH = h('p', { 'class': 'hint', id: 'e_iqh', role: 'status' });
      els.sugg = h('div', { 'class': 'sugg', role: 'group', 'aria-label': 'Matching instructors', hidden: true, onkeydown: onSuggKey });
      els.role = h('select', { id: 'e_role', onchange: function () { E.role = els.role.value; refresh(); } },
        ((Fields.get('instructor_role') || {}).values || []).map(function (v) { return h('option', { value: String(v.code), text: v.label }); }));
      els.actBtns = [['Replace', 'Replace the current instructor'], ['Add', 'Add as another instructor']].map(function (a) {
        return h('button', { type: 'button', 'data-action': a[0], 'aria-pressed': 'false', onclick: function () { E.action = a[0]; refresh(); }, text: a[1] });
      });
      els.act = h('div', { 'class': 'seg actseg', role: 'group', 'aria-label': 'What the new instructor does' }, els.actBtns);
      els.whoMore = h('div', { 'class': 'whomore', hidden: true }, [fld('e_role', 'Role', els.role, null, 'rolefld'), els.act]);
      /* taking an instructor off: shown only when a ticked section has two or more (to remove the only one, use Replace) */
      els.rmOpts = h('div', { 'class': 'opts rmnames', role: 'group', 'aria-labelledby': 'e_rml' });
      els.rmH = h('p', { 'class': 'hint', id: 'e_rmh', role: 'status' });
      els.rmRow = h('div', { 'class': 'rmwho', hidden: true }, [h('span', { 'class': 'lbl', id: 'e_rml', text: 'Or take one instructor off' }), els.rmOpts, els.rmH]);
      els.rmSig = null; els.rmBtns = {};
      els.who = h('div', { 'class': 'fld whofld' }, [h('label', { 'class': 'lbl', 'for': 'e_iq', text: 'Instructor' }), els.chip, els.iq, els.iqH, els.sugg, els.whoMore, els.rmRow]);
      els.enrl = h('div', { 'class': 'enrl' });
      els.enrlWrap = h('div', { 'class': 'enrlwrap' }, [h('span', { 'class': 'lbl', text: 'Current enrollment' }), els.enrl]);
      els.cap = h('input', { id: 'e_capn', type: 'number', inputmode: 'numeric', min: '0', max: String(CAP_MAX), step: '1', placeholder: 'Type a number', 'aria-describedby': 'e_caph', oninput: function () { E.cap = boxValue(els.cap); refresh(); } });
      els.capH = h('p', { 'class': 'hint', id: 'e_caph', role: 'status' });
      els.root = h('div', { 'class': 'pnbody opening', id: 'pn-simple', role: 'tabpanel', 'aria-labelledby': 'tab-simple' }, [els.nmbox, els.meet,
        h('div', { 'class': 'fld roomfld' }, [h('label', { 'class': 'lbl', 'for': 'e_room', text: 'Request a room' }), els.room, els.roomH]), els.who, els.enrlWrap,
        h('div', { 'class': 'fld capfld' }, [h('label', { 'class': 'lbl', 'for': 'e_capn', text: 'New seat cap' }), els.cap, els.capH])]);
      return els;
    }
    function pickRm(name) {
      E.rm = E.rm === name ? '' : name;
      if (E.rm) { E.who = ''; E.whoQ = ''; P.simple.iq.value = ''; }
      refresh();
      say(E.rm ? 'Taking ' + name + ' off the ticked sections that list two or more instructors.' : 'No instructor will be taken off.');
    }
    function pickWho(name) {
      E.who = name; E.rm = ''; E.whoQ = ''; E.suggOff = false;
      refresh();
      P.simple.iq.value = '';
      say('Picked ' + name + ' as the new instructor.');
      var r = document.getElementById('e_role'); if (r) { r.focus(); }
    }
    function onWhoInput(ev) { E.whoQ = ev.target.value; E.suggOff = false; refresh(); }
    function onWhoKey(ev) {
      var first = P.simple.sugg.querySelector('button');
      if (ev.key === 'ArrowDown' && first && !P.simple.sugg.hidden) { ev.preventDefault(); first.focus(); }
      else if (ev.key === 'Enter') {
        ev.preventDefault();
        var m = matchNames(E.whoQ, Data.instructors(), 6);
        if (m.total === 1) { pickWho(m.list[0]); }
      } else if (ev.key === 'Escape' && !P.simple.sugg.hidden) { ev.preventDefault(); ev.stopPropagation(); E.suggOff = true; refresh(); }
    }
    function onSuggKey(ev) {
      var btns = Array.prototype.slice.call(P.simple.sugg.querySelectorAll('button')), i = btns.indexOf(document.activeElement);
      if (ev.key === 'ArrowDown' && i < btns.length - 1) { ev.preventDefault(); btns[i + 1].focus(); }
      else if (ev.key === 'ArrowUp') { ev.preventDefault(); if (i > 0) { btns[i - 1].focus(); } else { P.simple.iq.focus(); } }
      else if (ev.key === 'Escape') { ev.preventDefault(); ev.stopPropagation(); E.suggOff = true; refresh(); P.simple.iq.focus(); }
    }

    function advControl(fd, id) {
      var el, onv = function () { E.adv[fd.key] = boxValue(el); refresh(); };
      if (hasValues(fd)) {
        el = h('select', { id: id, onchange: onv }, [h('option', { value: '', text: 'Keep as is' })].concat(fd.values.map(function (v) { return h('option', { value: String(v.code), text: v.label }); })));
      } else if (fd.kind === 'room') { el = h('select', { id: id, onchange: onv }, roomOptions('Keep as is')); }
      else if (fd.kind === 'number') { el = h('input', { id: id, type: 'number', inputmode: 'numeric', min: '0', max: String(NUM_MAX), step: '1', oninput: onv }); }
      else if (fd.kind === 'date') { el = h('input', { id: id, type: 'date', oninput: onv, onchange: onv }); }
      else if (fd.kind === 'bool') { el = h('select', { id: id, onchange: onv }, [h('option', { value: '', text: 'Keep as is' }), h('option', { value: 'yes', text: 'Yes' }), h('option', { value: 'no', text: 'No' })]); }
      else if (/notes/.test(fd.key)) { el = h('textarea', { id: id, rows: '3', oninput: onv }); }
      else { el = h('input', { id: id, type: 'text', autocomplete: 'off', maxlength: '300', oninput: onv }); }
      return el;
    }
    function buildAdv() {
      var els = { fields: {} }, ids = Fields.groups.map(function (g) { return g.id; }), labels = {};
      Fields.groups.forEach(function (g) { labels[g.id] = g.label; });
      advFields().forEach(function (f) { if (ids.indexOf(f.group) < 0) { ids.push(f.group); labels[f.group] = f.group.charAt(0).toUpperCase() + f.group.slice(1); } });
      var groups = [];
      ids.forEach(function (gid) {
        var fs = advFields().filter(function (f) { return f.group === gid; });
        if (!fs.length) { return; }
        groups.push(h('fieldset', { 'class': 'agrp' }, [h('legend', { 'class': 'agl', text: labels[gid] })].concat(fs.map(function (fd) {
          var id = 'a_' + fd.key, ctl = advControl(fd, id), cur = h('p', { 'class': 'acur', id: id + '-c' }), ex = h('p', { 'class': 'hint', id: id + '-x', text: fd.explain || '' }), v = h('p', { 'class': 'hint avh', id: id + '-v' });
          ctl.setAttribute('aria-describedby', id + '-c ' + id + '-v ' + id + '-x');
          els.fields[fd.key] = { f: fd, ctl: ctl, cur: cur, v: v };
          return h('div', { 'class': 'fld afld', 'data-key': fd.key }, [h('label', { 'class': 'lbl', 'for': id, text: fd.label }), cur, ctl, v, ex]);
        }))));
      });
      els.root = h('div', { 'class': 'pnbody opening', id: 'pn-adv', role: 'tabpanel', 'aria-labelledby': 'tab-adv', hidden: true }, [
        h('p', { 'class': 'hint advintro', text: 'Everything else BigBoard can change in SIS. Each field shows what it is now and what changing it does. Leave a field alone to keep it as it is.' })].concat(groups));
      return els;
    }
    function build() {
      var p = {};
      p.h2 = h('h2', { id: 'chg-title', tabindex: '-1' });
      p.back = UI.btn({ icon: 'back', text: 'Back to the sections', onclick: function () { close(true); } });
      p.back.setAttribute('data-act', 'closePanel');
      p.hint = h('p', { 'class': 'muted chghint' });
      p.tabS = h('button', { type: 'button', role: 'tab', id: 'tab-simple', 'aria-controls': 'pn-simple', 'data-tab': 'simple', onclick: function () { showTab('simple'); }, onkeydown: tabKey, text: 'Simple changes' });
      p.advN = h('span', { 'class': 'badge tabn', hidden: true });
      p.tabA = h('button', { type: 'button', role: 'tab', id: 'tab-adv', 'aria-controls': 'pn-adv', 'data-tab': 'adv', onclick: function () { showTab('adv'); }, onkeydown: tabKey }, ['Advanced changes', p.advN]);
      p.tabs = h('div', { 'class': 'seg', role: 'tablist', 'aria-label': 'Kind of change' }, [p.tabS, p.tabA]);
      p.simple = buildSimple(); p.adv = buildAdv();
      p.warns = h('div', { 'class': 'chgwarns' });
      p.apply = h('button', { type: 'button', 'class': 'btn primary big', 'data-act': 'applyEdits', 'aria-describedby': 'chg-status', onclick: apply });
      p.cancel = h('button', { type: 'button', 'class': 'btn big', 'data-act': 'cancelEdits', onclick: cancel, text: 'Cancel' });
      p.status = h('p', { 'class': 'hint chgstatus', id: 'chg-status', role: 'status', 'aria-live': 'polite' });
      p.root = h('section', { 'class': 'card pinned opening chg', id: 'chg', 'aria-labelledby': 'chg-title' }, [p.h2, p.back, p.hint, p.tabs, p.simple.root, p.adv.root, p.warns,
        h('div', { 'class': 'chgfoot' }, [p.apply, p.cancel]), p.status]);
      return p;
    }
    function tabKey(ev) {
      var k = ev.key;
      if (k !== 'ArrowLeft' && k !== 'ArrowRight' && k !== 'Home' && k !== 'End') { return; }
      ev.preventDefault();
      showTab(k === 'Home' ? 'simple' : (k === 'End' ? 'adv' : (E.tab === 'simple' ? 'adv' : 'simple')), true);
    }
    function showTab(name, focus) {
      E.tab = name;
      if (!P) { return; }
      paintTabs();
      if (focus) { (name === 'adv' ? P.tabA : P.tabS).focus(); }
      say(name === 'adv' ? 'Advanced changes.' : 'Simple changes.');
    }
    function paintTabs() {
      var adv = E.tab === 'adv';
      [[P.tabS, !adv], [P.tabA, adv]].forEach(function (x) { x[0].setAttribute('aria-selected', String(x[1])); x[0].className = x[1] ? 'on' : ''; });
      P.simple.root.hidden = adv; P.adv.root.hidden = !adv;
    }
    /* put what the form object holds into the controls (the panel is built fresh each time it opens) */
    function syncInputs() {
      var s = P.simple;
      s.nomeet.checked = E.nomeet;
      s.days.forEach(function (x) { x.cb.checked = E.days.indexOf(x.d) >= 0; });
      s.time.value = E.start === '?' ? '' : E.start; s.stop.value = E.stop === '?' ? '' : E.stop;
      s.room.value = E.room; s.cap.value = E.cap === '?' ? '' : E.cap; s.iq.value = E.whoQ; s.role.value = E.role;
      Object.keys(P.adv.fields).forEach(function (k) { var v = E.adv[k]; P.adv.fields[k].ctl.value = v === undefined || v === '?' ? '' : v; });
    }

    function enrollCard(c, dense) {
      var cur = current(c), newCap = capCheck(E.cap).n, nc = newCap === undefined ? cur.cap : newCap, below = newCap !== undefined && cur.enrolled !== null && newCap < cur.enrolled;
      var txt = cur.enrolled === null ? 'Enrollment not recorded' : cur.enrolled + ' enrolled of ' + (cur.cap === null ? 'no recorded' : cur.cap) + ' seats';
      txt += newCap !== undefined ? '. New cap ' + newCap + '.' : '. No change to the cap yet.';
      var pct = cur.enrolled !== null && nc ? Math.min(100, Math.round(100 * cur.enrolled / Math.max(1, nc))) : 0;
      if (dense) { txt = cur.enrolled === null ? 'not recorded' : cur.enrolled + ' of ' + (cur.cap === null ? '?' : cur.cap) + (newCap !== undefined ? ', new cap ' + newCap : ''); }
      return h('div', { 'class': 'enrr' + (below ? ' low' : '') + (dense ? ' dense' : '') }, [h('b', { text: shortLabel(c) + ' (class ' + c.class_nbr + ')' }), h('span', { text: txt }),
        h('div', { 'class': 'meter', 'aria-hidden': 'true' }, [h('i', { style: 'width:' + pct + '%' })]),
        below && !dense ? h('p', { 'class': 'hint lowwarn', text: 'The new cap (' + newCap + ') is below the ' + cur.enrolled + ' students already enrolled. Students would need to be moved in BigBoard.' }) : null]);
    }
    function curText(fd, secs, term, hiddenRows) {
      if (det.isHidden(fd)) { var hr = hiddenRows && hiddenRows[fd.key]; return hr ? hr.text : 'Not shown here.'; }
      var seen = {}, order = [];
      secs.forEach(function (c) { var t = det.fieldText(c, fd, term); if (!seen[t]) { seen[t] = 0; order.push(t); } seen[t] += 1; });
      if (order.length === 1) { return order[0]; }
      return 'Differs between the ticked sections: ' + order.slice(0, 3).map(function (t) { return t + ' (' + Util.plural(seen[t], 'section') + ')'; }).join(', ') + (order.length > 3 ? ', and ' + (order.length - 3) + ' more' : '');
    }

    /* repaint what depends on the form or the ticks; inputs are never remounted, so typing keeps its place */
    function refresh() {
      if (!P || !E.open) { return; }
      var secs = ticked(), term = termObj(), pl = plan(secs, E, ctxNow()), s = P.simple, n = secs.length;
      P.pl = pl;
      P.h2.textContent = 'Edit ' + (n === 1 ? '1 ticked section' : n + ' ticked sections');
      P.hint.textContent = n > 1 ? 'What you set below is applied to all ' + n + ' ticked sections at once. Anything you leave alone stays as it is.' : 'Only what you set below changes. Anything you leave alone stays as it is.';
      /* meeting pattern */
      s.nmbox.className = 'daybox nmbox' + (E.nomeet ? ' on' : ''); s.meet.hidden = E.nomeet;
      s.days.forEach(function (x) { x.label.className = 'daybox' + (E.days.indexOf(x.d) >= 0 ? ' on' : ''); });
      var tb = timeBox(E.start, 'start'), te = timeBox(E.stop, 'stop', tb.state === 'ok' ? tb.min : null);
      setHint(s.timeH, tb.text, !tb.ok); s.time.setAttribute('aria-invalid', String(!tb.ok));
      setHint(s.stopH, te.text, !te.ok); s.stop.setAttribute('aria-invalid', String(!te.ok));
      /* room */
      var rw = pl.warnings.filter(function (w) { return w.key === 'room'; });
      s.roomH.textContent = KEEP_HINT + (rw.length ? ' ' + rw.map(function (w) { return w.text; }).join(' ') : '');
      /* instructor */
      var m = matchNames(E.whoQ, Data.instructors(), 6), total = Data.instructors().length;
      Util.clear(s.chip);
      if (E.who) {
        s.chip.hidden = false;
        s.chip.appendChild(h('span', { 'class': 'chip on' }, [E.who, h('button', { type: 'button', 'class': 'x', 'aria-label': 'Clear the new instructor', onclick: function () { E.who = ''; refresh(); s.iq.focus(); } }, [UI.icon('x', 16)])]));
      } else { s.chip.hidden = true; }
      Util.clear(s.sugg);
      m.list.forEach(function (nm) { s.sugg.appendChild(h('button', { type: 'button', 'class': 'sg', onclick: function () { pickWho(nm); }, text: nm })); });
      s.sugg.hidden = !m.list.length || E.suggOff;
      var iqText = !total ? 'The BigBoard faculty list is not available, so an instructor cannot be requested here.' :
        (!String(E.whoQ).trim() ? (E.who ? 'Type to pick a different name. You can only pick a name from the BigBoard faculty list.' : 'Names come from the BigBoard faculty list. You can only pick a name from it.') :
        (m.total ? (m.total === 1 ? '1 name matches. Pick it to use it.' : (m.total > m.list.length ? m.total + ' names match. Showing ' + m.list.length + ', keep typing to narrow it.' : m.total + ' names match. Pick one to use it.')) : 'No one on the BigBoard faculty list matches. Check the spelling.'));
      setHint(s.iqH, iqText, !!String(E.whoQ).trim() && !m.total);
      s.whoMore.hidden = !E.who;
      var rmNames = removable(secs), rmSig = rmNames.join('|');
      if (s.rmSig !== rmSig) {
        Util.clear(s.rmOpts); s.rmBtns = {}; s.rmSig = rmSig;
        rmNames.forEach(function (nm) {
          s.rmBtns[nm] = h('button', { type: 'button', 'class': 'btn sm', 'data-rm': nm, 'aria-pressed': 'false', onclick: function () { pickRm(nm); } }, [nm]);
          s.rmOpts.appendChild(s.rmBtns[nm]);
        });
      }
      s.rmRow.hidden = !rmNames.length;
      rmNames.forEach(function (nm) { var on = E.rm === nm; s.rmBtns[nm].setAttribute('aria-pressed', String(on)); /* the pressed state comes from aria-pressed (.btn.sm), not from a class */ });
      setHint(s.rmH, pl.fieldErrors.instructor_rm && E.rm ? pl.fieldErrors.instructor_rm : (E.rm ? E.rm + ' comes off every ticked section that lists two or more instructors. Pick the name again to change your mind. No role is needed.' : 'Only sections with two or more instructors are listed. To remove the only instructor, use Replace.'), !!(pl.fieldErrors.instructor_rm && E.rm));
      var anyHas = secs.some(function (c) { return current(c).names.length > 0; });
      s.act.hidden = !anyHas;
      s.actBtns.forEach(function (b) { b.setAttribute('aria-pressed', String(b.getAttribute('data-action') === E.action)); });
      if (pl.fieldErrors.instructor && (m.total || !String(E.whoQ).trim())) { setHint(s.iqH, pl.fieldErrors.instructor, true); }
      /* seats */
      Util.clear(s.enrl); secs.forEach(function (c) { s.enrl.appendChild(enrollCard(c, n > 3)); });
      s.enrl.className = 'enrl' + (n > 3 ? ' dense' : '');
      if (n > 6) { s.enrl.setAttribute('tabindex', '0'); s.enrl.setAttribute('role', 'group'); s.enrl.setAttribute('aria-label', 'Current enrollment of each ticked section, scrolls'); }
      else { s.enrl.removeAttribute('tabindex'); s.enrl.removeAttribute('role'); s.enrl.removeAttribute('aria-label'); }
      var cc = capCheck(E.cap);
      setHint(s.capH, cc.empty ? 'Type the total number of seats you want, not the change. Leave it empty to keep the current cap.' : (cc.bad ? cc.text : (n > 1 ? 'Every ticked section gets ' + cc.n + ' seats.' : 'The section gets ' + cc.n + ' seats.')), !!cc.bad);
      s.cap.setAttribute('aria-invalid', String(!!cc.bad));
      /* advanced */
      var hid = {}, setN = 0;
      det.fieldRows(secs[0], term).forEach(function (r) { hid[r.key] = r; });
      Object.keys(P.adv.fields).forEach(function (k) {
        var x = P.adv.fields[k], val = E.adv[k], fe = pl.fieldErrors[k];
        x.cur.textContent = 'Currently: ' + curText(x.f, secs, term, hid);
        var txt = '', bad = false;
        if (fe) { txt = fe; bad = true; }
        else if (val !== undefined && val !== '' && hasValues(x.f)) { var ch = Fields.choice(k, val); txt = ch ? ch.label + ': ' + (ch.explain || '') : ''; }
        var w = pl.warnings.filter(function (q) { return q.key === k; });
        if (w.length && !bad) { txt += (txt ? ' ' : '') + w.map(function (q) { return q.text; }).join(' '); }
        setHint(x.v, txt, bad);
        x.ctl.setAttribute('aria-invalid', String(bad));
        if (val !== undefined && val !== '') { setN += 1; }
      });
      P.advN.hidden = !setN; P.advN.textContent = String(setN); P.advN.setAttribute('aria-label', Util.plural(setN, 'advanced change') + ' set');
      /* messages that belong to no single box */
      Util.clear(P.warns);
      var own = { start_time: 1, end_time: 1, cap: 1, instructor: 1, instructor_rm: 1 }, errs = pl.errors.filter(function (e) { return !own[e.key] && !P.adv.fields[e.key]; }), ws = pl.warnings.filter(function (w) { return w.key !== 'room' && !P.adv.fields[w.key] && !(w.key === 'cap' && n <= 3); });
      pl.errors.forEach(function (e) { if (P.adv.fields[e.key] && e.key !== 'credits' && e.key !== 'end_date') { errs = errs.filter(function (x) { return x !== e; }); } });
      if (errs.length) { P.warns.appendChild(h('div', { 'class': 'warn bad', role: 'note' }, [h('span', null, [h('b', { text: 'This cannot be added yet. ' }), h('ul', null, errs.map(function (e) { return h('li', { text: e.text }); }))])])); }
      if (ws.length) { P.warns.appendChild(h('div', { 'class': 'warn', role: 'note' }, [h('span', null, [h('b', { text: 'Worth a look. ' }), 'You can still add this; BigBoard checks it too.', h('ul', null, ws.map(function (w) { return h('li', { text: w.text }); }))])])); }
      /* the button */
      var N = pl.rows.length, noun = N === 1 ? 'change' : 'changes';
      P.apply.textContent = N ? 'Add ' + N + ' ' + noun + ' to cart' : 'Add to cart';
      var off = pl.errors.length > 0 || !N;
      P.apply.disabled = off;
      var why = '';
      if (pl.errors.length) { why = 'Fix ' + Util.plural(pl.errors.length, 'thing') + ' first. ' + pl.errors[0].text; }
      else if (!pl.any) { why = 'Set at least one thing to change.'; }
      else if (!N) { why = n === 1 ? 'The ticked section already has those values, so there is nothing to add.' : 'The ticked sections already have those values, so there is nothing to add.'; }
      else { var upd = pl.rows.filter(function (r) { return r.action !== 'add'; }).length; why = Util.plural(N, 'section') + ' of ' + n + ' will get a line in your cart' + (upd ? ' (' + upd + ' merged into an existing line)' : '') + (pl.same.length ? '. ' + Util.plural(pl.same.length, 'section') + ' already match' + (pl.same.length === 1 ? 'es' : '') + ' and ' + (pl.same.length === 1 ? 'is' : 'are') + ' left out' : '') + '.'; }
      P.status.textContent = why;
    }

    function open() {
      var slot = Search.slot('panel'), actions = Search.slot('actions');
      if (!slot || !Search.canTick()) { return false; }
      if (!Search.ticks().length) { say('Tick at least one section first.'); return false; }
      if (!P || !slot.contains(P.root)) { Util.clear(slot); P = build(); slot.appendChild(P.root); }
      E.open = true;
      if (actions) { actions.hidden = true; }
      paintTabs(); syncInputs(); refresh();
      P.h2.focus({ preventScroll: true }); P.root.scrollIntoView({ block: 'start' });
      say(P.h2.textContent + '. ' + P.hint.textContent);
      return true;
    }
    function close(refocus) {
      var slot = Search.slot('panel'), actions = Search.slot('actions');
      E.open = false; P = null;
      if (slot) { Util.clear(slot); }
      if (actions) { actions.hidden = false; }
      if (refocus) { var b = document.querySelector('[data-act="editTicked"]'); if (b) { b.focus(); } }
    }
    function cancel() { E = fresh(); close(true); say('Edits discarded. Nothing was added to your cart.'); }
    function apply() {
      if (!P) { return; }
      var secs = ticked(), term = State.term, ctx = ctxNow(), pl = plan(secs, E, ctx);
      if (pl.errors.length) { refresh(); say('This cannot be added yet. ' + pl.errors[0].text); return; }
      if (!pl.rows.length) { refresh(); return; }
      var lines = [], drops = [], names = {}, i;
      pl.rows.forEach(function (r) { names[r.c.course] = 1; if (r.action === 'remove') { drops.push(r.prior.id); } else { lines.push(lineOf(r, term, pl.asOf)); } });
      var many = pl.rows.length, label = many === 1 ? 'Edited ' + shortLabel(pl.rows[0].c) : 'Edited ' + many + ' sections of ' + Object.keys(names).join(', ');
      /* one Apply is one change to the cart and one Undo, drops included */
      var res = Cart.addMany(lines, { label: label, drop: drops, term: term });
      if (!res.ok) { setHint(P.status, res.message, true); say(res.message); return; }
      var done = pl.rows.map(function (r) { return String(r.c.class_nbr); }), left = Search.ticks().filter(function (nb) { return done.indexOf(nb) < 0; });
      E = fresh(); close(false);
      Search.setTicks(left);
      var msg = 'Added ' + Util.plural(pl.rows.length, 'change') + ' to your cart' + (pl.same.length ? '. ' + Util.plural(pl.same.length, 'section') + ' already matched and ' + (pl.same.length === 1 ? 'was' : 'were') + ' left out' : '') + '.';
      var over = Cart.holds(term)[0];
      if (over) { msg += ' ' + over.text + ' ' + over.course + ' would make ' + over.count + ' items; one request holds ' + over.max + '.'; }
      say(msg);
      var bar = document.querySelector('#sp-cartbar .cartbar'); if (bar) { bar.focus(); }
    }

    /* ---------------------------------------------------------------- the bottom cart bar */
    function barModel(term) {
      var items = Cart.items(term), rev = Cart.review(term), cl = clashes(Data.term(term), items).map(function (x) { return x.text; });
      return { n: items.length, undo: Cart.canUndo(term), undoLabel: Cart.undoLabel(term), clash: cl, review: rev, limit: limitWarnings(items), latest: Cart.latest(term), items: items,
        holds: Cart.holdsFor(items) };
    }
    /* slot is given when the page is being built (its nodes are not in the document yet); otherwise it is the live page's slot, if the search page is showing */
    function paintBar(slot) {
      if (!slot || !slot.nodeType) { slot = Search.slot('cartbar'); if (!slot || !document.body.contains(slot)) { return; } }
      var term = State.term, m = Data.isOpen(term) ? barModel(term) : null, act = document.activeElement, had = !!act && slot.contains(act), keep = had ? act.getAttribute('data-key') : null;
      Util.clear(slot);
      if (!m || (!m.n && !m.undo)) { document.documentElement.classList.remove('has-cartbar'); fitScroll(null); return; }
      document.documentElement.classList.add('has-cartbar');
      if (Cart.isSent(term)) {
        /* a sent cart is read-only: no Undo, no Empty cart, only the way to the receipt */
        Util.append(slot, h('div', { 'class': 'cartbar', role: 'region', 'aria-label': 'Cart of changes', tabindex: '-1' }, [
          h('span', { 'class': 'cbn' }, [UI.icon('check', 22), h('b', { text: 'Your cart was sent to BigBoard' })]),
          h('span', { 'class': 'cbl', role: 'status', text: 'It is read-only now. To ask for more changes, start a new cart on the checkout page.' }),
          h('span', { 'class': 'sp' }),
          h('a', { 'class': 'btn primary', 'data-key': 'checkout', href: Router.href('checkout'), text: 'See the receipt' })]));
        fitScroll(slot);
        return;
      }
      var flag = m.clash.length + m.review.length + m.holds.length, shown = m.latest.items.length ? m.latest.items : m.items.slice(-1), last = shown[shown.length - 1];
      var latest = !m.n ? 'Undo brings back what you emptied.' : (last ? 'Latest: ' + lineText(last) + (shown.length > 1 ? ' (and ' + (shown.length - 1) + ' more)' : '') : '');
      var holdTexts = m.holds.map(function (x) { return x.text + ' ' + x.course + ' would make ' + x.count + ' items; one request holds ' + x.max + '.'; });
      var warns = holdTexts.concat(m.clash, m.limit), kids = [];
      if (warns.length) {
        /* one short note: the first thing to check and how many more wait on the checkout page (the bar must not cover the sections) */
        var more = warns.length - 1;
        kids.push(h('div', { 'class': 'warn cartwarn' + (m.holds.length ? ' bad' : ''), role: m.holds.length ? 'alert' : 'note', 'data-hold': m.holds.length ? m.holds[0].course : null }, [h('span', null, [h('b', { text: m.clash.length || m.holds.length ? 'Check before you send. ' : 'Close to the limit. ' }), warns[0] + (more ? ' And ' + more + ' more on the checkout page.' : '')])]));
      }
      var items = [
        h('span', { 'class': 'cbn' }, [UI.icon('list', 22), h('b', { text: m.n ? Util.plural(m.n, 'change') + ' in your cart' : 'Your cart is empty' })]),
        h('span', { 'class': 'cbl', role: 'status', title: latest, text: latest }),
        flag ? h('span', { 'class': 'cbw', text: flag + ' to check' }) : null,
        h('span', { 'class': 'sp' }),
        m.undo ? h('button', { type: 'button', 'class': 'btn', 'data-key': 'undo', 'aria-label': 'Undo: ' + m.undoLabel, title: 'Undo: ' + m.undoLabel, onclick: doUndo }, [UI.icon('undo', 20), 'Undo']) : null,
        m.n ? h('button', { type: 'button', 'class': 'btn', 'data-key': 'empty', onclick: askEmpty, text: 'Empty cart' }) : null,
        m.n ? h('a', { 'class': 'btn primary', 'data-key': 'checkout', href: Router.href('checkout'), text: 'Review and check out' }) : null
      ];
      kids.push(h('div', { 'class': 'cartbar', role: 'region', 'aria-label': 'Cart of changes', tabindex: '-1' }, items));
      Util.append(slot, kids);
      if (had) { var to = (keep && slot.querySelector('[data-key="' + keep + '"]')) || slot.querySelector('.cartbar'); if (to) { to.focus(); } }
      fitScroll(slot);
    }
    /* keep keyboard focus out from under the sticky bar: the page scrolls a focused control clear of the bar's real height */
    function fitScroll(slot) {
      var root = document.documentElement;
      if (!slot || !slot.firstChild) { root.style.removeProperty('scroll-padding-bottom'); return; }
      var run = function () { if (slot.isConnected && slot.firstChild) { root.style.setProperty('scroll-padding-bottom', (slot.offsetHeight + 28) + 'px'); } };
      run();
      window.requestAnimationFrame(run);
    }
    function doUndo() {
      var res = Cart.undo(State.term);
      say(res.ok ? 'Undid: ' + res.label + '.' : res.message);
    }
    function askEmpty() {
      var term = State.term, n = Cart.count(term), dlg;
      var go = UI.btn({ text: 'Empty the cart', cls: 'danger', onclick: function () { dlg.close(); Cart.clear(term); say('Emptied the cart. Undo brings it back.'); } });
      dlg = UI.dialog({ title: 'Empty your cart?', body: [h('p', { text: 'All ' + Util.plural(n, 'change') + ' in your cart will come out. Nothing has been sent. You can bring them back right away with Undo.' }), h('div', { 'class': 'dialog-actions' }, [go])],
        closeText: 'Keep my cart', returnTo: function () { return document.querySelector('#sp-cartbar [data-key="undo"], #sp-cartbar .cartbar'); } });
      var keepBtn = dlg.el.querySelector('.dialog-foot button'); if (keepBtn) { keepBtn.focus(); }
    }

    /* ---------------------------------------------------------------- wiring */
    function wire() {
      if (wired) { return; }
      wired = true;
      Bus.on('cart', function () { paintBar(); });
      Bus.on('route', function () { if (document.body.getAttribute('data-route') !== 'search') { document.documentElement.classList.remove('has-cartbar'); fitScroll(null); } });
      window.addEventListener('resize', function () { var s = Search.slot('cartbar'); if (s && s.isConnected) { fitScroll(s); } });
      Bus.on('ticks', function () {
        if (!E.open) { return; }
        if (!Search.ticks().length) { close(false); say('No sections are ticked, so the edit panel closed. What you typed is kept.'); } else { refresh(); }
      });
      Bus.on('mode', function () { if (E.open) { close(false); } });
      Bus.on('term', function () { E = fresh(); P = null; });
    }
    wire();
    hooks.editTicked = function () { open(); };
    var prevStep3 = hooks.step3;
    hooks.step3 = function (api) {
      if (api.mode !== 'edit') { return prevStep3 ? prevStep3(api) : false; }
      if (!api.canRequest || !api.ticks.length) { return false; }
      open();
      return true;
    };
    /* the search page was (re)built: its slots are new, so the panel starts closed (what was typed is kept) and the bar is painted */
    hooks.cartBar = function (slot) { E.open = false; P = null; paintBar(slot); };

    return { open: open, close: close, apply: apply, cancel: cancel, state: function () { return JSON.parse(JSON.stringify(E)); }, paintBar: paintBar,
      pure: { readTime: readTime, timeBox: timeBox, capCheck: capCheck, creditsOf: creditsOf, current: current, plan: plan, lineOf: lineOf, finishLine: finishLine, touchedKeys: touchedKeys, clashes: clashes,
        limitWarnings: limitWarnings, matchNames: matchNames, advNorm: advNorm, lineText: lineText, effective: effective, sortDays: sortDays },
      /* shared with the add-a-section panel, which reuses this panel's checks and controls */
      util: { readTime: readTime, hhmm: hhmm, timeBox: timeBox, capCheck: capCheck, creditsOf: creditsOf, creditRange: creditRange, rangeText: rangeText, roomInfo: roomInfo, roomOptions: roomOptions,
        advFields: advFields, hasValues: hasValues, advNorm: advNorm, current: current, sortDays: sortDays, matchNames: matchNames, fld: fld, boxValue: boxValue, setHint: setHint,
        KEEP_HINT: KEEP_HINT, NUM_MAX: NUM_MAX, CAP_MAX: CAP_MAX } };
  })();

  /* ======================================================================= 11e  ADD */
  /* "Add a section like this" (Add mode of the search page). The new section is modeled on an existing one: the same subject and number, in this term or an
   * earlier term that BigBoard has SIS data for (manifest.model_terms). Tick the section to copy (or several: the highest-numbered ticked one is the
   * default); "Model it after" can switch to any other section of the course, this term or earlier. Everything is copied except the section number,
   * and each copied field is tagged "copied from sec 0100, FA-2026"; a field the person edits is tagged "changed" with the old value shown faintly.
   * The cart line (kind add) holds ONLY the changed fields, the model {n, t} and the model's section for reading. It never holds a class number of its own:
   * the section number is assigned by BigBoard. The same Simple / Advanced layout and checks as the edit panel are reused (Edit.util); the logic that is
   * different (nothing is "kept as is": every box starts with the copied value) lives in the pure functions below, exported as Cork.add.pure. */
  var Add = (function () {
    var sp = Search.pure, det = Detail.pure, X = Edit.util, hooks = Search.hooks;
    var SEASON = { SP: 1, SU: 2, FA: 3 };
    var DAY_ORDER = 'MTWRFSU';
    /* what a new section copies. The section number and the class notes are never copied; the Registrar note is never published. */
    var COPY = ['component', 'days', 'start_time', 'end_time', 'room', 'requested_facility', 'instructor', 'instructor_role', 'cap', 'instruction_mode', 'consent',
      'start_date', 'end_date', 'grading_basis', 'graded_component', 'credits', 'class_status'];
    var RAW_COPY = ['component', 'requested_facility', 'instruction_mode', 'consent', 'start_date', 'end_date', 'grading_basis', 'graded_component', 'credits', 'class_status'];
    var A = fresh(), P = null, H = null, wired = false, failed = {};
    /* "Offer a course" reuses this panel (kind 'offer'): the model is the course's most recent section from an earlier term, so what belongs to the old term is not copied */
    var OFFER_SKIP = ['start_date', 'end_date', 'class_status'];

    function fresh() { return { open: false, kind: 'add', tab: 'simple', course: '', model: null, prefer: [], o: {}, whoQ: '', suggOff: false, whyPick: -1 }; }
    function copyKeys(kind) { return kind === 'offer' ? COPY.filter(function (k) { return OFFER_SKIP.indexOf(k) < 0; }) : COPY; }
    function say(msg) { UI.announce(msg); }

    /* ---------------------------------------------------------------- pure: terms and candidates */
    /* "FA-2026" -> 20263: year, then Spring < Summer < Fall. -1 when the code is not one of those. */
    function termRank(code) { var m = /^([A-Z]{2})-(\d{4})$/.exec(String(code || '')); return m && SEASON[m[1]] ? (+m[2]) * 10 + SEASON[m[1]] : -1; }
    /* the terms a section may be modeled on: in model_terms, listed on the board, and not later than the term the request is for; newest first */
    function modelTerms(term) {
      var r = termRank(term);
      return Data.modelTerms().filter(function (t) { return Data.termInfo(t) && termRank(t) >= 0 && termRank(t) <= r; }).sort(function (a, b) { return termRank(b) - termRank(a); });
    }
    function bySectionDesc(a, b) { return a.section < b.section ? 1 : a.section > b.section ? -1 : (String(a.class_nbr) < String(b.class_nbr) ? 1 : -1); }
    /* [{c, t}]: every section of the course in the terms that are loaded, newest term first, highest-numbered section first */
    function candidates(course, term) {
      var out = [];
      modelTerms(term).forEach(function (code) {
        var t = Data.term(code);
        if (!t) { return; }
        (t.byCourse[course] || []).slice().sort(bySectionDesc).forEach(function (c) { out.push({ c: c, t: code }); });
      });
      return out;
    }
    /* the default model: the highest-numbered section that was ticked (when it can be a model), else the highest-numbered section of the course */
    function defaultModel(cands, ticked, term) {
      var nbrs = {}, i;
      (ticked || []).forEach(function (c) { nbrs[String(c.class_nbr)] = 1; });
      for (i = 0; i < cands.length; i++) { if (cands[i].t === term && nbrs[String(cands[i].c.class_nbr)]) { return cands[i]; } }
      return cands[0] || null;
    }
    function keyOf(m) { return m.t + '|' + m.c.class_nbr; }

    /* ---------------------------------------------------------------- pure: what the model gives */
    function roleCode(c) {
      var f = Fields.get('instructor_role'), r = (c.instructors || [])[0], i;
      if (!r || !f || !f.values) { return null; }
      for (i = 0; i < f.values.length; i++) { if (f.values[i].label === r.role || String(f.values[i].code) === String(r.role)) { return String(f.values[i].code); } }
      return null;
    }
    /* {catalog key: value in the form the cart stores it, or null}: for the COPY keys only */
    function copyValues(c, t, kind) {
      var cur = X.current(c), v = {};
      v.days = cur.meets ? cur.days : NO_MEET;
      v.start_time = cur.meets && cur.start !== null ? X.hhmm(cur.start) : null;
      v.end_time = cur.meets && cur.end !== null ? X.hhmm(cur.end) : null;
      v.room = cur.room || null;
      v.cap = cur.cap;
      v.instructor = cur.names.length ? cur.names.join('; ') : null;
      v.instructor_role = cur.names.length ? roleCode(c) : null;
      RAW_COPY.forEach(function (k) { var x = det.rawValue(c, k, t); v[k] = x === undefined || typeof x === 'object' ? null : x; });
      if (v.credits) { var cr = X.creditsOf(v.credits); if (cr) { v.credits = cr.min === cr.max ? String(cr.min) : cr.min + ' to ' + cr.max; } }
      if (c._stub) { v.days = null; }   /* a catalog entry has no meeting pattern: "no set meeting time" would be a made-up copy */
      if (kind === 'offer') { OFFER_SKIP.forEach(function (k) { v[k] = null; }); }
      return v;
    }
    function blank(v) { return v === null || v === undefined || v === ''; }
    /* two values of one catalog key are the same thing (times by minutes, numbers by value, credits by range, the rest as trimmed text; nothing equals nothing) */
    function same(key, a, b) {
      if (blank(a) || blank(b)) { return blank(a) && blank(b); }
      if (key === 'start_time' || key === 'end_time') { var x = X.readTime(a), y = X.readTime(b); return x !== null && x === y; }
      if (key === 'cap') { return Number(a) === Number(b); }
      if (key === 'credits') { var p = X.creditsOf(a), q = X.creditsOf(b); return p && q ? p.min === q.min && p.max === q.max : String(a).trim() === String(b).trim(); }
      return String(a).trim() === String(b).trim();
    }
    /* the words for one stored value */
    function show(key, v) {
      if (blank(v)) { return 'Not recorded'; }
      if (key === 'credits') { var cr = X.creditsOf(v); return cr ? X.rangeText(cr) : String(v); }
      if (key === 'cap') { return v + ' seats'; }
      return Fields.valueText(key, v);
    }
    function modelTag(m) { return m.stub ? 'the catalog entry' : 'sec ' + m.c.section + ', ' + m.t; }

    /* ---------------------------------------------------------------- pure: the plan
     * planAdd(model, form, ctx) -> {fields, was, changed, errors, warnings, fieldErrors, collisions, copy, model, asOf}
     *   model {c, t}: the section copied and its term code. form (o): only what the person changed, {catalog key: raw text from the box}.
     *   ctx {term}: the term the request is for (default: the board's). fields holds ONLY what differs from the model. */
    function planAdd(model, o, ctx) {
      ctx = ctx || {};
      var c = model.c, mcode = model.t, term = ctx.term || State.term, tgt = Data.term(term), mt = Data.term(mcode);
      var kind = ctx.kind === 'offer' ? 'offer' : 'add';
      var copy = copyValues(c, mt, kind), errors = [], warnings = [], fe = {}, cand = {}, fields = {}, was = {}, seenW = {}, adv = X.advFields(), i;
      o = o || {};
      function has(k) { return o[k] !== undefined && String(o[k]).trim() !== ''; }
      function err(key, text) { errors.push({ key: key, text: text }); if (!fe[key]) { fe[key] = text; } }
      function warn(key, text) { if (!seenW[text]) { seenW[text] = 1; warnings.push({ key: key, text: text }); } }
      var noMeet = has('days') && o.days === NO_MEET;
      if (has('days') && !noMeet) { cand.days = X.sortDays(Util.dayList(o.days)); }
      if (noMeet) { cand.days = NO_MEET; }
      var startMin = null, stopMin = null;
      if (!noMeet) {
        if (has('start_time')) {
          var tb = X.timeBox(o.start_time, 'start');
          if (!tb.ok) { err('start_time', tb.text); } else { cand.start_time = X.hhmm(tb.min); startMin = tb.min; }
        }
        var effStart = startMin !== null ? startMin : X.readTime(copy.start_time);
        if (has('end_time')) {
          var te = X.timeBox(o.end_time, 'stop', effStart);
          if (!te.ok) { err('end_time', te.text); } else { cand.end_time = X.hhmm(te.min); stopMin = te.min; }
        }
        var effStop = stopMin !== null ? stopMin : X.readTime(copy.end_time);
        if (startMin !== null && stopMin === null && effStop !== null && effStop <= startMin) {
          err('start_time', 'The start time would not be before the copied stop time (' + Util.fmtTime(effStop) + '). Set the stop time you want as well.');
        }
      }
      if (has('room')) { cand.room = String(o.room); }
      if (kind === 'offer' && has('justification')) { cand.justification = String(o.justification).trim().slice(0, 300); }
      if (has('cap')) { var cc = X.capCheck(o.cap); if (cc.bad) { err('cap', cc.text); } else if (cc.n !== undefined) { cand.cap = cc.n; } }
      if (has('instructor')) {
        if (Data.instructors().indexOf(o.instructor) < 0) { err('instructor', 'That name is not on the BigBoard faculty list.'); }
        else {
          cand.instructor = o.instructor;
          var rc = has('instructor_role') ? String(o.instructor_role) : (copy.instructor_role || 'Prim Instr');
          cand.instructor_role = Fields.choice('instructor_role', rc) ? rc : 'Prim Instr';
        }
      }
      adv.forEach(function (fd) {
        if (!has(fd.key)) { return; }
        var r = X.advNorm(fd, o[fd.key]);
        if (r.error) { err(fd.key, r.error); } else { cand[fd.key] = r.value; }
      });
      /* what really differs from the model */
      Object.keys(cand).forEach(function (k) {
        if (k === 'instructor_role') { return; }
        if (same(k, copy[k], cand[k])) { return; }
        fields[k] = cand[k];
        if (!blank(copy[k])) { was[k] = copy[k]; }
      });
      if (fields.instructor !== undefined) { fields.instructor_role = cand.instructor_role; if (!blank(copy.instructor_role)) { was.instructor_role = copy.instructor_role; } }
      if (fields.days === NO_MEET) {
        delete fields.start_time; delete fields.end_time;
        if (!blank(copy.start_time)) { was.start_time = copy.start_time; }
        if (!blank(copy.end_time)) { was.end_time = copy.end_time; }
      }
      /* effective values of the new section, for the checks below */
      var eff = { days: fields.days !== undefined ? (fields.days === NO_MEET ? '' : fields.days) : (copy.days === NO_MEET ? '' : copy.days),
        s: fields.days === NO_MEET ? null : (fields.start_time !== undefined ? X.readTime(fields.start_time) : X.readTime(copy.start_time)),
        e: fields.days === NO_MEET ? null : (fields.end_time !== undefined ? X.readTime(fields.end_time) : X.readTime(copy.end_time)),
        room: fields.room !== undefined ? fields.room : copy.room, cap: fields.cap !== undefined ? fields.cap : copy.cap,
        names: fields.instructor !== undefined ? [fields.instructor] : (copy.instructor ? copy.instructor.split('; ') : []) };
      if (eff.days && (eff.s === null || eff.e === null) && (fields.days !== undefined || fields.start_time !== undefined || fields.end_time !== undefined)) {
        warn('time', 'The new section has days but no ' + (eff.s === null ? 'start' : 'stop') + ' time. BigBoard will ask for it.');
      } else if (!eff.days && (fields.start_time !== undefined || fields.end_time !== undefined)) {
        warn('time', 'No meeting days are set for the new section. Tick the days too, or BigBoard will ask.');
      }
      if (eff.room && eff.cap !== null && eff.cap !== undefined && (fields.room !== undefined || fields.cap !== undefined)) {
        var rm = X.roomInfo(eff.room);
        if (rm && rm.seats && eff.cap > rm.seats) { warn('room', eff.room + ' seats ' + (rm.seats_est ? 'about ' : '') + rm.seats + ', and the cap for the new section is ' + eff.cap + '.'); }
      }
      adv.forEach(function (fd) {
        var k = fd.key, nv = fields[k];
        if (nv === undefined) { return; }
        if (k === 'credits') { var rg = X.creditRange(c), nr = X.creditsOf(nv); if (rg && nr && (nr.min < rg.min || nr.max > rg.max)) { err('credits', c.course + ' is listed for ' + X.rangeText(rg) + '. Pick credit hours inside that range.'); } }
        if (k === 'class_status') { var ch = Fields.choice(k, nv); if (ch && /stop|cancel/i.test(ch.label + ' ' + ch.code)) { warn(k, 'Stopping enrollment or cancelling a class is hard to undo. BigBoard sets the class status by hand and will check with you first.'); } }
        if (k === 'min_enrollment' && eff.cap !== null && eff.cap !== undefined && Number(nv) > eff.cap) { warn(k, 'The minimum enrollment (' + nv + ') is above the cap (' + eff.cap + ').'); }
      });
      var sd = fields.start_date !== undefined ? fields.start_date : copy.start_date, ed = fields.end_date !== undefined ? fields.end_date : copy.end_date;
      if (sd && ed && String(ed) < String(sd)) { err('end_date', 'The class would end (' + Util.fmtDate(ed, true) + ') before it starts (' + Util.fmtDate(sd, true) + ').'); }
      if (mcode !== term && (copy.start_date || copy.end_date) && fields.start_date === undefined && fields.end_date === undefined) {
        warn('start_date', 'The class dates are copied from ' + mcode + (copy.start_date && copy.end_date ? ' (' + Util.fmtDate(copy.start_date, true) + ' to ' + Util.fmtDate(copy.end_date, true) + ')' : '') + ', so they will not fit ' + term + '. Set the dates for this term under Advanced.');
      }
      if (!blank(copy.class_status) && fields.class_status === undefined) {
        var cs = Fields.choice('class_status', copy.class_status);
        if (cs && /stop|cancel/i.test(cs.label + ' ' + cs.code)) { warn('class_status', 'The model section has class status "' + cs.label + '", and the new section would start with it. Change the class status under Advanced if that is wrong.'); }
      }
      var collisions = clashesWith(c, tgt, eff);
      var changed = Object.keys(fields).sort(function (a, b) { var ia = a === 'justification' ? 99 : COPY.indexOf(a), ib = b === 'justification' ? 99 : COPY.indexOf(b); return ia - ib; }).map(function (k) {
        return { key: k, label: Fields.label(k), old: blank(was[k]) ? '' : show(k, was[k]), 'new': show(k, fields[k]) };
      });
      return { fields: fields, was: was, changed: changed, errors: errors, warnings: warnings, fieldErrors: fe, collisions: collisions, copy: copy, eff: eff,
        model: { n: String(c.class_nbr), t: mcode, s: String(c.section) }, stub: !!model.stub, kind: kind, asOf: (mt && mt.sis_as_of) || Util.todayIso(), course: c.course, title: sp.titleCase(kind === 'offer' ? c.title : (c.topic || c.title)) || c.course };
    }
    /* the course's sections in the request's term that meet at the same time as the new section: [{c, when, room, who}] (a time overlap is enough; a shared room or instructor is said too) */
    function clashesWith(model, tgt, eff) {
      var out = [];
      if (!tgt || !eff.days || eff.s === null || eff.e === null) { return out; }
      var mine = Util.dayList(eff.days), myRoom = realRoom(eff.room);
      (tgt.byCourse[model.course] || []).forEach(function (o) {
        var hit = null;
        sp.sx(o).ms.forEach(function (m) {
          if (hit || m.s === null || m.e === null) { return; }
          var shared = m.days.filter(function (d) { return mine.indexOf(d) >= 0; });
          if (shared.length && eff.s < m.e && m.s < eff.e) { hit = m; }
        });
        if (!hit) { return; }
        var names = sp.sx(o).names, who = eff.names.filter(function (nm) { return names.some(function (x) { return Util.norm(x) === Util.norm(nm); }); })[0] || '';
        out.push({ same: sp.sx(o).comp === sp.sx(model).comp, c: o, when: Util.daysText(hit.days.join('')) + ' ' + Util.fmtTime(hit.s) + ' to ' + Util.fmtTime(hit.e), room: myRoom && myRoom === realRoom(hit.room) ? myRoom : '', who: who });
      });
      /* the ones that matter most first: a shared room or instructor, then the same kind of section */
      out.sort(function (a, b) { return (!!(b.room || b.who) - !!(a.room || a.who)) || (!!b.same - !!a.same); });
      return out;
    }
    function realRoom(r) { return r && !/^(online|tba|arr|none|no room)/i.test(String(r).trim()) ? String(r).trim() : ''; }
    function tagOf(c) { return c.course + ' ' + sp.compInfo(sp.sx(c).comp).one + ' ' + c.section; }
    /* one warning line for the collisions: a few named, the rest counted */
    function collisionText(list) {
      if (!list.length) { return ''; }
      var parts = list.slice(0, 3).map(function (x) { return tagOf(x.c) + ' (' + x.when + ')' + (x.room ? ', also in ' + x.room : '') + (x.who ? ', also taught by ' + x.who : ''); });
      return 'The new section would meet at the same time as ' + parts.join('; ') + (list.length > 3 ? '; and ' + (list.length - 3) + ' more section' + (list.length - 3 === 1 ? '' : 's') + ' of this course' : '') + '. Change the days or the times if that is not what you want.';
    }
    /* the cart line a plan becomes (only the changed fields, the model, the as-of date) */
    function lineOf(pl, term) {
      return { kind: pl.kind === 'offer' ? 'offer' : 'add', term: term, course: pl.course, title: pl.title, section: '', class_nbr: '', fields: pl.fields, was: pl.was, model: pl.stub ? null : pl.model, as_of: pl.asOf, note: '' };
    }

    /* ---------------------------------------------------------------- the panel */
    function eff(key) {
      if (A.o[key] !== undefined) { return A.o[key]; }
      var v = A.model ? copyValues(A.model.c, Data.term(A.model.t), A.kind)[key] : null;
      return blank(v) ? '' : String(v);
    }
    function copyOf(key) { return A.model ? copyValues(A.model.c, Data.term(A.model.t), A.kind)[key] : null; }
    function plan() { return planAdd(A.model, A.o, { term: State.term, kind: A.kind }); }
    /* a box changed: keep it only when it differs from the copied value, so what is "changed" is always exactly what differs */
    function setO(key, raw) {
      raw = raw === null || raw === undefined ? '' : String(raw);
      if (raw.trim() === '' || same(key, raw, copyOf(key))) { delete A.o[key]; } else { A.o[key] = raw; }
      if (key === 'instructor' && raw.trim() === '') { delete A.o.instructor_role; }
      refresh();
    }
    function reset(key) {
      delete A.o[key];
      if (key === 'instructor') { delete A.o.instructor_role; A.whoQ = ''; }
      syncInputs(); refresh();
      var el = P.focusOf[key]; if (el) { el.focus(); }
      say(Fields.label(key) + ' is back to the copied value.');
    }
    function tagEl(key) { var el = h('p', { 'class': 'cptag', 'data-key': key }); P.tags[key] = el; return el; }
    function fld2(id, label, control, extra, cls) { return h('div', { 'class': 'fld ' + (cls || '') }, [h('label', { 'class': 'lbl', 'for': id, text: label }), control].concat(extra || [])); }

    function buildSimple() {
      var s = {};
      s.nomeet = h('input', { type: 'checkbox', id: 'a_nomeet', onchange: function () { onDays(); } });
      s.nmbox = h('label', { 'class': 'daybox nmbox' }, [s.nomeet, h('span', { text: NO_MEET_TEXT })]);
      s.days = DAYS.map(function (d) {
        var cb = h('input', { type: 'checkbox', 'data-day': d[0], 'aria-label': d[2], onchange: function () { onDays(); } });
        return { d: d[0], cb: cb, label: h('label', { 'class': 'daybox' }, [cb, h('span', { 'aria-hidden': 'true', text: d[1] })]) };
      });
      s.daysH = h('p', { 'class': 'hint', id: 'a_daysh', role: 'status' });
      s.time = h('input', { id: 'a_time', type: 'time', min: '07:00', max: '21:00', step: '300', 'aria-describedby': 'a_timeh', oninput: function () { setO('start_time', X.boxValue(s.time)); }, onchange: function () { setO('start_time', X.boxValue(s.time)); } });
      s.stop = h('input', { id: 'a_stop', type: 'time', min: '07:00', max: '21:00', step: '300', 'aria-describedby': 'a_stoph', oninput: function () { setO('end_time', X.boxValue(s.stop)); }, onchange: function () { setO('end_time', X.boxValue(s.stop)); } });
      s.timeH = h('p', { 'class': 'hint', id: 'a_timeh', role: 'status' });
      s.stopH = h('p', { 'class': 'hint', id: 'a_stoph', role: 'status' });
      s.daysOpts = h('div', { 'class': 'opts' }, s.days.map(function (x) { return x.label; }));
      s.times = h('div', { 'class': 'timepair2' }, [X.fld('a_time', 'Start time', s.time, h('div', null, [s.timeH, tagEl('start_time')]), 'tbox'), X.fld('a_stop', 'Stop time', s.stop, h('div', null, [s.stopH, tagEl('end_time')]), 'tbox')]);
      s.meet = h('div', { 'class': 'meetpart', id: 'a_meet' }, [
        h('fieldset', { 'class': 'dayset' }, [h('legend', { 'class': 'lbl', text: 'Days it meets' }), s.daysOpts, s.daysH, tagEl('days')]), s.times
      ]);
      s.room = h('select', { id: 'a_room', 'aria-describedby': 'a_roomh', onchange: function () { setO('room', s.room.value); } });
      s.roomH = h('p', { 'class': 'hint', id: 'a_roomh', text: X.KEEP_HINT });
      s.whoCopy = h('p', { 'class': 'acur', id: 'a_whocopy' });
      s.chip = h('div', { 'class': 'opts whochip', hidden: true });
      s.iq = h('input', { id: 'a_iq', type: 'search', autocomplete: 'off', spellcheck: 'false', placeholder: 'Start typing a name', 'aria-describedby': 'a_iqh', oninput: onWhoInput, onkeydown: onWhoKey });
      s.iqH = h('p', { 'class': 'hint', id: 'a_iqh', role: 'status' });
      s.sugg = h('div', { 'class': 'sugg', role: 'group', 'aria-label': 'Matching instructors', hidden: true, onkeydown: onSuggKey });
      s.role = h('select', { id: 'a_role', onchange: function () { A.o.instructor_role = s.role.value; refresh(); } },
        ((Fields.get('instructor_role') || {}).values || []).map(function (v) { return h('option', { value: String(v.code), text: v.label }); }));
      s.whoMore = h('div', { 'class': 'whomore', hidden: true }, [X.fld('a_role', 'Role of the new instructor', s.role, null, 'rolefld')]);
      s.who = h('div', { 'class': 'fld whofld' }, [h('label', { 'class': 'lbl', 'for': 'a_iq', text: 'Instructor' }), s.whoCopy, tagEl('instructor'), s.chip, s.iq, s.iqH, s.sugg, s.whoMore, tagEl('instructor_role')]);
      s.cap = h('input', { id: 'a_capn', type: 'number', inputmode: 'numeric', min: '0', max: String(X.CAP_MAX), step: '1', placeholder: 'Type a number', 'aria-describedby': 'a_caph', oninput: function () { setO('cap', X.boxValue(s.cap)); } });
      s.capH = h('p', { 'class': 'hint', id: 'a_caph', role: 'status' });
      s.why = A.kind === 'offer' ? buildWhy() : null;
      s.root = h('div', { 'class': 'pnbody opening', id: 'pn-asimple', role: 'tabpanel', 'aria-labelledby': 'tab-asimple' }, [s.nmbox, s.meet,
        h('div', { 'class': 'fld roomfld' }, [h('label', { 'class': 'lbl', 'for': 'a_room', text: 'Request a room' }), s.room, s.roomH, tagEl('room')]), s.who,
        h('div', { 'class': 'fld capfld' }, [h('label', { 'class': 'lbl', 'for': 'a_capn', text: 'Seat cap' }), s.cap, s.capH, tagEl('cap')])].concat(s.why ? [s.why.root] : []));
      P.focusOf = { days: s.days[0].cb, start_time: s.time, end_time: s.stop, room: s.room, instructor: s.iq, cap: s.cap };
      return s;
    }
    /* "Why is it needed this term?" (offer only, optional): the four reasons from the mockup, the last one takes words. It goes out as the request form's Justification column. */
    var WHY = ['Students need it to graduate', 'Long wait list on a related course', 'New requirement or program', 'Another reason'];
    function buildWhy() {
      var w = { radios: [] };
      w.other = h('input', { id: 'a_whyo', type: 'text', maxlength: '200', autocomplete: 'off', placeholder: 'Say why in a few words', 'aria-label': 'Your reason', hidden: true,
        oninput: function () { setO('justification', w.other.value); } });
      WHY.forEach(function (txt, i) {
        /* the arrow keys move between the radios, so a pick never moves the focus; a mouse click on "Another reason" does (a keyboard activation has detail 0) */
        var rb = h('input', { type: 'radio', name: 'a_why', value: String(i), onchange: function () { pickWhy(i); }, onclick: function (ev) { w.byMouse = ev.detail > 0; } });
        w.radios.push({ rb: rb, label: h('label', { 'class': 'daybox whyopt' }, [rb, h('span', { text: txt })]) });
      });
      w.clear = h('button', { type: 'button', 'class': 'linkbtn', hidden: true, onclick: function () { A.whyPick = -1; setO('justification', ''); syncWhy(); say('No reason given.'); if (P && P.simple.why) { P.simple.why.radios[0].rb.focus(); } }, text: 'Clear the reason' });
      w.root = h('fieldset', { 'class': 'fld whyfld' }, [h('legend', { 'class': 'lbl', text: 'Why is it needed this term? (optional)' }),
        h('div', { 'class': 'opts' }, w.radios.map(function (r) { return r.label; })), w.other, w.clear,
        h('p', { 'class': 'hint', text: 'This helps BigBoard decide. You can leave it empty.' })]);
      return w;
    }
    /* the first three are the reason itself; "Another reason" is the reason only once words are typed, so picking it with nothing typed sends nothing */
    function pickWhy(i) {
      var w = P.simple.why;
      A.whyPick = i;
      setO('justification', i === 3 ? w.other.value : WHY[i]);
      syncWhy();
      say(i === 3 ? 'Another reason. Type it in the box that follows.' : WHY[i] + '.');
      if (i === 3 && w.byMouse) { w.other.focus(); }
      w.byMouse = false;
    }
    /* put the reason in the form into the radios (the stored text is the truth) */
    function syncWhy() {
      var w = P && P.simple.why;
      if (!w) { return; }
      var i = A.whyPick;
      w.radios.forEach(function (r, k) { r.rb.checked = k === i; r.label.className = 'daybox whyopt' + (k === i ? ' on' : ''); });
      w.other.hidden = i !== 3;
      /* what is in the box is never rewritten while it is being typed in (a trailing space would be lost) */
      if (i === 3 && document.activeElement !== w.other) { w.other.value = A.o.justification === undefined ? '' : A.o.justification; }
      if (i !== 3) { w.other.value = ''; }
      w.clear.hidden = i < 0;
    }
    function advControl(fd, id) {
      var el, onv = function () { setO(fd.key, X.boxValue(el)); }, none = copyKeys(A.kind).indexOf(fd.key) >= 0 ? 'Not recorded' : 'BigBoard decides';
      if (X.hasValues(fd)) { el = h('select', { id: id, onchange: onv }, [h('option', { value: '', text: none })].concat(fd.values.map(function (v) { return h('option', { value: String(v.code), text: v.label }); }))); }
      else if (fd.kind === 'room') { el = h('select', { id: id, onchange: onv }, X.roomOptions(none)); }
      else if (fd.kind === 'number') { el = h('input', { id: id, type: 'number', inputmode: 'numeric', min: '0', max: String(X.NUM_MAX), step: '1', oninput: onv }); }
      else if (fd.kind === 'date') { el = h('input', { id: id, type: 'date', oninput: onv, onchange: onv }); }
      else if (fd.kind === 'bool') { el = h('select', { id: id, onchange: onv }, [h('option', { value: '', text: none }), h('option', { value: 'yes', text: 'Yes' }), h('option', { value: 'no', text: 'No' })]); }
      else if (/notes/.test(fd.key)) { el = h('textarea', { id: id, rows: '3', oninput: onv }); }
      else { el = h('input', { id: id, type: 'text', autocomplete: 'off', maxlength: '300', oninput: onv }); }
      return el;
    }
    function buildAdv() {
      var els = { fields: {} }, ids = Fields.groups.map(function (g) { return g.id; }), labels = {}, groups = [];
      Fields.groups.forEach(function (g) { labels[g.id] = g.label; });
      X.advFields().forEach(function (f) { if (ids.indexOf(f.group) < 0) { ids.push(f.group); labels[f.group] = f.group.charAt(0).toUpperCase() + f.group.slice(1); } });
      ids.forEach(function (gid) {
        var fs = X.advFields().filter(function (f) { return f.group === gid; });
        if (!fs.length) { return; }
        groups.push(h('fieldset', { 'class': 'agrp' }, [h('legend', { 'class': 'agl', text: labels[gid] })].concat(fs.map(function (fd) {
          var id = 'aa_' + fd.key, ctl = advControl(fd, id), v = h('p', { 'class': 'hint avh', id: id + '-v' }), ex = h('p', { 'class': 'hint', id: id + '-x', text: fd.explain || '' });
          ctl.setAttribute('aria-describedby', id + '-v ' + id + '-x');
          els.fields[fd.key] = { f: fd, ctl: ctl, v: v };
          P.focusOf[fd.key] = ctl;
          return h('div', { 'class': 'fld afld', 'data-key': fd.key }, [h('label', { 'class': 'lbl', 'for': id, text: fd.label }), tagEl(fd.key), ctl, v, ex]);
        }))));
      });
      els.root = h('div', { 'class': 'pnbody opening', id: 'pn-aadv', role: 'tabpanel', 'aria-labelledby': 'tab-aadv', hidden: true }, [
        h('p', { 'class': 'hint advintro', text: 'Everything else, copied from the model where it has a value. Change only what is different. Fields marked "BigBoard decides" are left for BigBoard to fill in unless you set them.' })].concat(groups));
      return els;
    }
    function build() {
      var p = {};
      P = p; p.tags = {}; p.focusOf = {};
      p.h2 = h('h2', { id: 'add-title', tabindex: '-1' });
      p.back = UI.btn({ icon: 'back', text: A.kind === 'offer' ? 'Back to the courses' : 'Back to the sections', onclick: function () { close(true); } });
      p.back.setAttribute('data-act', 'closePanel');
      p.hint = h('p', { 'class': 'muted chghint', text: A.kind === 'offer' ? 'The offering copies everything from the most recent section of this course that BigBoard has data for, so you only change what is different. Nothing is sent until you check out.' : 'The new section copies everything from the section you model it after, so you only change what is different. Nothing is sent until you check out.' });
      p.model = h('select', { id: 'a_model', 'aria-describedby': 'a_modelh', onchange: function () { onModel(p.model.value); } });
      p.modelH = h('p', { 'class': 'hint', id: 'a_modelh', role: 'status' });
      p.modelFld = h('div', { 'class': 'fld modelfld' }, [h('label', { 'class': 'lbl', 'for': 'a_model', text: 'Model it after' }), p.model, p.modelH]);
      p.num = h('div', { 'class': 'fld secnum' }, [h('span', { 'class': 'lbl', id: 'a_numl', text: 'Section number' }),
        h('p', { 'class': 'rofield', 'aria-labelledby': 'a_numl' }, [UI.icon('lock', 18), h('b', { text: 'assigned by BigBoard' })]),
        h('p', { 'class': 'hint', text: 'BigBoard gives the new section the next free number. It is never copied from the model.' })]);
      p.tabS = h('button', { type: 'button', role: 'tab', id: 'tab-asimple', 'aria-controls': 'pn-asimple', 'data-tab': 'simple', onclick: function () { showTab('simple'); }, onkeydown: tabKey, text: 'Simple changes' });
      p.advN = h('span', { 'class': 'badge tabn', hidden: true });
      p.tabA = h('button', { type: 'button', role: 'tab', id: 'tab-aadv', 'aria-controls': 'pn-aadv', 'data-tab': 'adv', onclick: function () { showTab('adv'); }, onkeydown: tabKey }, ['Advanced changes', p.advN]);
      p.tabs = h('div', { 'class': 'seg', role: 'tablist', 'aria-label': 'Kind of change' }, [p.tabS, p.tabA]);
      p.simple = buildSimple(); p.adv = buildAdv();
      p.warns = h('div', { 'class': 'chgwarns' });
      p.apply = h('button', { type: 'button', 'class': 'btn primary big', 'data-act': A.kind === 'offer' ? 'applyOffer' : 'applyAdd', 'aria-describedby': 'add-status', onclick: apply, text: A.kind === 'offer' ? 'Offer this course' : 'Add this section to cart' });
      p.cancel = h('button', { type: 'button', 'class': 'btn big', 'data-act': A.kind === 'offer' ? 'cancelOffer' : 'cancelAdd', onclick: cancel, text: 'Cancel' });
      p.status = h('p', { 'class': 'hint chgstatus', id: 'add-status', role: 'status', 'aria-live': 'polite' });
      p.root = h('section', { 'class': 'card pinned opening chg addp', id: 'add', 'aria-labelledby': 'add-title' }, [p.h2, p.back, p.hint, p.modelFld, p.num, p.tabs, p.simple.root, p.adv.root, p.warns,
        h('div', { 'class': 'chgfoot' }, [p.apply, p.cancel]), p.status]);
      return p;
    }
    function tabKey(ev) {
      var k = ev.key;
      if (k !== 'ArrowLeft' && k !== 'ArrowRight' && k !== 'Home' && k !== 'End') { return; }
      ev.preventDefault();
      showTab(k === 'Home' ? 'simple' : (k === 'End' ? 'adv' : (A.tab === 'simple' ? 'adv' : 'simple')), true);
    }
    function showTab(name, focus) {
      A.tab = name;
      if (!P) { return; }
      paintTabs();
      if (focus) { (name === 'adv' ? P.tabA : P.tabS).focus(); }
      say(name === 'adv' ? 'Advanced changes.' : 'Simple changes.');
    }
    function paintTabs() {
      var adv = A.tab === 'adv';
      [[P.tabS, !adv], [P.tabA, adv]].forEach(function (x) { x[0].setAttribute('aria-selected', String(x[1])); x[0].className = x[1] ? 'on' : ''; });
      P.simple.root.hidden = adv; P.adv.root.hidden = !adv;
    }
    function onDays() {
      var s = P.simple, nm = s.nomeet.checked, letters = nm ? '' : X.sortDays(s.days.filter(function (x) { return x.cb.checked; }).map(function (x) { return x.d; }));
      setO('days', nm ? NO_MEET : letters);
    }
    /* put what the form shows into the boxes (the copied value, or what the person changed); done when the panel opens and when the model changes, never while typing */
    function syncInputs() {
      var s = P.simple, d = eff('days');
      s.nomeet.checked = d === NO_MEET;
      s.days.forEach(function (x) { x.cb.checked = d !== NO_MEET && Util.dayList(d).indexOf(x.d) >= 0; });
      s.time.value = eff('start_time') === '?' ? '' : eff('start_time'); s.stop.value = eff('end_time') === '?' ? '' : eff('end_time');
      /* the first option is the copied room (it may not be on the list: an old room, or none); picking it again means no change */
      var cr = copyOf('room'), opts = X.roomOptions(blank(cr) ? 'No room copied' : cr + ' (copied)');
      Util.clear(s.room); opts.forEach(function (o) { s.room.appendChild(o); });
      s.room.value = A.o.room !== undefined ? A.o.room : '';
      s.cap.value = eff('cap') === '?' ? '' : eff('cap');
      s.iq.value = A.whoQ;
      s.role.value = A.o.instructor_role !== undefined ? A.o.instructor_role : (copyOf('instructor_role') || 'Prim Instr');
      Object.keys(P.adv.fields).forEach(function (k) {
        var x = P.adv.fields[k], v = eff(k), cv = copyOf(k);
        if (x.ctl.tagName === 'SELECT') {
          /* a copied value that is not one of the choices (an old code) still has to be shown and selectable */
          if (v !== '' && !Array.prototype.some.call(x.ctl.options, function (o) { return o.value === v; })) { x.ctl.insertBefore(h('option', { value: v, text: show(k, v) + ' (copied)' }), x.ctl.options[0].nextSibling); }
          /* with a copied value there is no blank choice: a blank would mean "nothing", and a new section never loses a copied value that way */
          x.ctl.options[0].disabled = !blank(cv);
        }
        x.ctl.value = v === '?' ? '' : v;
      });
      syncWhy();
    }
    /* the instructor lookup: the BigBoard list only, as in the edit panel */
    function pickWho(name) {
      A.whoQ = ''; A.suggOff = false;
      setO('instructor', name);
      if (A.o.instructor === undefined) { /* the same instructor as the model: nothing changes */ }
      else if (A.o.instructor_role === undefined) { A.o.instructor_role = copyOf('instructor_role') || 'Prim Instr'; }
      P.simple.iq.value = '';
      refresh();
      say('Picked ' + name + ' as the instructor of the new section.');
      var r = document.getElementById('a_role'); if (r && !P.simple.whoMore.hidden) { r.focus(); }
    }
    function onWhoInput(ev) { A.whoQ = ev.target.value; A.suggOff = false; refresh(); }
    function onWhoKey(ev) {
      var first = P.simple.sugg.querySelector('button');
      if (ev.key === 'ArrowDown' && first && !P.simple.sugg.hidden) { ev.preventDefault(); first.focus(); }
      else if (ev.key === 'Enter') { ev.preventDefault(); var m = X.matchNames(A.whoQ, Data.instructors(), 6); if (m.total === 1) { pickWho(m.list[0]); } }
      else if (ev.key === 'Escape' && !P.simple.sugg.hidden) { ev.preventDefault(); ev.stopPropagation(); A.suggOff = true; refresh(); }
    }
    function onSuggKey(ev) {
      var btns = Array.prototype.slice.call(P.simple.sugg.querySelectorAll('button')), i = btns.indexOf(document.activeElement);
      if (ev.key === 'ArrowDown' && i < btns.length - 1) { ev.preventDefault(); btns[i + 1].focus(); }
      else if (ev.key === 'ArrowUp') { ev.preventDefault(); if (i > 0) { btns[i - 1].focus(); } else { P.simple.iq.focus(); } }
      else if (ev.key === 'Escape') { ev.preventDefault(); ev.stopPropagation(); A.suggOff = true; refresh(); P.simple.iq.focus(); }
    }

    /* ---- the model picker ---- */
    function optionText(m) {
      var c = m.c, x = sp.sx(c);
      return 'Sec ' + c.section + ' · ' + sp.compInfo(x.comp).label + ' · ' + sp.whenText(c) + (x.names.length ? ' · ' + x.names[0] : '') + ' · class ' + c.class_nbr + (Remove.pure.isCancelled(c) ? ' · cancelled' : '');
    }
    function fillModels() {
      if (!P) { return; }
      var cands = candidates(A.course, State.term), sel = P.model, by = {}, order = [];
      Util.clear(sel);
      cands.forEach(function (m) { if (!by[m.t]) { by[m.t] = []; order.push(m.t); } by[m.t].push(m); });
      order.forEach(function (t) {
        var info = Data.termInfo(t);
        sel.appendChild(h('optgroup', { label: (info ? info.label : t) + (t === State.term ? ' (this term)' : '') + ' · ' + t }, by[t].map(function (m) { return h('option', { value: keyOf(m), text: optionText(m) }); })));
      });
      if (!cands.length && A.kind === 'offer') { sel.appendChild(h('option', { value: '', text: 'No earlier section on file' })); }
      if (A.model && cands.length) { sel.value = keyOf(A.model); }
      sel.disabled = !cands.length;
      var pending = modelTerms(State.term).filter(function (t) { return !Data.term(t) && !failed[t]; }), bad = modelTerms(State.term).filter(function (t) { return failed[t]; });
      var txt = A.kind === 'offer' ? (!cands.length && !pending.length ? A.course + ' has no section in any earlier term that BigBoard has data for, so there is nothing to copy. Fill in what you know; BigBoard asks for anything missing.' :
        'The most recent section of ' + A.course + ' is picked for you. Pick another if it fits better. ' + Util.plural(cands.length, 'section') + ' to pick from.') :
        (!cands.length && !pending.length ? 'No section of ' + A.course + ' exists in this term or an earlier one that BigBoard has data for, so there is nothing to model on. Use "Offer a departmental course" from the menu instead.' :
        'Only sections of ' + A.course + ' from this term or an earlier one can be a model. ' + Util.plural(cands.length, 'section') + ' to pick from.');
      if (pending.length) { txt += ' Loading ' + pending.map(function (t) { var i = Data.termInfo(t); return i ? i.label : t; }).join(', ') + '…'; }
      if (bad.length) { txt += ' Could not load ' + bad.join(', ') + ', so its sections are not listed.'; }
      X.setHint(P.modelH, txt, A.kind !== 'offer' && !cands.length && !pending.length);
    }
    function ensureLoaded() {
      modelTerms(State.term).forEach(function (code) {
        if (Data.term(code) || failed[code]) { return; }
        Data.loadTerm(code).then(function () { afterLoad(); }, function () { failed[code] = true; afterLoad(); });
      });
    }
    function afterLoad() {
      if (!A.open || !P) { return; }
      if (!A.model) { A.model = defaultModel(candidates(A.course, State.term), A.prefer, State.term); if (A.model) { syncInputs(); } }
      else if (A.kind === 'offer' && A.model.stub) { var dm = defaultOfferModel(A.course, State.term); if (!dm.stub) { A.model = dm; syncInputs(); } }
      fillModels(); refresh();
    }
    function onModel(val) {
      var cands = candidates(A.course, State.term), i, m = null;
      for (i = 0; i < cands.length; i++) { if (keyOf(cands[i]) === val) { m = cands[i]; break; } }
      if (!m) { return; }
      A.model = m;
      /* what was changed stays changed only where it still differs from the new model */
      Object.keys(A.o).slice().forEach(function (k) { if (k !== 'instructor_role' && same(k, copyOf(k), A.o[k])) { delete A.o[k]; } });
      if (A.o.instructor === undefined) { delete A.o.instructor_role; }
      syncInputs(); refresh();
      say('Copied from ' + modelTag(m) + '. ' + (Object.keys(A.o).length ? 'Your changes were kept.' : ''));
    }

    /* ---- repaint what depends on the form ---- */
    function fillTag(key, pl) {
      var el = P.tags[key], m = A.model, cp = pl.copy, isChanged = pl.fields[key] !== undefined, copied = copyKeys(A.kind).indexOf(key) >= 0;
      if (!el) { return; }
      Util.clear(el);
      if (key === 'instructor_role') {
        if (!A.o.instructor) { el.hidden = true; return; }
        el.hidden = false;
        if (isChanged && !same(key, cp.instructor_role, pl.fields.instructor_role)) { el.className = 'cptag chgd'; Util.append(el, [h('b', { 'class': 'chgtag', text: 'changed' }), h('span', { 'class': 'was', text: ' was ' + show(key, cp.instructor_role) })]); }
        else { el.className = 'cptag'; el.textContent = 'copied from ' + modelTag(m) + ' (same role)'; }
        return;
      }
      el.hidden = false;
      if (isChanged) {
        el.className = 'cptag chgd';
        Util.append(el, [h('b', { 'class': 'chgtag', text: copied ? 'changed' : 'set by you' })]);
        if (copied && !blank(cp[key])) { Util.append(el, [h('span', { 'class': 'was', text: ' was ' + show(key, cp[key]) })]); }
        Util.append(el, [document.createTextNode(' '), h('button', { type: 'button', 'class': 'linkbtn', 'aria-label': 'Use the copied value again for ' + Fields.label(key), onclick: function () { reset(key); }, text: copied ? 'Use the copied value' : 'Clear' })]);
      } else {
        el.className = 'cptag';
        el.textContent = copied ? (blank(cp[key]) && !(key === 'days' && cp.days === NO_MEET) ? 'nothing to copy: not recorded on ' + modelTag(m) : 'copied from ' + modelTag(m)) : 'not copied: BigBoard decides';
      }
    }
    function refresh() {
      if (!P || !A.open) { return; }
      var s = P.simple, m = A.model, pl, n;
      if (!m) {
        P.h2.textContent = 'Add a section of ' + A.course;
        P.apply.disabled = true; P.status.textContent = 'There is no section to model on yet.';
        return;
      }
      pl = plan(); P.pl = pl; n = pl.changed.length;
      P.h2.textContent = A.kind === 'offer' ? 'Offer ' + A.course + (m.stub ? ' from the catalog' : ', modeled on sec ' + m.c.section + ', ' + m.t) : 'Add a section like ' + tagOf(m.c);
      /* meeting pattern */
      var nm = s.nomeet.checked;
      s.nmbox.className = 'daybox nmbox' + (nm ? ' on' : ''); s.daysOpts.hidden = nm; s.times.hidden = nm;
      s.days.forEach(function (x) { x.label.className = 'daybox' + (x.cb.checked ? ' on' : ''); });
      var anyDay = s.days.some(function (x) { return x.cb.checked; });
      X.setHint(s.daysH, !nm && !anyDay ? (pl.copy.days === NO_MEET ? 'The model section has no set meeting time. Tick the days the new section meets.' : 'No day is ticked, so the copied days (' + Fields.daysFull(pl.copy.days) + ') stay.') : '', false);
      var tb = A.o.start_time !== undefined ? X.timeBox(A.o.start_time, 'start') : null, te = A.o.end_time !== undefined ? X.timeBox(A.o.end_time, 'stop', tb && tb.state === 'ok' ? tb.min : X.readTime(pl.copy.start_time)) : null;
      X.setHint(s.timeH, tb ? tb.text : (blank(pl.copy.start_time) ? 'The model section has no start time. Type one, or leave it for BigBoard.' : 'Type a time or click the clock to change it. Empty keeps the copied time. Classes run 7:00 AM to 9:00 PM.'), tb ? !tb.ok : false);
      X.setHint(s.stopH, te ? te.text : (blank(pl.copy.end_time) ? 'The model section has no stop time.' : 'Empty keeps the copied stop time.'), te ? !te.ok : false);
      s.time.setAttribute('aria-invalid', String(!!(tb && !tb.ok) || !!pl.fieldErrors.start_time)); s.stop.setAttribute('aria-invalid', String(!!(te && !te.ok)));
      /* room */
      var rw = pl.warnings.filter(function (w) { return w.key === 'room'; });
      s.roomH.textContent = X.KEEP_HINT + (rw.length ? ' ' + rw.map(function (w) { return w.text; }).join(' ') : '');
      /* instructor */
      var names = pl.copy.instructor ? pl.copy.instructor.split('; ') : [], mm = X.matchNames(A.whoQ, Data.instructors(), 6), total = Data.instructors().length;
      s.whoCopy.textContent = names.length ? names.join(', ') + (pl.copy.instructor_role ? ' (' + show('instructor_role', pl.copy.instructor_role) + ')' : '') : 'The model section lists no instructor.';
      s.whoCopy.className = 'acur' + (A.o.instructor ? ' faint' : '');
      Util.clear(s.chip);
      if (A.o.instructor) {
        s.chip.hidden = false;
        s.chip.appendChild(h('span', { 'class': 'chip on' }, [A.o.instructor, h('button', { type: 'button', 'class': 'x', 'aria-label': 'Go back to the copied instructor', onclick: function () { reset('instructor'); } }, [UI.icon('x', 16)])]));
      } else { s.chip.hidden = true; }
      Util.clear(s.sugg);
      mm.list.forEach(function (nm2) { s.sugg.appendChild(h('button', { type: 'button', 'class': 'sg', onclick: function () { pickWho(nm2); }, text: nm2 })); });
      s.sugg.hidden = !mm.list.length || A.suggOff;
      var iqText = !total ? 'The BigBoard faculty list is not available, so the instructor cannot be changed here.' :
        (!String(A.whoQ).trim() ? 'To use a different instructor, pick a name from the BigBoard faculty list. You can only pick a name from it.' :
        (mm.total ? (mm.total === 1 ? '1 name matches. Pick it to use it.' : (mm.total > mm.list.length ? mm.total + ' names match. Showing ' + mm.list.length + ', keep typing to narrow it.' : mm.total + ' names match. Pick one to use it.')) : 'No one on the BigBoard faculty list matches. Check the spelling.'));
      X.setHint(s.iqH, iqText, !!String(A.whoQ).trim() && !mm.total);
      s.whoMore.hidden = !A.o.instructor;
      s.role.value = A.o.instructor_role !== undefined ? A.o.instructor_role : s.role.value;
      /* seats */
      var cc = X.capCheck(A.o.cap);
      X.setHint(s.capH, cc.bad ? cc.text : (A.o.cap === undefined ? (pl.copy.cap === null ? 'The model section has no seat cap. Type the total number of seats you want.' : 'Type the total number of seats you want, not the change. Empty keeps the copied cap.') : 'The new section gets ' + cc.n + ' seats.'), !!cc.bad);
      s.cap.setAttribute('aria-invalid', String(!!cc.bad));
      /* advanced */
      var setN = 0;
      Object.keys(P.adv.fields).forEach(function (k) {
        var x = P.adv.fields[k], fe = pl.fieldErrors[k], val = A.o[k], txt = '', bad = false;
        if (fe) { txt = fe; bad = true; }
        else if (val !== undefined && val !== '' && X.hasValues(x.f)) { var ch = Fields.choice(k, val); txt = ch ? ch.label + ': ' + (ch.explain || '') : ''; }
        var w = pl.warnings.filter(function (q) { return q.key === k; });
        if (w.length && !bad) { txt += (txt ? ' ' : '') + w.map(function (q) { return q.text; }).join(' '); }
        X.setHint(x.v, txt, bad);
        x.ctl.setAttribute('aria-invalid', String(bad));
        if (pl.fields[k] !== undefined) { setN += 1; }
      });
      P.advN.hidden = !setN; P.advN.textContent = String(setN); P.advN.setAttribute('aria-label', Util.plural(setN, 'advanced change') + ' set');
      Object.keys(P.tags).forEach(function (k) { fillTag(k, pl); });
      /* messages that belong to no single box */
      Util.clear(P.warns);
      var own = { start_time: 1, end_time: 1, cap: 1, instructor: 1, instructor_rm: 1 }, errs = pl.errors.filter(function (e) { return !own[e.key] && !P.adv.fields[e.key]; }), ws = pl.warnings.filter(function (w) { return w.key !== 'room' && !P.adv.fields[w.key]; });
      pl.errors.forEach(function (e) { if (P.adv.fields[e.key] && e.key !== 'credits' && e.key !== 'end_date') { errs = errs.filter(function (x) { return x !== e; }); } });
      var colText = collisionText(pl.collisions);
      if (errs.length) { P.warns.appendChild(h('div', { 'class': 'warn bad', role: 'note' }, [h('span', null, [h('b', { text: 'This cannot be added yet. ' }), h('ul', null, errs.map(function (e) { return h('li', { text: e.text }); }))])])); }
      var wl = ws.map(function (w) { return w.text; }).concat(pl.warnings.filter(function (w) { return (w.key === 'start_date' || w.key === 'class_status') && P.adv.fields[w.key]; }).map(function (w) { return w.text; }));
      if (colText) { wl.unshift(colText); }
      if (wl.length) { P.warns.appendChild(h('div', { 'class': 'warn collide', role: 'note' }, [h('span', null, [h('b', { text: 'Worth a look. ' }), 'You can still add this; BigBoard checks it too.', h('ul', null, wl.map(function (t) { return h('li', { text: t }); }))])])); }
      /* the button */
      P.apply.disabled = pl.errors.length > 0;
      var why;
      if (pl.errors.length) { why = 'Fix ' + Util.plural(pl.errors.length, 'thing') + ' first. ' + pl.errors[0].text; }
      else if (A.kind === 'offer' && m.stub && !n) { why = 'Nothing could be copied for ' + A.course + ', so the offering starts empty. Fill in what you know; BigBoard asks for anything missing.'; }
      else if (A.kind === 'offer' && m.stub) { why = 'The offering has ' + Util.plural(n, 'thing') + ' set by you: ' + pl.changed.map(function (x) { return x.label.toLowerCase(); }).join(', ') + '.'; }
      else if (!n) { why = 'The ' + (A.kind === 'offer' ? 'offering' : 'new section') + ' will be a plain copy of ' + modelTag(m) + '. Change anything that should be different, or ' + (A.kind === 'offer' ? 'offer it' : 'add it') + ' as it is.'; }
      else { why = 'The ' + (A.kind === 'offer' ? 'offering' : 'new section') + ' copies ' + modelTag(m) + ' and changes ' + Util.plural(n, 'thing') + ': ' + pl.changed.map(function (x) { return x.label.toLowerCase(); }).join(', ') + '.'; }
      P.status.textContent = why;
      if (H && H.onChange) { H.onChange(pl); }
    }

    /* ---- open, close, add ---- */
    function open() {
      var slot = Search.slot('panel'), actions = Search.slot('actions');
      if (!slot || !Search.canTick()) { return false; }
      var secs = Search.sections();
      if (!secs.length) { say('Tick the section to copy first.'); return false; }
      var courses = {}; secs.forEach(function (c) { courses[c.course] = 1; });
      if (Object.keys(courses).length > 1) { say('Tick sections of one course only. A new section is modeled on one course at a time.'); return false; }
      if (Edit.state().open) { Edit.close(false); }
      A = fresh(); A.open = true; A.course = secs[0].course; A.prefer = secs;
      A.model = defaultModel(candidates(A.course, State.term), secs, State.term);
      Util.clear(slot); P = null; build(); slot.appendChild(P.root);
      if (actions) { actions.hidden = true; }
      paintTabs(); syncInputs(); fillModels(); refresh(); ensureLoaded();
      P.h2.focus({ preventScroll: true }); P.root.scrollIntoView({ block: 'start' });
      say(P.h2.textContent + '. ' + P.hint.textContent);
      return true;
    }
    /* "Offer a course": the same panel on the offer board. opts {course, slot, onClose, onAdded}; false when it cannot open (view-only term, no slot). */
    function openOffer(opts) {
      if (!opts || !opts.slot || !opts.course || !Data.isOpen(State.term)) { return false; }
      A = fresh(); A.kind = 'offer'; A.open = true; A.course = opts.course;
      H = { slot: opts.slot, onClose: opts.onClose, onAdded: opts.onAdded, onChange: opts.onChange };
      A.model = defaultOfferModel(A.course, State.term);
      Util.clear(opts.slot); P = null; build(); opts.slot.appendChild(P.root);
      paintTabs(); syncInputs(); fillModels(); refresh(); ensureLoaded();
      P.h2.focus({ preventScroll: true }); P.root.scrollIntoView({ block: 'start' });
      say(P.h2.textContent + '. ' + P.hint.textContent);
      return true;
    }
    function close(refocus) {
      if (A.kind === 'offer') {
        var host = H;
        A = fresh(); P = null; H = null;
        if (host && host.slot) { Util.clear(host.slot); }
        if (refocus && host && host.onClose) { host.onClose(); }
        return;
      }
      var slot = Search.slot('panel'), actions = Search.slot('actions');
      A = fresh(); P = null;
      if (slot) { Util.clear(slot); }
      if (actions) { actions.hidden = false; }
      if (refocus) { var b = document.querySelector('[data-act="addLike"]'); if (b) { b.focus(); } }
    }
    function cancel() { close(true); say('Nothing was added to your cart.'); }
    function apply() {
      if (!P || !A.model) { return; }
      var pl = plan();
      if (pl.errors.length) { refresh(); say('This cannot be added yet. ' + pl.errors[0].text); return; }
      var term = State.term, offer = A.kind === 'offer', host = H;
      var label = offer ? 'Offered ' + pl.course + (pl.stub ? '' : ', like sec ' + pl.model.s) : 'Added a new section of ' + pl.course + ', like sec ' + pl.model.s;
      var res = Cart.addMany([lineOf(pl, term)], { label: label });
      if (!res.ok) { X.setHint(P.status, res.message, true); say(res.message); return; }
      close(false);
      if (offer) { say(label + ' to your cart.'); if (host && host.onAdded) { host.onAdded({ label: label, plan: pl }); } return; }
      say(label + ' to your cart. Tick another section to add one more.');
      var bar = document.querySelector('#sp-cartbar .cartbar'); if (bar) { bar.focus(); }
    }

    /* the cart bar's clash check reads an added section's model from the model's own term; after a reload that term may not be loaded yet */
    function loadModelTerms() {
      var term = State.term;
      if (!Data.isOpen(term)) { return; }
      Cart.items(term).forEach(function (it) {
        var t = (it.kind === 'add' || it.kind === 'offer') && it.model ? it.model.t : '';
        if (t && !Data.term(t) && Data.termInfo(t) && !failed[t]) { Data.loadTerm(t).then(function () { Edit.paintBar(); }, function () { failed[t] = true; }); }
      });
    }
    function wire() {
      if (wired) { return; }
      wired = true;
      Bus.on('cart', loadModelTerms);
      Bus.on('ticks', function () { if (A.open && A.kind === 'add' && !Search.ticks().length) { close(false); say('No sections are ticked, so the add panel closed.'); } });
      Bus.on('mode', function () { if (A.open && A.kind === 'add') { close(false); } });
      Bus.on('term', function () { A = fresh(); P = null; H = null; failed = {}; });
    }
    wire();
    hooks.addLike = function () { open(); };
    var prevStep3 = hooks.step3;
    hooks.step3 = function (api) {
      if (api.mode !== 'add') { return prevStep3 ? prevStep3(api) : false; }
      if (!api.canRequest || !api.ticks.length) { return false; }
      open();
      return true;
    };
    var prevBar = hooks.cartBar;
    hooks.cartBar = function (slot, api) { A = fresh(); P = null; if (prevBar) { prevBar(slot, api); } loadModelTerms(); };

    /* the default model of an offer: the course's newest section in a model term that is not cancelled (else the newest of any kind); with none, a blank "model" built from the catalog entry */
    function stubModel(course, term) {
      var cat = null;
      Data.catalog().forEach(function (e) { if (e.course === course) { cat = e; } });
      var comp = (cat && cat.components && cat.components[0]) || 'LEC', title = cat ? sp.titleCase(String(cat.title || '').toUpperCase()) : '', cr = cat && cat.credits !== null && cat.credits !== undefined && String(cat.credits).trim() !== '' ? String(cat.credits) : '';
      var c = { _stub: true, id: '', course: course, title: title || course, section: '', class_nbr: '', component: comp, instructors: [], meetings: [], enrolled: null, cap: null, status: '',
        combined_with: [], group: null, topic: null, sis: cr ? { credits: cr, component: comp } : { component: comp } };
      return { c: c, t: term, stub: true };
    }
    function defaultOfferModel(course, term) {
      var cands = candidates(course, term), i;
      for (i = 0; i < cands.length; i++) { if (!Remove.pure.isCancelled(cands[i].c)) { return cands[i]; } }
      return cands[0] || stubModel(course, term);
    }

    return { open: open, openOffer: openOffer, close: close, apply: apply, cancel: cancel, state: function () { return JSON.parse(JSON.stringify(A)); },
      pure: { defaultOfferModel: defaultOfferModel, stubModel: stubModel, copyKeys: copyKeys, termRank: termRank, modelTerms: modelTerms, candidates: candidates, defaultModel: defaultModel, copyValues: copyValues, same: same, planAdd: planAdd, lineOf: lineOf, clashesWith: clashesWith, collisionText: collisionText, COPY: COPY } };
  })();

  /* ======================================================================= 11f  REMOVE */
  /* "Remove from term" (Remove mode of the search page). It always shows a review step first. Per ticked course the person picks how much comes off:
   *   section       only the ticked sections                      (r "section")
   *   kind:LAB      every section of that kind in the course      (r "kind:LAB"), offered for each kind among the ticked sections
   *   course        every class under that course number          (r "course"); a special-topics number such as BIOL-K 395 covers all its topics
   * and is asked ONCE per course for a reason and the acknowledgement. A scope expands the way intake expands it: from every section of the course in
   * the term (never from what the search page happens to show), skipping sections that are already cancelled or have stopped enrolling.
   * The cart gets one line per course and scope: its targets list every affected section with its enrollment, so the wire carries one cancel item
   * per section, each with the [C] reason and acknowledgement, r, and e when enrolled is above 0. A whole-course removal is ONE line toward the caps.
   * What is already in the cart for the course is merged in (a wider scope swallows a narrower one), so a course never has overlapping lines.
   * The pure logic is exported as Cork.remove.pure. */
  var Remove = (function () {
    var sp = Search.pure, hooks = Search.hooks;
    var REASONS = ['Not enough students', 'Instructor is not available', 'Room problem', 'Duplicate of another section', 'Something else'];
    var OTHER = REASONS[REASONS.length - 1];
    var ACK_TEXT = 'I understand students may be enrolled. I also understand this cancellation cannot be undone and these sections will not automatically appear on future semesters\' schedules.';
    var PARTS = { LAB: 1, RCT: 1, DIS: 1 };
    var P = null, R = fresh(), wired = false;
    function fresh() { return { open: false, by: {}, tried: false, quiet: false }; }
    function say(msg) { UI.announce(msg); }

    /* ---------------------------------------------------------------- pure */
    function bySec(a, b) { return a.section < b.section ? -1 : a.section > b.section ? 1 : 0; }
    function nbrOf(c) { return String(c.class_nbr); }
    function kindOf(c) { return sp.sx(c).comp; }
    /* intake leaves cancelled and stop-enrollment sections out of a whole-course or whole-kind removal */
    function isCancelled(c) { return /^(cancel|stop enrol)/i.test(String(c.status || '').trim()); }
    function allOf(term, course) { return ((term && term.byCourse[course]) || []).slice().sort(bySec); }
    function liveOf(term, course) { return allOf(term, course).filter(function (c) { return !isCancelled(c); }); }
    function enrolledOf(c) { return typeof c.enrolled === 'number' && isFinite(c.enrolled) && c.enrolled >= 0 ? Math.floor(c.enrolled) : null; }
    function sumEnrolled(list) { var n = 0; list.forEach(function (c) { n += enrolledOf(c) || 0; }); return n; }
    function validKind(k) { return /^[A-Z]{2,4}$/.test(k) && k !== 'OTH'; }
    function countsText(list) {
      var n = {}, order = [];
      list.forEach(function (c) { var k = kindOf(c); if (!n[k]) { n[k] = 0; order.push(k); } n[k] += 1; });
      order.sort(function (a, b) { return sp.compInfo(a).order - sp.compInfo(b).order; });
      return order.map(function (k) { var i = sp.compInfo(k); return Util.plural(n[k], i.one, i.many); }).join(', ');
    }
    function sectionsText(list, max) {
      var names = list.map(function (c) { return c.section; });
      max = max || 6;
      return names.length > max ? names.slice(0, max).join(', ') + ' and ' + (names.length - max) + ' more' : names.join(', ');
    }
    /* the choices for one course: the ticked sections; every section of each ticked kind (only when that adds sections); the whole course */
    function scopeOptions(term, course, ticked) {
      var live = liveOf(term, course), out = [{ scope: 'section', count: ticked.length }], seen = {}, kinds = [];
      ticked.forEach(function (c) { var k = kindOf(c); if (!seen[k] && validKind(k)) { seen[k] = 1; kinds.push(k); } });
      kinds.sort(function (a, b) { return sp.compInfo(a).order - sp.compInfo(b).order; });
      kinds.forEach(function (k) {
        var all = live.filter(function (c) { return kindOf(c) === k; }), mine = ticked.filter(function (c) { return kindOf(c) === k && !isCancelled(c); });
        if (all.length > mine.length) { out.push({ scope: 'kind:' + k, count: all.length, kind: k, ticked: mine.length }); }
      });
      out.push({ scope: 'course', count: live.length });
      return out;
    }
    /* what a course's removal is, from the cart lines already there and the new choice: {whole, kinds, loose} */
    function specOf(existing, ticked, scope) {
      var spec = { whole: false, kinds: [], loose: [] };
      function kind(k) { if (spec.kinds.indexOf(k) < 0) { spec.kinds.push(k); } }
      function loose(n) { if (n && spec.loose.indexOf(String(n)) < 0) { spec.loose.push(String(n)); } }
      (existing || []).forEach(function (it) {
        if (it.scope === 'course') { spec.whole = true; }
        else if (typeof it.scope === 'string' && it.scope.indexOf('kind:') === 0) { kind(it.scope.slice(5)); }
        else { (it.targets || [{ class_nbr: it.class_nbr }]).forEach(function (t) { loose(t.class_nbr); }); }
      });
      ticked.forEach(function (c) { loose(nbrOf(c)); });
      if (scope === 'course') { spec.whole = true; }
      else if (typeof scope === 'string' && scope.indexOf('kind:') === 0) { kind(scope.slice(5)); }
      return spec;
    }
    /* spec -> the lines to send: [{scope, sections}]. The wider scope is one line; whatever it does not cover (a ticked section of another kind,
     * a ticked section that has stopped enrolling) goes in one "section" line, so nothing that was ticked is dropped. */
    function compose(term, course, spec) {
      var live = liveOf(term, course), lines = [], covered = {};
      function cover(scope, secs) { if (secs.length) { lines.push({ scope: scope, sections: secs }); secs.forEach(function (c) { covered[nbrOf(c)] = 1; }); } }
      if (spec.whole) { cover('course', live); }
      else {
        spec.kinds.slice().sort(function (a, b) { return sp.compInfo(a).order - sp.compInfo(b).order; }).forEach(function (k) {
          cover('kind:' + k, live.filter(function (c) { return kindOf(c) === k; }));
        });
      }
      var rest = [];
      spec.loose.forEach(function (n) { var c = term.byNbr[n]; if (c && c.course === course && !covered[n]) { rest.push(c); } });
      rest.sort(bySec);
      if (rest.length) { lines.push({ scope: 'section', sections: rest }); }
      return lines;
    }
    function uniqueSections(lines) {
      var seen = {}, out = [];
      lines.forEach(function (l) { l.sections.forEach(function (c) { if (!seen[nbrOf(c)]) { seen[nbrOf(c)] = 1; out.push(c); } }); });
      return out.sort(bySec);
    }
        /* what to tell the person about a removal: enrollment, lectures that go while labs stay, linked parts left behind, edits already in the cart.
     * {code, level: bad|warn|info, text, parts?: [sections that would stay], sections?: [...]}. Nothing here blocks. */
    function warningsFor(term, course, removed, items) {
      var out = [], live = liveOf(term, course), gone = {};
      removed.forEach(function (c) { gone[nbrOf(c)] = 1; });
      var withEnr = removed.filter(function (c) { return (enrolledOf(c) || 0) > 0; }), total = sumEnrolled(removed);
      if (withEnr.length) {
        out.push({ code: 'enrolled', level: 'bad', total: total, sections: withEnr,
          text: 'Students are enrolled: ' + Util.plural(total, 'seat') + ' filled across ' + Util.plural(withEnr.length, 'section') + ' you are removing (the list above shows each one). Removing a section can move or drop the students in it. BigBoard will check with you before anything is cancelled.' + (withEnr.some(function (c) { return kindOf(c) === 'LEC'; }) && withEnr.some(function (c) { return kindOf(c) !== 'LEC'; }) ? ' A student in both a lecture and its lab is counted in each.' : '') });
      }
      var lecs = live.filter(function (c) { return kindOf(c) === 'LEC'; });
      var keptParts = live.filter(function (c) {
        if (gone[nbrOf(c)] || kindOf(c) === 'LEC') { return false; }
        if (PARTS[kindOf(c)]) { return true; }
        return !!c.group && lecs.some(function (l) { return gone[nbrOf(l)] && l.group === c.group; });
      });
      var lecturesGone = lecs.length > 0 && lecs.every(function (c) { return gone[nbrOf(c)]; });
      if (lecturesGone && keptParts.length) {
        out.push({ code: 'lectures_only', level: 'warn', parts: keptParts,
          text: 'You are removing ' + (lecs.length === 1 ? 'the only lecture' : 'every lecture') + ' of ' + course + ' but keeping ' + countsText(keptParts) + '. Those would be left with no lecture to belong to.' });
      } else {
        var orphaned = keptParts.filter(function (c) { return !!c.group && lecs.some(function (l) { return gone[nbrOf(l)] && l.group === c.group; }); });
        if (orphaned.length) {
          out.push({ code: 'linked_parts', level: 'warn', parts: orphaned,
            text: 'Removing a lecture also affects its ' + countsText(orphaned) + ', which are linked to it and are not being removed.' });
        }
      }
      var edits = (items || []).filter(function (it) { return it.kind === 'edit' && it.course === course && gone[String(it.class_nbr)]; });
      if (edits.length) {
        out.push({ code: 'edits', level: 'info', text: Util.plural(edits.length, 'edit') + ' in your cart ' + (edits.length === 1 ? 'is' : 'are') + ' for sections you are removing. They stay in the cart, so BigBoard will see both.' });
      }
      return out;
    }
    function reasonOf(st) { return st.reason === OTHER ? String(st.other || '').trim() : String(st.reason || ''); }
    /* the choices already in the cart for a course, to start from (a person comes back to add one more section) */
    function prefill(existing) {
      var st = { scope: 'section', reason: '', other: '', ack: false }, f = existing && existing.length ? (existing[0].fields || {}) : null;
      if (f && f.reason) {
        if (REASONS.indexOf(f.reason) >= 0 && f.reason !== OTHER) { st.reason = f.reason; } else { st.reason = OTHER; st.other = String(f.reason); }
      }
      return st;   /* the acknowledgement is never carried over: it is given again each time a removal is reviewed */
    }
    function cartLine(term, course, title, ln, reason, asOf) {
      var targets = ln.sections.map(function (c) { return { class_nbr: nbrOf(c), section: c.section, enrolled: enrolledOf(c) }; });
      var withNum = ln.sections.filter(function (c) { return enrolledOf(c) !== null; });
      return { kind: 'remove', term: term.code, course: course, title: title, section: targets.length === 1 ? targets[0].section : '', class_nbr: '', scope: ln.scope,
        enrolled: withNum.length ? sumEnrolled(withNum) : null, targets: targets, fields: { reason: reason, ack: true }, was: {}, model: null, note: '', as_of: asOf };
    }
    /* The whole plan for the ticked sections. by: {course: {scope, reason, other, ack}}; items: the cart's lines for the term.
     * -> {courses: [{course, title, options, scope, state, existing, lines, removed, enrolled, warnings, errors, skipped}], errors, ready, cartLines, drops, lineCount, sectionCount} */
    function planRemove(term, ticked, by, items) {
      by = by || {}; items = items || [];
      var order = [], tk = {}, asOf = (term && term.sis_as_of) || Util.todayIso();
      ticked.forEach(function (c) { if (!tk[c.course]) { tk[c.course] = []; order.push(c.course); } tk[c.course].push(c); });
      var idx = sp.indexTerm(term), cartLines = [], drops = [], errors = [], dropIds = {};
      var courses = order.map(function (course) {
        var existing = items.filter(function (it) { return it.kind === 'remove' && it.course === course; });
        var st = Object.assign({ scope: 'section', reason: '', other: '', ack: false }, by[course] || prefill(existing));
        var options = scopeOptions(term, course, tk[course]);
        if (!options.some(function (o) { return o.scope === st.scope; })) { st.scope = 'section'; }
        var lines = compose(term, course, specOf(existing, tk[course], st.scope)), removed = uniqueSections(lines), errs = [];
        var title = (idx.by[course] && idx.by[course].title) || (tk[course][0] && sp.titleCase(tk[course][0].title)) || '';
        var skipped = st.scope === 'section' ? 0 : allOf(term, course).filter(isCancelled).length;
        if (!removed.length) { errs.push({ key: 'none', text: 'Nothing is left to remove: every section of ' + course + ' is already cancelled or closed to new students.' }); }
        if (!reasonOf(st)) { errs.push({ key: 'reason', text: st.reason === OTHER ? 'Say what the reason is.' : 'Pick a reason.' }); }
        if (!st.ack) { errs.push({ key: 'ack', text: 'Tick the box to confirm.' }); }
        var reason = reasonOf(st), made = lines.map(function (ln) { return cartLine(term, course, title, ln, reason, asOf); });
        var kept = {};
        made.forEach(function (it) { cartLines.push(it); kept[it.scope] = 1; });
        existing.forEach(function (it) { if (!(it.class_nbr === '' && kept[it.scope]) && !dropIds[it.id]) { dropIds[it.id] = 1; drops.push(it.id); } });
        var multipart = !!(idx.by[course] && Object.keys(idx.by[course].comps).length > 1);
        return { course: course, title: title, multipart: multipart, options: options, scope: st.scope, state: st, existing: existing, lines: lines, removed: removed, enrolled: sumEnrolled(removed),
          warnings: warningsFor(term, course, removed, items), errors: errs, skipped: skipped, ticked: tk[course] };
      });
      /* the caps, over the cart as it would stand */
      if (cartLines.length) {
        var next = items.filter(function (it) { return !dropIds[it.id] && !(it.kind === 'remove' && order.indexOf(it.course) >= 0 && cartLines.some(function (n) { return n.course === it.course && n.scope === it.scope && it.class_nbr === ''; })); }).concat(cartLines);
        var lim = Cart.check(next);
        lim.problems.forEach(function (p) { errors.push({ key: 'limit', text: p.message }); });
        var after = lim.total;
      }
      var ready = !!courses.length && !errors.length && courses.every(function (c) { return !c.errors.length; });
      var n = 0; courses.forEach(function (c) { n += c.removed.length; });
      return { courses: courses, errors: errors, ready: ready, cartLines: cartLines, drops: drops, lineCount: after === undefined ? Cart.lineCount(term.code) : after, sectionCount: n };
    }

    /* ---------------------------------------------------------------- the panel */
    function ticked() { return Search.sections(); }
    function plan() { return planRemove(Data.term(State.term), ticked(), R.by, Cart.items(State.term)); }
    /* what the review shows, as one string: the sections that come off, their enrollment and the warnings, per course, plus the cart lines the removal swallows.
     * A confirmation is only good for the review it was given on, so a changed signature means the person must look again. */
    function sigOf(pl) {
      return JSON.stringify([pl.courses.map(function (c) {
        return [c.course, c.scope, c.removed.map(function (s) { return nbrOf(s) + ':' + (enrolledOf(s) === null ? '' : enrolledOf(s)); }), c.warnings.map(function (w) { return w.code + w.text; }), c.skipped, c.existing.length];
      }), pl.drops]);
    }
    function stateOf(c) {
      if (!R.by[c.course]) { R.by[c.course] = Object.assign({ scope: 'section', reason: '', other: '', ack: false }, prefill(c.existing)); }
      return R.by[c.course];
    }
    function chk(on) { return h('span', { 'class': 'ck', 'aria-hidden': 'true' }, [UI.icon('check', 16)]); }
    function warnIcon() { return UI.icon('warn', 24); }
    function enrText(c) { var n = enrolledOf(c); return n === null ? 'enrollment not recorded' : n + ' enrolled'; }
    function scopeLabel(o, course, term) {
      var idx = sp.indexTerm(term).by[course], live = liveOf(term, course);
      if (o.scope === 'section') { return ['Only the ticked sections', Util.plural(o.count, 'section') + ': ' + sectionsText(ticked().filter(function (c) { return c.course === course; }))]; }
      if (o.scope === 'course') {
        var multi = idx && idx.topics && idx.topics.length > 1;
        return ['The whole course', 'Every class under ' + course + ': ' + Util.plural(o.count, 'section') + (multi ? ' in ' + idx.topics.length + ' topics' : '') + ' (' + countsText(live) + ')'];
      }
      var i = sp.compInfo(o.kind);
      return ['All ' + i.many + ' of this course', Util.plural(o.count, i.one, i.many) + ', including the ' + o.ticked + ' you ticked'];
    }
    function courseBlock(c, i, term) {
      var st = stateOf(c), id = 'rm' + i, kids = [];
      var head = h('h3', { id: id + '-h', tabindex: '-1', 'data-key': 'c' + i }, [h('span', { text: c.course }), c.title ? h('span', { 'class': 'rmt', text: ' · ' + c.title }) : null]);
      kids.push(head);
      if (c.multipart) {
        kids.push(h('p', { 'class': 'rmmulti' }, [h('b', { 'class': 'rmtag', text: 'Multi-part course' }), ' ' + countsText(liveOf(term, c.course)) + '. Labs and recitations are linked to their lecture, so check what stays.']));
      }
      /* scope */
      var radios = c.options.map(function (o, k) {
        var inp = h('input', { type: 'radio', name: id + '-scope', value: o.scope, 'data-key': id + '-scope-' + k, 'data-scope': o.scope, onchange: function () { st.scope = o.scope; paint(id + '-scope-' + k); say(scopeLabel(o, c.course, term)[0] + '.'); } });
        inp.checked = c.scope === o.scope;
        var lab = scopeLabel(o, c.course, term);
        return h('label', { 'class': 'rmopt' + (c.scope === o.scope ? ' on' : '') }, [inp, h('span', null, [h('b', { text: lab[0] }), h('span', { 'class': 'rmd', text: lab[1] })])]);
      });
      kids.push(h('fieldset', { 'class': 'rmscope' }, [h('legend', { 'class': 'lbl', text: 'What should come off?' }), h('div', { 'class': 'rmopts' }, radios)]));
      /* what goes */
      var rows = c.removed.map(function (s) {
        var tk = c.ticked.indexOf(s) >= 0 || c.ticked.some(function (t) { return nbrOf(t) === nbrOf(s); });
        return h('li', null, [h('b', { text: sp.compInfo(kindOf(s)).label + ' ' + s.section }), h('span', { text: ' · class ' + s.class_nbr + ' · ' + sp.whenText(s) + ' · ' }), h('span', { 'class': enrolledOf(s) > 0 ? 'rmen' : '', text: enrText(s) }), tk ? null : h('span', { 'class': 'rmextra', text: ' (added by your choice)' })]);
      });
      var sum = Util.plural(c.removed.length, 'section') + ' will come off the term' + (c.enrolled ? ': ' + Util.plural(c.enrolled, 'seat') + ' filled' : '');
      var det = h('details', { 'class': 'rmlist' }, [h('summary', { 'data-key': id + '-sum', text: sum + (c.removed.length ? ' (see which)' : '') }), h('ul', null, rows)]);
      if (c.removed.length <= 10) { det.setAttribute('open', ''); }
      kids.push(det);
      var notes = [];
      if (c.existing.length) { var ex = {}; c.existing.forEach(function (it) { (it.targets || [{ class_nbr: it.class_nbr }]).forEach(function (t) { ex[t.class_nbr] = 1; }); }); notes.push('Your cart already removes ' + Util.plural(Object.keys(ex).length, 'section') + ' of this course. They stay, and this adds to them.'); }
      if (c.skipped) { notes.push(Util.plural(c.skipped, 'section') + ' of this course ' + (c.skipped === 1 ? 'is' : 'are') + ' already cancelled or closed to new students and ' + (c.skipped === 1 ? 'is' : 'are') + ' left alone.'); }
      var extra = c.lines.filter(function (l) { return l.scope === 'section'; }).length && c.lines.length > 1;
      if (extra) { notes.push('The sections you ticked that are outside your choice are removed too, in a second line for ' + c.course + '.'); }
      notes.forEach(function (t) { kids.push(h('p', { 'class': 'hint rmnote', text: t })); });
      /* warnings */
      var ws = c.warnings.map(function (w) {
        var btn = null;
        if (w.parts && w.parts.length) {
          btn = h('button', { type: 'button', 'class': 'btn', 'data-key': id + '-' + w.code, onclick: function () { addParts(w.parts, c.course, i); }, text: 'Also remove the ' + Util.plural(w.parts.length, 'linked section') });
        }
        return h('div', { 'class': 'warn' + (w.level === 'bad' ? ' bad' : ''), role: 'note', 'data-warn': w.code }, [warnIcon(), h('div', null, [h('p', { 'class': 'rmwt' }, [h('b', { text: w.level === 'bad' ? 'Students may be signed up. ' : (w.level === 'info' ? 'Note. ' : 'Check this. ') }), w.text]), btn])]);
      });
      if (ws.length) { kids.push(h('div', { 'class': 'chgwarns' }, ws)); }
      /* reason */
      var chips = REASONS.map(function (r, k) {
        var on = st.reason === r;
        return h('button', { type: 'button', 'class': 'chip' + (on ? ' on' : ''), 'aria-pressed': String(on), 'data-key': id + '-reason-' + k, onclick: function () { st.reason = r; paint(id + '-reason-' + k); if (r === OTHER) { var o = document.getElementById(id + '-other'); if (o) { o.focus(); } } } }, [chk(), r]);
      });
      kids.push(h('div', { 'class': 'rmreason', role: 'group', 'aria-labelledby': id + '-rl' }, [h('span', { 'class': 'lbl', id: id + '-rl', text: 'Reason, asked once for ' + c.course }), h('div', { 'class': 'opts' }, chips)]));
      if (st.reason === OTHER) {
        var other = h('input', { type: 'text', id: id + '-other', maxlength: '300', 'aria-describedby': id + '-oh', value: st.other, 'data-key': id + '-other', oninput: function () { st.other = other.value; refresh(); } });
        kids.push(h('div', { 'class': 'fld rmother' }, [h('label', { 'class': 'lbl', 'for': id + '-other', text: 'What is the reason?' }), other, h('p', { 'class': 'hint', id: id + '-oh', text: 'A few words are enough.' })]));
      } else { kids.push(h('p', { 'class': 'blank hint', text: 'Not sure why? Choose Something else.' })); }
      /* acknowledgement */
      var ack = h('input', { type: 'checkbox', id: id + '-ack', 'data-key': id + '-ack', onchange: function () { st.ack = ack.checked; refresh(); } });
      ack.checked = !!st.ack;
      kids.push(h('p', { 'class': 'rmack' }, [h('label', null, [ack, h('span', { text: ACK_TEXT })])]));
      var need = h('p', { 'class': 'hint rmneed', id: id + '-need', role: 'status', 'aria-live': 'polite' });
      kids.push(need);
      return { root: h('fieldset', { 'class': 'rmc', 'aria-labelledby': id + '-h' }, kids), need: need, course: c.course };
    }
    /* repaint the form from the plan; focus goes back to the control that was used (by its data-key) */
    function paint(focusKey) {
      if (!P) { return; }
      var term = Data.term(State.term), pl = plan(), had = focusKey || (document.activeElement && P.root.contains(document.activeElement) ? document.activeElement.getAttribute('data-key') : null);
      P.pl = pl; P.sig = sigOf(pl);
      Util.clear(P.body); P.blocks = [];
      pl.courses.forEach(function (c, i) { var b = courseBlock(c, i, term); P.blocks.push(b); P.body.appendChild(b.root); });
      P.sum.textContent = pl.courses.length ? 'Removing ' + Util.plural(pl.sectionCount, 'section') + (pl.courses.length > 1 ? ' from ' + Util.plural(pl.courses.length, 'course') : ' of ' + pl.courses[0].course) + '. Nothing is removed until you add it to the cart.' : 'Nothing is ticked.';
      refresh();
      if (had) { var el = P.root.querySelector('[data-key="' + had + '"]'); if (el) { el.focus({ preventScroll: true }); } }
    }
    /* repaint what depends on the reason, the box and the caps (typing never rebuilds the form) */
    function refresh() {
      if (!P) { return; }
      var pl = plan(), term = Data.term(State.term);
      P.pl = pl;
      P.blocks.forEach(function (b) {
        var c = pl.courses.filter(function (x) { return x.course === b.course; })[0];
        b.need.textContent = !c || !c.errors.length ? '' : 'Still needed for ' + c.course + ': ' + c.errors.map(function (e) { return e.text; }).join(' ');
        b.need.className = 'hint rmneed' + (R.tried && c && c.errors.length ? ' bad' : '');
      });
      Util.clear(P.warns);
      if (pl.errors.length) { P.warns.appendChild(h('div', { 'class': 'warn bad', role: 'note' }, [warnIcon(), h('span', null, [h('b', { text: 'This cannot be added yet. ' }), h('ul', null, pl.errors.map(function (e) { return h('li', { text: e.text }); }))])])); }
      P.apply.disabled = !pl.ready;
      P.status.className = 'hint chgstatus';
      var lines = pl.cartLines.length;
      P.status.textContent = pl.ready ? 'This adds ' + Util.plural(lines, 'line') + ' to your cart (' + Util.plural(pl.sectionCount, 'section') + '). Your cart will have ' + pl.lineCount + ' of ' + Cork.limits.MAX_LINES + ' lines. Nothing is sent until you check out.' :
        (pl.errors.length ? pl.errors[0].text : 'Pick a reason and tick the box for each course, then add the removal to your cart.');
    }
    function build() {
      var p = { blocks: [], pl: null };
      p.h2 = h('h2', { id: 'rm-title', tabindex: '-1', text: 'Remove from term' });
      p.back = UI.btn({ icon: 'back', text: 'Back to the sections', onclick: function () { close(true); } });
      p.back.setAttribute('data-act', 'closePanel');
      p.hint = h('p', { 'class': 'muted chghint', text: 'Check what comes off the schedule. Choose how much of each course goes, say why, and confirm. Nothing is sent until you check out.' });
      p.sum = h('p', { 'class': 'sumline', role: 'status' });
      p.body = h('div', { 'class': 'rmbody' });
      p.warns = h('div', { 'class': 'chgwarns' });
      p.apply = h('button', { type: 'button', 'class': 'btn danger primary big', 'data-act': 'applyRemove', 'aria-describedby': 'rm-status', onclick: apply }, [UI.icon('x', 20), 'Add removal to cart']);
      p.keep = h('button', { type: 'button', 'class': 'btn big', 'data-act': 'cancelRemove', onclick: cancel, text: 'Keep them' });
      p.status = h('p', { 'class': 'hint chgstatus', id: 'rm-status', role: 'status', 'aria-live': 'polite' });
      p.root = h('section', { 'class': 'card pinned opening chg rmp', id: 'rm', 'aria-labelledby': 'rm-title' }, [p.h2, p.back, p.hint, p.sum, p.body, p.warns, h('div', { 'class': 'chgfoot' }, [p.apply, p.keep]), p.status]);
      return p;
    }
    function addParts(parts, course, i) {
      var have = Search.ticks(), add = parts.map(nbrOf).filter(function (n) { return have.indexOf(n) < 0; });
      R.quiet = true;
      add.forEach(function (n) { Search.tick(n, true); });
      R.quiet = false;
      paint('c' + i);
      say('Added ' + Util.plural(add.length, 'linked section') + ' of ' + course + ' to the removal.');
    }
    function open() {
      var slot = Search.slot('panel'), actions = Search.slot('actions');
      if (!slot || !Search.canTick()) { return false; }
      if (!ticked().length) { say('Tick at least one section first.'); return false; }
      if (Edit.state().open) { Edit.close(false); }
      if (Add.state().open) { Add.close(false); }
      R.open = true; R.tried = false;
      Object.keys(R.by).forEach(function (k) { R.by[k].ack = false; });
      Util.clear(slot); P = build(); slot.appendChild(P.root);
      if (actions) { actions.hidden = true; }
      paint();
      P.h2.focus({ preventScroll: true }); P.root.scrollIntoView({ block: 'start' });
      say('Remove from term. ' + P.sum.textContent);
      return true;
    }
    function close(refocus) {
      var slot = Search.slot('panel'), actions = Search.slot('actions');
      R.open = false; P = null;
      if (slot) { Util.clear(slot); }
      if (actions) { actions.hidden = false; }
      if (refocus) { var b = document.querySelector('[data-act="reviewRemove"]'); if (b) { b.focus(); } }
    }
    function cancel() { close(true); say('Nothing was added to your cart.'); }
    function apply() {
      if (!P) { return; }
      var pl = plan(), term = State.term;
      if (P.sig !== sigOf(pl)) { restale(); return; }
      if (!pl.ready) { R.tried = true; refresh(); say(pl.errors.length ? pl.errors[0].text : 'Pick a reason and tick the box for each course first.'); var bad = P.root.querySelector('.rmneed.bad'); if (bad) { bad.scrollIntoView({ block: 'center' }); } return; }
      var names = pl.courses.map(function (c) { return c.course; }), label = 'Removed ' + Util.plural(pl.sectionCount, 'section') + ' of ' + names.join(', ');
      /* the narrower lines this removal swallows leave the cart in the same step, so one Undo brings back exactly what was there before */
      R.applying = true;
      var res;
      try { res = Cart.addMany(pl.cartLines, { label: label, drop: pl.drops, term: term }); } finally { R.applying = false; }
      if (!res.ok) { X_hint(res.message); say(res.message); return; }
      var gone = {}; pl.courses.forEach(function (c) { c.removed.forEach(function (s) { gone[nbrOf(s)] = 1; }); delete R.by[c.course]; });
      var left = Search.ticks().filter(function (n) { return !gone[n]; });
      close(false);
      Search.setTicks(left);
      say(label + ' added to your cart. Undo is in the cart bar.');
      var bar = document.querySelector('#sp-cartbar .cartbar'); if (bar) { bar.focus(); }
    }
    /* the cart changed under an open review (another tab, or Undo): show what it now does, and ask for the confirmation again */
    function restale() {
      Object.keys(R.by).forEach(function (k) { R.by[k].ack = false; });
      paint();
      var msg = 'Your cart changed, so this review was updated. Look at what comes off now, then confirm again.';
      if (P) { P.status.textContent = msg; P.status.className = 'hint chgstatus bad'; }
      say(msg);
    }
    function X_hint(msg) { if (P) { P.status.textContent = msg; P.status.className = 'hint chgstatus bad'; } }

    function wire() {
      if (wired) { return; }
      wired = true;
      Bus.on('ticks', function () {
        if (!R.open || !P || R.quiet) { return; }
        if (!Search.ticks().length) { close(false); say('No sections are ticked, so the removal review closed.'); } else { paint(); }
      });
      Bus.on('cart', function () {
        if (!R.open || !P || R.applying) { return; }
        if (P.sig !== sigOf(plan())) { restale(); } else { refresh(); }
      });
      Bus.on('mode', function () { if (R.open) { close(false); } });
      Bus.on('term', function () { R = fresh(); P = null; });
    }
    wire();
    hooks.reviewRemove = function () { open(); };
    var prevStep3 = hooks.step3;
    hooks.step3 = function (api) {
      if (api.mode !== 'remove') { return prevStep3 ? prevStep3(api) : false; }
      if (!api.canRequest || !api.ticks.length) { return false; }
      open();
      return true;
    };
    var prevBar = hooks.cartBar;
    hooks.cartBar = function (slot, api) { R.open = false; P = null; if (prevBar) { prevBar(slot, api); } };

    return { open: open, close: close, apply: apply, cancel: cancel, state: function () { return JSON.parse(JSON.stringify(R)); },
      pure: { isCancelled: isCancelled, liveOf: liveOf, scopeOptions: scopeOptions, specOf: specOf, compose: compose, warningsFor: warningsFor, planRemove: planRemove, prefill: prefill, cartLine: cartLine, REASONS: REASONS, ACK_TEXT: ACK_TEXT } };
  })();


  /* ======================================================================= 11g  CHECKOUT */
  /* #/checkout. Three steps, as in the mock-up: 1 Review (the cart grouped by course, a note and a Take out button on every line, warnings, and the true errors that
   * stop Send), 2 Sign in (the sender's name, remembered on this device, and what the IU sign-in does: it happens when Send is pressed, so there is no account
   * chooser here), 3 Send (message, time sensitive with its reason, the confirm tick, Send). Send hands the list to Transport.send; with no web-app address it offers
   * the email fallback. After a send the cart is marked sent: it stays on this page, read-only, under a receipt, and only "Start a new cart" clears it.
   * Warnings explain and never block; only a true error (a class that is gone, a time or cap out of range, an instructor not on the list, a missing reason, a limit,
   * a missing name, a time-sensitive tick with no reason) keeps Send off.
   * What is sent is exactly what was reviewed: leaving Review freezes the cart as a snapshot (Cart.snapshot), the confirm tick is bound to its lines, and the POST, the receipt,
   * Copy, Download and the email are all built from that snapshot. Any change to the stored cart afterwards (another tab included) clears the tick and returns to Review with a
   * notice, and Transport.send looks once more right before the form goes. */
  var Checkout = (function () {
    var NAME_KEY = 'cork2.name', sp = Search.pure, X = Edit.util, ED = Edit.pure;
    var TAG = { edit: 'Edit', add: 'Add a section', remove: 'Remove', offer: 'Offer a course' };
    var STEPS = [['Review', 1], ['Sign in', 2], ['Send', 3]];
    function say(msg) { UI.announce(msg); }
    function fresh() { return { step: 1, snap: null, confirmedRev: '', notice: '', dirty: false, prep: null, prepFor: '', blocked: null, busy: false, status: '', statusBad: false, undo: '', own: false, fb: null, fbFor: '', again: null, againFor: '', draft: null, startedNew: false }; }
    var S = fresh(), V = null, subscribed = false;
    /* request ids of sends whose 400 ms "it went" callback has not run yet: their receipt cannot be closed until it has (a closed receipt must never be relabelled "nothing was sent") */
    var flying = {};

    /* ---------------------------------------------------------------- the person's name: this device first, then the name picked under "Only my sections" */
    function getName() { return Util.store.get(NAME_KEY) || Search.me() || ''; }
    function setName(n) { n = Transport.cleanName(n); if (n) { Util.store.set(NAME_KEY, n); } else { Util.store.del(NAME_KEY); } }

    /* ---------------------------------------------------------------- pure helpers */
    function shortSid(sid) { return String(sid || '').slice(0, 8); }
    function fmtStamp(iso) {
      var d = new Date(iso);
      if (isNaN(d.getTime())) { return String(iso || ''); }
      var hr = d.getHours();
      return MONTHS[d.getMonth()] + ' ' + d.getDate() + ', ' + d.getFullYear() + ', ' + ((hr % 12) || 12) + ':' + Util.pad2(d.getMinutes()) + ' ' + (hr >= 12 ? 'PM' : 'AM');
    }
    /* what a line is called: "BIOL-K 322 LEC 0001 (class 10231) · Cell Biology" */
    function lineName(it) {
      var d = Cart.describe(it), t = it.title ? ' · ' + it.title : '';
      if (it.kind === 'edit' || (it.kind === 'remove' && !it.targets)) {
        var c = it.class_nbr ? Data.classOf(it.term, it.class_nbr) : null;
        return it.course + (c && c.component ? ' ' + c.component : '') + (it.section ? ' ' + it.section : '') + (it.class_nbr ? ' (class ' + it.class_nbr + ')' : '') + t;
      }
      if (it.kind === 'remove') { return it.course + (d.sub ? ' (' + d.sub + ')' : '') + t; }
      if (it.kind === 'add') { return it.course + ', a new section' + t; }
      return it.course + t;
    }
    /* the numbers under "What this changes" */
    function summaryRows(items, meta) {
      var n = { edit: 0, remove: 0, add: 0, offer: 0 }, notes = 0, courses = {};
      items.forEach(function (it) {
        n[it.kind] += it.kind === 'remove' && it.targets ? it.targets.length : 1;
        if (it.note) { notes += 1; }
        if (it.course) { courses[it.course] = 1; }
      });
      var rows = [['Courses affected', Object.keys(courses).length], ['Sections edited', n.edit], ['Sections removed', n.remove], ['Sections added', n.add]];
      if (n.offer) { rows.push(['Courses offered', n.offer]); }
      rows.push(['Notes for BigBoard', notes], ['Time sensitive', meta && meta.urgent ? 'Yes: ' + (meta.why || 'no reason given yet') : 'No']);
      return rows;
    }
    function knownRoom(label) { return !!X.roomInfo(label); }
    function catalogRange(course) {
      var cat = Data.catalog(), i;
      for (i = 0; i < cat.length; i++) { if (cat[i].course === course && cat[i].credits) { return X.creditsOf(cat[i].credits); } }
      return null;
    }
    /* Every check made against the real data before Send: {errors: [{id, text}], warns: [{id, text}]}. id is a cart line id, or '' for the cart as a whole.
     * Errors keep Send off; warnings explain. termObj is the loaded term (it may be null for a view-only or unloaded term: the data checks are then skipped). */
    function validate(termObj, code, items) {
      var errors = [], warns = [], info = Data.termInfo(code), label = info ? info.label : code, seen = {};
      function err(id, text) { errors.push({ id: id, text: text }); }
      function warn(id, text) { var k = id + '|' + text; if (!seen[k]) { seen[k] = 1; warns.push({ id: id, text: text }); } }
      if (!items.length) { err('', 'The cart is empty.'); return { errors: errors, warns: warns }; }
      if (!Data.isOpen(code)) { err('', label + ' is view-only, so this cart cannot be sent. Pick a term that is open for requests.'); }
      Cart.checkWire(Cart.wire(code).items).problems.forEach(function (p) { err('', p.message); });
      /* a course whose request holds more than one ticket takes: shown on that course's group, and Send stays off */
      Cart.holdsFor(items).forEach(function (hd) { errors.push({ id: 'hold', hold: true, course: hd.course, count: hd.count, max: hd.max, ids: hd.ids, text: hd.text }); });
      Cart.review(code).forEach(function (r) { r.problems.forEach(function (p) { err(r.id, p); }); });
      var rmBy = {};
      items.forEach(function (it) {
        var f = it.fields || {}, c = termObj && it.class_nbr ? termObj.byNbr[String(it.class_nbr)] : null, cur = c ? X.current(c) : null;
        if (termObj && (it.kind === 'edit' || it.kind === 'remove')) {
          (it.targets || [{ class_nbr: it.class_nbr }]).forEach(function (t) {
            if (t.class_nbr && !termObj.byNbr[String(t.class_nbr)]) { err(it.id, 'Class ' + t.class_nbr + ' is not on the ' + label + ' schedule. Take this line out.'); }
          });
        }
        if (it.kind === 'edit' || it.kind === 'add' || it.kind === 'offer') {
          var sMin = f.start_time !== undefined ? X.readTime(f.start_time) : null, eMin = f.end_time !== undefined ? X.readTime(f.end_time) : null, tb;
          if (f.start_time !== undefined) { tb = X.timeBox(String(f.start_time), 'start', null); if (!tb.ok) { err(it.id, 'Start time: ' + tb.text); } }
          if (f.end_time !== undefined) {
            tb = X.timeBox(String(f.end_time), 'stop', sMin !== null ? sMin : (cur ? cur.start : null));
            if (!tb.ok) { err(it.id, 'Stop time: ' + tb.text); }
          } else if (sMin !== null && cur && cur.end !== null && cur.end <= sMin) { err(it.id, 'Stop time: the stop time on file (' + Util.fmtTime(cur.end) + ') is not after the new start time.'); }
          if (f.cap !== undefined) {
            var cc = X.capCheck(String(f.cap));
            if (cc.bad) { err(it.id, 'Enrollment cap: ' + cc.text); }
            else if (cc.n !== undefined && it.kind === 'edit' && cur && cur.enrolled !== null && cc.n < cur.enrolled) {
              warn(it.id, 'The new cap (' + cc.n + ') is below the ' + cur.enrolled + ' students enrolled now. BigBoard will check with you before anything changes.');
            }
          }
          if (f.instructor !== undefined && f.instructor_action === 'Remove') {
            /* a name taken off comes from the section itself, so it need not be on the faculty list, but it must still be listed there, with another instructor staying */
            if (cur && !cur.names.some(function (nm) { return Util.norm(nm) === Util.norm(f.instructor); })) { err(it.id, f.instructor + ' is not listed on this section now. Take this line out.'); }
            else if (cur && cur.names.length < 2) { err(it.id, 'This section has only one instructor, so no one can be taken off. Use Replace, or take this line out.'); }
          } else if (f.instructor !== undefined && Data.instructors().indexOf(f.instructor) < 0) { err(it.id, f.instructor + ' is not on the BigBoard faculty list. Pick a name from the list.'); }
          if (f.room !== undefined && f.room !== '' && !knownRoom(f.room)) { warn(it.id, 'Room ' + f.room + ' is not on the room list. It goes to BigBoard as a request, and the registrar confirms rooms.'); }
          if (f.credits !== undefined) {
            var cr = X.creditsOf(f.credits), mc = it.model ? Data.classOf(it.model.t || code, it.model.n) : null;
            var range = it.kind === 'offer' ? catalogRange(it.course) : (c ? X.creditRange(c) : (mc ? X.creditRange(mc) : null));
            if (!cr) { err(it.id, 'Credit hours: use a number such as 3, or a range such as 1 to 3.'); }
            else if (range && (cr.min < range.min || cr.max > range.max)) { err(it.id, it.course + ' is listed for ' + X.rangeText(range) + '. Pick credit hours inside that range.'); }
          }
        }
        if (it.kind === 'offer' && termObj && (termObj.byCourse[it.course] || []).length) {
          warn(it.id, it.course + ' is already on the ' + label + ' schedule (' + Util.plural(termObj.byCourse[it.course].length, 'section') + '). Use Add a section to add another one, or take this line out.');
        }
        if (it.kind === 'add' && it.model && termObj) {
          var model = Data.classOf(it.model.t || code, it.model.n);
          if (model) {
            var eff = ED.effective(model, null);
            if (f.days !== undefined) { eff.days = f.days === NO_MEET ? '' : f.days; }
            if (f.start_time !== undefined) { eff.s = X.readTime(f.start_time); }
            if (f.end_time !== undefined) { eff.e = X.readTime(f.end_time); }
            if (f.room !== undefined) { eff.room = f.room; }
            if (f.instructor !== undefined) { eff.names = [f.instructor]; }
            var hits = Add.pure.clashesWith(model, termObj, eff);
            if (hits.length) { warn(it.id, Add.pure.collisionText(hits)); }
          }
        }
        if (it.kind === 'remove' && termObj) {
          var g = rmBy[it.course] = rmBy[it.course] || { first: it.id, classes: [], have: {} };
          (it.targets || [{ class_nbr: it.class_nbr }]).forEach(function (t) {
            var cl = termObj.byNbr[String(t.class_nbr)];
            if (cl && !g.have[t.class_nbr]) { g.have[t.class_nbr] = 1; g.classes.push(cl); }
          });
        }
      });
      Object.keys(rmBy).forEach(function (course) {
        var g = rmBy[course], enr = 0, secs = 0;
        g.classes.forEach(function (cl) { if (typeof cl.enrolled === 'number' && cl.enrolled > 0) { enr += cl.enrolled; secs += 1; } });
        if (secs) { warn(g.first, 'Students are enrolled: ' + Util.plural(enr, 'seat') + ' filled across ' + Util.plural(secs, 'section') + ' being removed from ' + course + '. BigBoard will check with you before anything is cancelled.'); }
        Remove.pure.warningsFor(termObj, course, g.classes, items).forEach(function (w) { if (w.code !== 'enrolled') { warn(g.first, w.text); } });
      });
      if (termObj) {
        /* a room or instructor used twice at once belongs on the line that caused it: an edited class (by class number) or an added section (new:<id>) */
        var owner = {};
        items.forEach(function (it) { if (it.kind === 'edit' && it.class_nbr) { owner[String(it.class_nbr)] = it.id; } else if (it.kind === 'add' || it.kind === 'offer') { owner['new:' + it.id] = it.id; } });
        ED.clashes(termObj, items).forEach(function (x) { warn(owner[x.a] || owner[x.b] || '', x.text); });
      }
      return { errors: errors, warns: warns };
    }

    /* ---------------------------------------------------------------- view state */
    function termObj() { return Data.term(State.term); }
    function meta() { return Cart.meta(State.term); }
    function items() { return Cart.items(State.term); }
    /* The list the person reviewed. From the Sign in step on, every page, check and artifact (the POST, the receipt, Copy, Download, the email) reads this frozen snapshot, never the stored
     * cart. The confirmation is bound to the snapshot's lines (itemsRev): ANY change to the stored cart (rev: lines, message, request id), from this tab or another, makes the snapshot
     * stale, and a stale snapshot drops the confirmation and sends the person back to Review (listChanged). Their own message edits on the Send step re-take the snapshot and keep it. */
    var LIST_CHANGED = 'It changed after you checked it (for example in another tab), so your confirmation was cleared and nothing was sent. Read the changes again, then continue.';
    function snapItems() { return S.snap ? S.snap.items : items(); }
    function snapMeta() { return S.snap ? S.snap.meta : meta(); }
    function snapCurrent() { return !!S.snap && Cart.same(S.snap); }
    function confirmedNow() { return !!S.snap && S.confirmedRev === S.snap.itemsRev && snapCurrent(); }
    /* the snapshot to build the sent artifacts from: the reviewed one, or (for a cart that is already sent, which cannot change) the sent cart itself */
    function activeSnap() {
      var sent = !!Cart.sent(State.term), att = sent ? null : Cart.attempt(State.term);
      if (att) { return att.snap; }                         /* a send was dispatched: its own reviewed list, whatever the live cart is now */
      if (S.snap && (!sent || Cart.same(S.snap))) { return S.snap; }
      if (sent) { S.snap = Cart.snapshot(State.term); return S.snap; }
      return null;
    }
    /* the stored cart is no longer the list that was reviewed: drop the snapshot, the confirmation and everything built from them, and go back to Review with a notice */
    function listChanged() {
      S.snap = null; S.confirmedRev = ''; S.prep = null; S.prepFor = ''; S.fb = null; S.fbFor = ''; S.blocked = null; S.busy = false;
      S.step = 1; S.status = ''; S.statusBad = false; S.notice = LIST_CHANGED;
    }
    function changedNow() { listChanged(); paintMain(true); say('The list changed. ' + LIST_CHANGED); }
    /* what keeps Send off, as short sentences (the details are on the Review step) */
    function blockers() {
      var out = [], v = validate(termObj(), State.term, snapItems()), m = snapMeta();
      if (v.errors.length) { out.push({ key: 'review', text: Util.plural(v.errors.length, 'thing') + ' to fix on step 1 before this can go.' }); }
      var np = Transport.nameProblem(getName());
      if (np) { out.push({ key: 'name', text: np + ' (step 2)' }); }
      if (m.urgent && !String(S.draft && S.draft.why !== undefined ? S.draft.why : m.why).trim()) { out.push({ key: 'why', text: 'Say why this is time sensitive, or untick the box.' }); }
      if (!confirmedNow()) { out.push({ key: 'confirm', text: 'Tick the box to say you have checked these changes.' }); }
      return { list: out, validation: v };
    }
    function draftWhy() { var m = snapMeta(); return S.draft && S.draft.why !== undefined ? S.draft.why : m.why; }

    /* ---------------------------------------------------------------- pieces */
    /* one box for a list of messages: the first three in full, the rest behind "Show N more" (real data can raise a dozen at once) */
    function noteBox(texts, bad) {
      var head = bad ? 'To fix' : 'Worth a look';
      if (texts.length === 1) { return h('div', { 'class': 'warn' + (bad ? ' bad' : ''), role: 'note' }, [UI.icon('warn', 20), h('span', null, [h('b', { text: head + ': ' }), texts[0]])]); }
      var kids = [h('b', { text: head + ' (' + texts.length + '):' }), h('ul', null, texts.slice(0, 3).map(function (t) { return h('li', { text: t }); }))];
      if (texts.length > 3) { kids.push(h('details', null, [h('summary', { text: 'Show ' + (texts.length - 3) + ' more' }), h('ul', null, texts.slice(3).map(function (t) { return h('li', { text: t }); }))])); }
      return h('div', { 'class': 'warn' + (bad ? ' bad' : ''), role: 'note' }, [UI.icon('warn', 20), h('div', null, kids)]);
    }
    function searchHref(it) {
      if (it.kind === 'offer') { return Router.href('offer'); }
      return Router.href('search', {}, { mode: it.kind, q: it.kind === 'add' && it.model ? it.model.n : (it.class_nbr || it.course) });
    }
    function renderLine(it, o) {
      var d = Cart.describe(it), nid = 'co-n-' + it.id, name = lineName(it), mine = o.probs[it.id] || { errors: [], warns: [] };
      var diff = d.lines.length ? h('div', { 'class': 'co-diff' }, d.lines.map(function (l) { return [h('b', { text: l.label }), h('span', { text: l.old ? l.old + ' to ' + l['new'] : l['new'] })]; })) : null;
      var kids = [h('span', { 'class': 'co-kd', text: TAG[it.kind] }), h('div', { 'class': 'co-name', text: name })];
      if (d.modeled) { kids.push(h('p', { 'class': 'co-model', text: d.modeled })); }
      kids.push(diff);
      if (mine.errors.length) { kids.push(noteBox(mine.errors.map(function (e) { return e.text; }), true)); }
      if (mine.warns.length) { kids.push(noteBox(mine.warns.map(function (w) { return w.text; }), false)); }
      if (o.ro) {
        if (it.note) { kids.push(h('p', { 'class': 'co-ronote' }, [h('b', { text: 'Note for BigBoard: ' }), it.note])); }
      } else {
        kids.push(h('label', { 'class': 'lbl', 'for': nid, text: 'Note for BigBoard (optional)' }));
        var inp = h('input', { 'class': 'co-note', id: nid, type: 'text', value: it.note || '', maxlength: '300', placeholder: 'For example: needs a room with a projector', autocomplete: 'off' });
        inp.addEventListener('change', function () { commitNote(it.id, inp.value); });
        kids.push(inp);
        kids.push(h('p', { 'class': 'co-edit' }, [h('a', { 'class': 'linkbtn', href: searchHref(it), text: it.kind === 'offer' ? 'Offer another course' : 'Edit this change on the search page' })]));
      }
      var body = h('div', { 'class': 'co-body' }, kids);
      var x = o.ro ? null : h('button', { type: 'button', 'class': 'co-x', 'aria-label': 'Take ' + name + ' out of the cart', 'data-key': 'x-' + it.id, onclick: function () { takeOut(it, name); } }, [UI.icon('x', 18)]);
      return h('div', { 'class': 'co-rev r-' + it.kind, 'data-line': it.id }, [body, x]);
    }
    function renderGroups(ro, probs, its) {
      var groups = its ? Cart.groupsOf(its) : Cart.groups(State.term);
      return groups.map(function (g, i) {
        var gid = 'co-g' + i, hold = ((probs.hold && probs.hold.errors) || []).filter(function (e) { return e.ids.some(function (id) { return g.items.some(function (it) { return it.id === id; }); }); })[0];
        return h('section', { 'class': 'co-grp' + (hold ? ' over' : ''), 'aria-labelledby': gid }, [
          h('h3', { id: gid, 'class': 'co-grph' }, [h('span', { 'class': 'gc', text: g.course }), g.title ? h('span', { 'class': 'gt', text: g.title }) : null, h('span', { 'class': 'cnt', text: Util.plural(g.items.length, 'change') })]),
          hold ? h('div', { 'class': 'warn bad co-hold', role: 'alert', 'data-hold': g.course }, [UI.icon('warn', 20), h('span', null, [h('b', { text: hold.text }), ' ' + g.course + ' would make ' + hold.count + ' items, and one request holds at most ' + hold.max + '. Take some of these changes out, send this request, then add the rest in a new one.'])]) : null,
          g.items.map(function (it) { return renderLine(it, { ro: ro, probs: probs }); })
        ]);
      });
    }
    function problemMap(v) {
      var by = {};
      v.errors.forEach(function (e) { (by[e.id] = by[e.id] || { errors: [], warns: [] }).errors.push(e); });
      v.warns.forEach(function (w) { (by[w.id] = by[w.id] || { errors: [], warns: [] }).warns.push(w); });
      return by;
    }
    function table(rows) {
      return h('table', { 'class': 'co-t' }, [h('tbody', null, rows.map(function (r) { return h('tr', null, [h('th', { scope: 'row', text: r[0] }), h('td', { text: String(r[1]) })]); }))]);
    }
    function keep(label, key) { return UI.btn({ text: label, onclick: function () { go(key); } }); }

    /* ---------------------------------------------------------------- step 1: review */
    function buildReview() {
      var its = items(), m = meta(), v = validate(termObj(), State.term, its), probs = problemMap(v), kids = [h('span', { 'class': 'tape', 'aria-hidden': 'true' })];
      kids.push(h('h2', { id: 'co-h', tabindex: '-1', text: 'Step 1. Review your changes' }));
      kids.push(h('p', { 'class': 'muted', text: 'Add a short note to any line if BigBoard needs context. Take out anything that is not ready.' }));
      if (S.notice) { kids.push(h('div', { 'class': 'warn co-changed', role: 'note' }, [UI.icon('warn', 20), h('span', null, [h('b', { text: 'The list changed. ' }), S.notice])])); }
      var hits = Cart.alreadySent(State.term, its), hit = {}, sids = [], went;
      hits.forEach(function (x) { hit[x.id] = 1; if (sids.indexOf(x.sid) < 0) { sids.push(x.sid); } });
      went = its.filter(function (it) { return hit[it.id]; });
      if (went.length) {
        var them = went.length === 1 ? 'it' : 'them';
        kids.push(h('div', { 'class': 'warn co-already', role: 'note' }, [UI.icon('warn', 20), h('div', null, [h('b', { text: Util.plural(went.length, 'change') + ' below already went to BigBoard (request id' + (sids.length > 1 ? 's ' : ' ') + sids.map(shortSid).join(', ') + '). ' }),
          'Take ' + them + ' out before you send, or BigBoard gets ' + them + ' twice.', h('ul', null, went.map(function (it) { return h('li', { text: lineName(it) }); }))])]));
      }
      if (S.undo && Cart.canUndo(State.term)) {
        kids.push(h('p', { 'class': 'co-undo', role: 'status' }, [S.undo + ' ', UI.btn({ text: 'Undo', icon: 'undo', cls: 'sm', onclick: undoLast })]));
      }
      var general = probs[''];
      if (general && (general.errors.length || general.warns.length)) {
        var box = h('div', { 'class': 'co-gen' });
        if (general.errors.length) { box.appendChild(noteBox(general.errors.map(function (e) { return e.text; }), true)); }
        if (general.warns.length) { box.appendChild(noteBox(general.warns.map(function (w) { return w.text; }), false)); }
        kids.push(box);
      }
      kids.push(renderGroups(false, probs));
      kids.push(h('h3', { 'class': 'co-sumh', text: 'What this changes' }));
      V.sum = h('div', { 'class': 'co-sum' }, [table(summaryRows(its, m))]);
      kids.push(V.sum);
      kids.push(h('p', { 'class': 'hint', text: 'BigBoard checks for conflicts after you send, so there is no separate check here. Rooms are requests, and the registrar confirms them.' }));
      var next = UI.btn({ text: 'Continue to sign in', cls: 'primary big', onclick: function () { go(2); } });
      kids.push(h('div', { 'class': 'co-actions' }, [next, UI.link({ href: Router.href('search', {}, { mode: State.mode }), text: 'Add more', cls: 'big' })]));
      return UI.note({ cls: 'co-card opening' }, kids);
    }

    /* ---------------------------------------------------------------- step 2: your name, then sign in */
    function buildSignIn() {
      var kids = [h('span', { 'class': 'tape', 'aria-hidden': 'true' })], picked = Util.store.get(NAME_KEY) ? '' : Search.me();
      kids.push(h('h2', { id: 'co-h', tabindex: '-1', text: 'Step 2. Your name, then sign in with your IU account' }));
      kids.push(h('label', { 'class': 'lbl', 'for': 'co-name', text: 'Your full name' }));
      var nm = h('input', { id: 'co-name', 'class': 'co-field', type: 'text', value: getName(), autocomplete: 'name', maxlength: '200', 'aria-describedby': 'co-name-h', placeholder: 'First and last name' });
      var hint = h('p', { 'class': 'hint', id: 'co-name-h', role: 'status' });
      function paintHint(final) {
        var bad = Transport.nameProblem(nm.value);
        nm.setAttribute('aria-invalid', bad && (final || nm.value) ? 'true' : 'false');
        hint.className = 'hint' + (bad && final ? ' bad' : '');
        hint.textContent = bad && final ? bad : (picked && nm.value === picked ? 'Filled in from the name you picked under Only my sections. Change it if it is not right. ' : '') + 'BigBoard uses it to know whose list this is. It is kept on this device, not on a server.';
      }
      nm.addEventListener('input', function () { setName(nm.value); paintHint(false); });
      nm.addEventListener('change', function () { setName(nm.value); paintHint(true); });
      kids.push(nm, hint);
      var ok = Transport.url();
      if (ok) {
        kids.push(h('div', { 'class': 'card co-signin' }, [h('h3', { text: 'How the sign-in works' }),
          h('p', { text: 'Only people with an IU Google account can send changes. You sign in when you choose Send in the next step: a new tab opens on Google, and if you are not signed in already, Google asks for your IU account there.' }),
          h('p', { text: 'BigBoard learns who you are from that sign-in, so there is nothing to type or choose here. CorkBoard never sees your password.' })]));
      } else {
        kids.push(h('div', { 'class': 'card co-signin' }, [h('h3', { text: 'Sending by email for now' }),
          h('p', { text: Transport.urlRejected() ? 'The send address on this board is not one CorkBoard accepts, so it cannot send from this page.' : 'Sending from this page is not switched on yet.' }),
          h('p', { text: 'In the next step you will email your list to BigBoard. Send it from your IU email address (ending in @iu.edu): BigBoard only accepts lists from IU accounts.' })]));
      }
      kids.push(h('div', { 'class': 'co-actions' }, [UI.btn({ text: 'Back', cls: 'big', onclick: function () { go(1); } }), UI.btn({ text: 'Continue to send', cls: 'primary big', onclick: function () {
        var bad = Transport.nameProblem(nm.value);
        if (bad) { paintHint(true); nm.focus(); say(bad); return; }
        setName(nm.value); go(3);
      } })]));
      paintHint(false);
      return UI.note({ cls: 'co-card opening' }, kids);
    }

    /* ---------------------------------------------------------------- step 3: send */
    function plainCopy(text, done) {
      var ta = h('textarea', { 'class': 'sr-only', 'aria-hidden': 'true', tabindex: '-1', value: text });
      document.body.appendChild(ta); ta.select();
      var ok = false;
      try { ok = document.execCommand('copy'); } catch (e) { ok = false; }
      document.body.removeChild(ta);
      done(ok);
    }
    function copyText(text) {
      var done = function (ok) { setStatus(ok ? 'Copied your list. Paste it into an email to BigBoard.' : 'Your browser did not allow copying. Use Download instead.', !ok); };
      if (navigator.clipboard && navigator.clipboard.writeText) { navigator.clipboard.writeText(text).then(function () { done(true); }, function () { plainCopy(text, done); }); } else { plainCopy(text, done); }
    }
    function downloadText(text, name) {
      var url = URL.createObjectURL(new Blob([text], { type: 'text/plain;charset=utf-8' })), a = h('a', { href: url, download: name });
      document.body.appendChild(a); a.click(); document.body.removeChild(a);
      window.setTimeout(function () { URL.revokeObjectURL(url); }, 4000);
      setStatus('Downloaded ' + name + '. Attach it to your email if the email is missing details.', false);
    }
    function setStatus(msg, bad) { S.status = msg; S.statusBad = !!bad; if (V && V.status) { V.status.textContent = msg; V.status.className = 'co-status' + (bad ? ' bad' : ''); } say(msg); }
    /* Before anything has been dispatched, the email options carry the same gate as Send: until the list is checked and confirmed (and the name and any reason are in) there is no live mailto
     * link anywhere on the page, Copy and Download are off, and "I have sent my email" cannot move the cart to the emailed receipt. Once a send has been dispatched, or the cart is sent, the
     * way out is for THAT list (built from the attempt's own snapshot, which was checked and confirmed when it went) and is never gated. */
    function emailLocked() { return !Cart.sent(State.term) && !Cart.attempt(State.term) && blockers().list.length > 0; }
    function lockSay() { setStatus('Before you can email this list: ' + blockers().list.map(function (x) { return x.text; }).join(' '), true); }
    function lockEmail(root, on) {
      Array.prototype.forEach.call(root.querySelectorAll('[data-lock]'), function (el) {
        if (el.tagName === 'A') {
          if (on) { el.removeAttribute('href'); el.setAttribute('role', 'link'); el.setAttribute('aria-disabled', 'true'); }
          else { if (el.mailtoUrl) { el.setAttribute('href', el.mailtoUrl); } el.removeAttribute('role'); el.removeAttribute('aria-disabled'); }
        } else { el.disabled = on; }
      });
      Array.prototype.forEach.call(root.querySelectorAll('[data-lockhint]'), function (el) { el.hidden = !on; });
    }
    /* the email fallback panel: Email, Copy, Download, and "I have sent my email" (an explicit click: the page cannot tell whether a mail program sent anything).
     * mode 'first': no web-app address, so this is how the list is sent. 'instead': the send through the web app did not go through, so the same list (same request id) goes by email.
     * 'again': the cart is already marked as emailed. Everything in it is built from the reviewed snapshot (Transport.fallback), so Email, Copy and Download carry one payload and one sid. */
    function fallbackPanel(mode) {
      mode = mode === true ? 'again' : (mode || 'first');
      var again = mode === 'again', sent = !!Cart.sent(State.term), done = sent || !!Cart.attempt(State.term);
      var wrap = h('div', { 'class': 'card co-fb', 'data-mode': mode }), fb = S.fb && S.fbFor === fbKey() ? S.fb : null;
      wrap.appendChild(h('h3', { tabindex: '-1', text: again ? 'Email it again' : (mode === 'instead' ? 'Email it instead' : 'Email your list to BigBoard') }));
      if (mode === 'first') {
        wrap.appendChild(h('p', { text: (Transport.urlRejected() ? 'Sending from this page is not available, because the send address on this board is not one CorkBoard accepts. ' : 'Sending from this page is not switched on yet. ') + 'Email your list instead.' }));
      } else if (mode === 'instead') {
        wrap.appendChild(h('p', { text: 'If the page that opened on Google did not say Received, email this same list to BigBoard instead. Copy and Download hold the whole list, with the same request id as the send.' }));
      }
      var over = Cart.holdsFor(snapItems())[0];
      if (over && !done) {
        wrap.appendChild(h('div', { 'class': 'warn bad co-hold', role: 'alert' }, [UI.icon('warn', 20), h('span', null, [h('b', { text: over.text }), ' ' + over.course + ' would make ' + over.count + ' items, and one request holds at most ' + over.max + '. Go back to step 1, take some changes out, and email the rest first.'])]));
        return wrap;
      }
      wrap.appendChild(h('p', { 'class': 'co-must' }, [h('b', { text: 'Send it from an IU email address (ending in @iu.edu). ' }), 'BigBoard only accepts lists from IU accounts, so an email from another address will not be read as a request.']));
      var row = h('div', { 'class': 'co-actions' });
      if (!fb) { row.appendChild(h('span', { 'class': 'muted', role: 'status', text: 'Preparing your list...' })); }
      else {
        if (fb.mailto) {
          var ma = h('a', { 'class': 'btn primary big', href: fb.mailto, 'data-key': 'mail', 'data-lock': '1', onclick: function (ev) { if (emailLocked()) { ev.preventDefault(); lockSay(); } } }, [UI.icon('mail', 18), 'Email my list to BigBoard']);
          ma.mailtoUrl = fb.mailto;           /* kept on the element, not in the page, so a locked panel has no mailto link anywhere in it */
          row.appendChild(ma);
        }
        var cp = UI.btn({ text: 'Copy my list', cls: 'big', onclick: function () { if (emailLocked()) { lockSay(); return; } copyText(fb.text); } }), dl = UI.btn({ text: 'Download my list', cls: 'big', onclick: function () { if (emailLocked()) { lockSay(); return; } downloadText(fb.text, fb.filename); } });
        cp.setAttribute('data-lock', '1'); dl.setAttribute('data-lock', '1');
        row.appendChild(cp); row.appendChild(dl);
      }
      wrap.appendChild(row);
      if (fb && !fb.mailto) { wrap.appendChild(h('p', { 'class': 'hint', text: 'BigBoard\'s email address is not set on this board, so copy or download your list and email it to the BigBoard address you were given.' })); }
      if (fb && fb.mailto && !fb.includesData) { wrap.appendChild(h('p', { 'class': 'hint', text: 'Your list is long, so the email holds only the readable part. Download the file and attach it to the email.' })); }
      if (fb && !fb.packed) { wrap.appendChild(h('p', { 'class': 'hint bad', text: 'This browser cannot pack your list for BigBoard. Try a current Chrome, Edge, Firefox or Safari.' })); }
      if (!again && !done) {
        wrap.appendChild(h('p', { 'class': 'hint', text: 'This page cannot tell whether an email was sent. When you have sent it, say so here and the cart will be kept as sent.' }));
        var mk = UI.btn({ text: 'I have sent my email', cls: 'big', onclick: function () { if (emailLocked()) { lockSay(); return; } markSent('email', activeSnap()); } });
        mk.setAttribute('data-lock', '1');
        wrap.appendChild(mk);
      }
      if (!done) { wrap.appendChild(h('p', { 'class': 'hint co-lockhint', 'data-lockhint': '1', hidden: true, text: 'The email options turn on once the checks above are done and you have ticked the box to say you checked these changes.' })); }
      lockEmail(wrap, emailLocked());
      return wrap;
    }
    /* "Didn't go through? Email it instead": always reachable on a live Send step and on a web receipt, because this page cannot see whether the new tab's send landed.
     * When the mailto carries the whole list (readable list + data line, same sid) it is a plain link. When it cannot (no BigBoard address, a list too long for a link, so the mailto
     * only asks for an attachment) a link alone would leave the person with nothing to attach, so the same words open the full fallback panel: Email, Copy and Download, all built from
     * the same snapshot and request id as the send. */
    function didntGo() {
      var slot = h('p', { 'class': 'hint co-didnt' });
      function openPanel() {
        var open = V && V.main.querySelector('.co-fb');
        if (!open) { open = fallbackPanel('instead'); slot.parentNode.insertBefore(open, slot.nextSibling); }
        var first = open.querySelector('a[href], button:not(:disabled)');
        if (first) { first.focus(); } else { var hd = open.querySelector('h3'); if (hd) { hd.focus(); } }
      }
      function fill() {
        var fb = S.fb && S.fbFor === fbKey() ? S.fb : null;
        Util.clear(slot);
        /* a plain mailto link only when it carries the whole list and nothing gates the email; a gated one is the button that opens the (locked) panel, so no live mailto exists before the list is confirmed */
        if (fb && fb.mailto && fb.includesData && fb.packed && !emailLocked()) { slot.appendChild(h('a', { 'class': 'linkbtn', href: fb.mailto, 'data-key': 'didnt', text: "Didn't go through? Email it instead" })); }
        else { slot.appendChild(h('button', { type: 'button', 'class': 'linkbtn', 'data-key': 'didnt', text: "Didn't go through? Email it instead", onclick: openPanel })); }
      }
      fill();
      V.didnt = V.didnt || [];
      V.didnt.push(fill);
      return slot;
    }
    function buildSend() {
      var kids = [h('span', { 'class': 'tape', 'aria-hidden': 'true' })], m = snapMeta(), name = getName(), n = snapItems().length, b = blockers(), live = !!Transport.url();
      kids.push(h('h2', { id: 'co-h', tabindex: '-1', text: 'Step 3. Send to BigBoard' }));
      kids.push(h('p', { 'class': 'muted' }, name ? ['Sending as ', h('b', { text: Transport.cleanName(name) }), ' for ' + (Data.termInfo(State.term) || { label: State.term }).label + '. ', h('button', { type: 'button', 'class': 'linkbtn', onclick: function () { go(2); }, text: 'Change my name' })] : ['Add your name first. ', h('button', { type: 'button', 'class': 'linkbtn', onclick: function () { go(2); }, text: 'Go to step 2' })]));
      kids.push(h('label', { 'class': 'lbl', 'for': 'co-msg', text: 'Message to BigBoard (optional)' }));
      var msg = h('textarea', { id: 'co-msg', 'class': 'co-field', rows: '3', maxlength: '1000', placeholder: 'Anything that applies to the whole request', value: m.msg });
      msg.addEventListener('change', function () { commitMeta({ msg: msg.value }); });
      kids.push(msg);
      var ts = h('input', { type: 'checkbox', id: 'co-ts', checked: m.urgent ? true : null });
      var why = h('textarea', { id: 'co-why', 'class': 'co-field', rows: '2', maxlength: '500', value: draftWhy(), 'aria-describedby': 'co-why-n', placeholder: m.urgent ? 'Which classes, how many students, or what date?' : 'Not needed unless this is time sensitive' });
      var whyNote = h('p', { 'class': 'hint', id: 'co-why-n', role: 'status' });
      var need = h('p', { 'class': 'co-need', id: 'co-need', role: 'status' });
      var sendBtn = UI.btn({ text: 'Send ' + Util.plural(n, 'change') + ' to BigBoard', cls: 'primary big', onclick: doSend });
      var confirm = h('input', { type: 'checkbox', id: 'co-ok', checked: confirmedNow() ? true : null });
      function paintGate() {
        var on = ts.checked, bad = on && !String(why.value).trim(), bl = blockers();
        why.disabled = !on;
        why.setAttribute('aria-invalid', bad ? 'true' : 'false');
        whyNote.className = 'hint' + (bad ? ' bad' : '');
        whyNote.textContent = bad ? 'Add a sentence so BigBoard can see why this one needs to go first.' : 'For example: class 10232, 21 students enrolled, or the catalog closes Jan 15.';
        need.textContent = bl.list.length ? 'Before you can send: ' + bl.list.map(function (x) { return x.text; }).join(' ') : (live ? 'Ready to send.' : 'Ready. Use the email options below.');
        need.className = 'co-need' + (bl.list.length ? '' : ' ok');
        sendBtn.disabled = bl.list.length > 0;
        if (V) { V.gate = paintGate; }
        if (V) { lockEmail(V.main, bl.list.length > 0); (V.didnt || []).forEach(function (f) { if (f) { f(); } }); }
      }
      ts.addEventListener('change', function () { S.draft = S.draft || {}; if (!ts.checked) { delete S.draft.why; } commitMeta({ urgent: ts.checked, why: ts.checked ? why.value : '' }); paintGate(); if (ts.checked) { why.focus(); } });
      why.addEventListener('input', function () { S.draft = S.draft || {}; S.draft.why = why.value; paintGate(); });
      why.addEventListener('change', function () { commitMeta({ why: why.value }); });
      /* the tick is bound to the reviewed lines: it counts only while the stored cart is still the snapshot it was given for */
      confirm.addEventListener('change', function () {
        if (!snapCurrent()) { changedNow(); return; }
        S.confirmedRev = confirm.checked ? S.snap.itemsRev : '';
        paintGate();
      });
      kids.push(h('fieldset', { 'class': 'co-ts' }, [h('legend', { 'class': 'lbl', text: 'Is this time sensitive?' }),
        h('p', { 'class': 'hint', text: 'Requests are worked through in the order they arrive. Tick this only if students are already enrolled in these sections or a real deadline applies, and say why.' }),
        h('div', { 'class': 'co-tsrow' }, [h('div', { 'class': 'co-ck' }, [ts, h('label', { 'for': 'co-ts' }, [h('b', { text: 'Time sensitive' })])]),
          h('div', { 'class': 'co-why' }, [h('label', { 'class': 'lbl', 'for': 'co-why', text: 'Why does this need to go first? (required when ticked)' }), why, whyNote])])]));
      kids.push(h('div', { 'class': 'co-ck co-confirm' }, [confirm, h('label', { 'for': 'co-ok', text: 'I have checked these ' + Util.plural(n, 'change') + ' and they are ready to go to BigBoard.' })]));
      kids.push(need);
      V.status = h('p', { 'class': 'co-status' + (S.statusBad ? ' bad' : ''), role: 'status', text: S.status });
      if (live) {
        if (S.blocked) {
          kids.push(h('div', { 'class': 'warn bad co-blocked', role: 'alert' }, [UI.icon('warn', 20), h('span', null, [h('b', { text: 'Your browser blocked the new tab, so nothing has been sent yet. ' }), 'Press the button to open it yourself.'])]));
          var posting = S.blocked, f = Transport.form(posting, { visible: true, text: 'Open the send page', cls: 'primary big' });
          /* the button posts THIS payload, built from the reviewed snapshot (its rev), so the check is against the payload: the stored cart must still be exactly it.
           * If the person's own message edit moved the cart on, the payload is stale (press Send again); if anything else did, the list changed. */
          f.addEventListener('submit', function (ev) {
            if (Cart.revision(State.term) !== posting.rev) {
              ev.preventDefault();
              if (snapCurrent()) {
                S.blocked = null; S.status = ''; paintMain(false);
                setStatus('Your message changed after the new tab was blocked, so nothing was sent. Press Send again.', true);
              } else { changedNow(); }
              return;
            }
            var sentSnap = Cart.snapshot(State.term);       /* rev matches the payload, so this is the very list in the form */
            Cart.dispatched(sentSnap, { name: posting.name, payload: posting });      /* on record before the POST leaves; the repaint waits (taking the form out of the page here would cancel it) */
            flying[sentSnap.sid] = 1;
            window.setTimeout(function () { delete flying[sentSnap.sid]; markSent('web', sentSnap); }, 400);
          });
          kids.push(f);
        }
        kids.push(h('div', { 'class': 'co-actions' }, [UI.btn({ text: 'Back', cls: 'big', onclick: function () { go(2); } }), sendBtn]));
        kids.push(V.status);
        kids.push(didntGo());
        kids.push(h('p', { 'class': 'hint', text: 'Send opens a new tab on Google. Sign in there with your IU account if it asks, and look for the word Received. BigBoard reads the whole cart as one request and replies by email. You can still ask for a change to be undone afterwards.' }));
      } else {
        kids.push(fallbackPanel());
        kids.push(V.status);
        kids.push(h('div', { 'class': 'co-actions' }, [UI.btn({ text: 'Back', cls: 'big', onclick: function () { go(2); } })]));
      }
      paintGate();
      return UI.note({ cls: 'co-card opening' }, kids);
    }

    /* ---------------------------------------------------------------- the sent state: a receipt, the list read-only, and the only way out */
    function receiptRows(s) {
      var rows = [['Request id', shortSid(s.sid)], ['Sent', fmtStamp(s.at)], ['Changes', s.lines + ' in ' + Util.plural(s.courses, 'course')]];
      if (s.name) { rows.push(['Sent by', s.name]); }
      rows.push(['Time sensitive', s.urgent ? 'Yes' : 'No']);
      if (s.urgent && s.why) { rows.push(['Why', s.why]); }
      return rows;
    }
    /* what the live cart holds now, told apart by what already went in the send that was dispatched: a line identical to one that went is NOT "not sent" */
    function movedText(att) {
      var live = items(), was = {}, n = live.length, already, rest;
      att.snap.items.forEach(function (it) { was[it.id] = JSON.stringify(it); });
      already = live.filter(function (it) { return was[it.id] === JSON.stringify(it); }).length; rest = n - already;
      if (!n) { return 'It is empty now.'; }
      if (!already) { return 'It now holds ' + Util.plural(n, 'change') + ' that ' + (n === 1 ? 'has' : 'have') + ' not been sent.'; }
      if (!rest) { return 'It holds ' + Util.plural(n, 'change') + ', ' + (n === 1 ? 'which went' : 'all of which went') + ' in this send.'; }
      return 'It now holds ' + Util.plural(n, 'change') + ': ' + already + ' went in this send and ' + rest + ' ' + (rest === 1 ? 'has' : 'have') + ' not been sent.';
    }
    /* The receipt. s is the sent record (Cart.sent) or, for a send that was dispatched while the cart has moved on, the attempt's own receipt (att = Cart.attempt): then "What you sent"
     * and every artifact come from the record of what went out, never from the live cart, and a notice says the cart has changed since. */
    function buildSent(s, att) {
      var emailed = s.mode === 'email', kids = [], moved = !!att && !Cart.same(att.snap), its = att ? att.snap.items : items();
      V.rec = s;
      kids.push(h('h2', { id: 'co-h', tabindex: '-1', text: emailed ? 'Marked as emailed' : 'Sent to BigBoard' }));
      kids.push(emailed
        ? h('p', null, ['You said you emailed your list of ', h('b', { text: Util.plural(s.lines, 'change') }), ' to BigBoard. BigBoard emails a receipt for each course once it has read your list.'])
        : h('p', null, ['Your list of ', h('b', { text: Util.plural(s.lines, 'change') }), ' went to a new tab on Google. Look for the word ', h('b', { text: 'Received' }), ' there: that page is BigBoard\'s receipt. This page cannot see that tab, so if it did not open or says something else, use Send again.']));
      if (moved) {
        kids.push(h('div', { 'class': 'warn co-moved', role: 'note' }, [UI.icon('warn', 20), h('div', null, [h('b', { text: 'Your cart has changed since this was sent. ' }),
          movedText(att) + ' What went to BigBoard (' + Util.plural(s.lines, 'change') + ') is listed below.'])]));
      }
      kids.push(h('p', { 'class': 'hint', text: moved ? 'The list below is kept read-only, with its own request id. Sending it again is safe: BigBoard recognises the request id and ignores a repeat. Close this receipt when you are done with it, and your cart is shown for review.'
        : 'Your cart is kept below, read-only, so you can see what you sent. Sending the same list again is safe: BigBoard recognises the request id and ignores a repeat.' }));
      kids.push(h('h3', { 'class': 'co-nexth', text: 'What happens next' }));
      kids.push(h('ol', { 'class': 'co-tl' }, [
        h('li', null, [h('b', { text: 'Now' }), h('br'), h('span', { 'class': 'muted', text: emailed ? 'Your email carries the whole cart as one request.' : 'The tab on Google shows Received once BigBoard has your list.' })]),
        h('li', null, [h('b', { text: 'Soon after' }), h('br'), h('span', { 'class': 'muted', text: 'BigBoard emails you a receipt for each course, then replies with questions or a yes for each line.' })]),
        h('li', null, [h('b', { text: 'After approval' }), h('br'), h('span', { 'class': 'muted', text: 'The changes appear in the Master schedule for ' + (Data.termInfo(State.term) || { label: State.term }).label + '.' })])]));
      var row = h('div', { 'class': 'co-actions' });
      if (!emailed && Transport.url()) { V.againSlot = h('span', { 'class': 'co-again' }); fillAgain(); row.appendChild(V.againSlot); }
      row.appendChild(UI.link({ href: '#/', text: 'Back to the menu', cls: 'primary big' }));
      /* a cart that has moved on holds changes nobody sent: only an explicit "Start a new cart" on an unchanged cart clears it, and here the way on keeps it */
      var holding = moved && !!flying[s.sid];
      row.appendChild(moved ? UI.btn({ text: 'Close this receipt', cls: 'big', onclick: closeReceipt, disabled: holding, describedBy: holding ? 'co-closewhy' : null }) : UI.btn({ text: 'Start a new cart', cls: 'big', onclick: startNew }));
      if (holding) { row.appendChild(h('span', { 'class': 'muted', id: 'co-closewhy', text: 'Wait a moment: this page is still confirming the send.' })); }
      kids.push(row);
      V.status = h('p', { 'class': 'co-status' + (S.statusBad ? ' bad' : ''), role: 'status', text: S.status });
      kids.push(V.status);
      if (!emailed && Transport.url()) { kids.push(didntGo()); }
      var out = [UI.note({ cls: 'co-card co-ok pinned opening' }, kids)];
      if (emailed || !Transport.url()) { out.push(fallbackPanel('again')); }
      out.push(UI.note({ cls: 'co-card' }, [h('h3', { text: 'What you sent' }), renderGroups(true, {}, att ? its : null), h('h3', { 'class': 'co-sumh', text: 'What this changed' }), table(summaryRows(its, { urgent: s.urgent, why: s.why }))]));
      return out;
    }

    /* ---------------------------------------------------------------- the aside: the cart as a short list, or the receipt */
    function buildAside(s) {
      var kids = [], its = S.snap && !s ? S.snap.items : items();
      if (s) {
        kids.push(h('h2', { text: 'Receipt' }));
        receiptRows(s).forEach(function (r) { kids.push(h('div', { 'class': 'co-row' }, [h('span', { text: r[0] }), h('b', { text: r[1], title: r[0] === 'Request id' ? s.sid : null })])); });
      } else {
        kids.push(h('h2', { text: 'Your cart (' + its.length + ')' }));
        its.forEach(function (it) { kids.push(h('div', { 'class': 'co-row' }, [h('span', null, [h('b', { text: TAG[it.kind] + ' ' }), lineName(it)])])); });
        if (!its.length) { kids.push(h('p', { 'class': 'muted', text: 'Empty.' })); }
      }
      return UI.note({ cls: 'co-cartnote co-rcpt', pin: true, tag: 'aside' }, kids);
    }

    /* ---------------------------------------------------------------- stepper and painting */
    function buildSteps() {
      return h('ol', { 'class': 'co-steps', 'aria-label': 'Checkout steps' }, STEPS.map(function (p, i) {
        var cls = 'co-stp' + (S.step === p[1] ? ' on' : (S.step > p[1] ? ' done' : ''));
        return h('li', null, [h('button', { type: 'button', 'class': cls, 'aria-current': S.step === p[1] ? 'step' : null, 'data-step': String(p[1]), onclick: function () { go(p[1]); } },
          [h('span', { 'class': 'n', 'aria-hidden': 'true', text: String(i + 1) }), p[0]])]);
      }));
    }
    function paintMain(focusHeading) {
      if (!V) { return; }
      var sent = Cart.sent(State.term), att = sent ? null : Cart.attempt(State.term), its = items();
      Util.clear(V.steps); Util.clear(V.main); Util.clear(V.aside);
      V.gate = null; V.sum = null; V.againSlot = null; V.didnt = []; V.rec = null;
      if (att) {
        /* a send was dispatched and the cart was not recorded as sent (another tab changed it first, or this page was closed): the receipt is the send's own */
        V.cols.className = 'co-cols';
        Util.append(V.main, buildSent(att.rec, att));
        V.aside.appendChild(buildAside(att.rec));
      } else if (!its.length) {
        V.main.appendChild(UI.note({ cls: 'co-card opening', tape: true }, [h('h2', { id: 'co-h', tabindex: '-1', text: S.startedNew ? 'Started a new cart' : 'Your cart is empty' }),
          h('p', { text: S.startedNew ? 'The sent cart is cleared. Nothing from it is carried over.' : 'Nothing is waiting to be sent.' }),
          h('p', null, [UI.link({ href: Router.href('search', {}, { mode: State.mode }), text: 'Find sections to change', cls: 'primary big' })])]));
        V.cols.className = 'co-cols empty'; S.startedNew = false;
      } else if (sent) {
        V.cols.className = 'co-cols';
        Util.append(V.main, buildSent(sent));
        V.aside.appendChild(buildAside(sent));
      } else {
        V.cols.className = 'co-cols';
        if (S.step > 1 && !S.snap) { S.snap = Cart.snapshot(State.term); }
        V.steps.appendChild(buildSteps());
        V.main.appendChild(S.step === 1 ? buildReview() : (S.step === 2 ? buildSignIn() : buildSend()));
        V.aside.appendChild(buildAside(null));
        if (S.step === 3) { ensureReady(); }
      }
      if (sent || att) { ensureFallback(); }
      if ((sent && sent.mode === 'web') || att) { ensureAgain(sent || att.rec); }
      if (focusHeading) { var hd = document.getElementById('co-h'); if (hd) { hd.focus({ preventScroll: true }); hd.scrollIntoView({ block: 'start' }); } }
    }
    /* the parts of the page that depend on the cart or the meta but hold no typing: the aside and the Send gate */
    function paintLive() {
      if (!V || Cart.sent(State.term) || Cart.attempt(State.term)) { return; }
      Util.clear(V.aside); V.aside.appendChild(buildAside(null));
      if (V.sum) { Util.clear(V.sum); V.sum.appendChild(table(summaryRows(items(), meta()))); }
      if (V.gate) { V.gate(); }
      if (S.step === 3) { ensureReady(); }
    }
    function go(step) {
      if (Cart.sent(State.term) || Cart.attempt(State.term)) { return; }
      if (step > 1) {
        /* Review is behind us: what was read there is frozen as the list this send is built from. A list that moved on since is read again first. */
        if (S.snap && !Cart.same(S.snap)) { changedNow(); return; }
        if (!S.snap) { S.snap = Cart.snapshot(State.term); }
        S.notice = '';
      } else { S.snap = null; S.prep = null; S.prepFor = ''; }
      S.step = step; S.status = ''; S.blocked = null;
      paintMain(true);
      say('Step ' + step + ' of 3. ' + { 1: 'Review your changes.', 2: 'Your name, then sign in.', 3: 'Send to BigBoard.' }[step]);
    }

    /* the list is prepared before the person presses Send, so the new tab opens inside the click */
    function ensureReady() {
      var snap = S.snap;
      if (!snap) { return; }
      var key = snap.rev;
      if (S.prepFor === key && S.prep) { return; }
      S.prepFor = key;
      Transport.prepare(snap).then(function (p) { if (S.prepFor === key) { S.prep = p; } }, function () { S.prep = null; });
      ensureFallback();
    }
    /* the name an email of this list carries: the one the send went out under, when a send was dispatched */
    function fbName() { var att = Cart.sent(State.term) ? null : Cart.attempt(State.term); return att ? att.rec.name : getName(); }
    function fbKey() { var sn = activeSnap(); return (sn ? sn.rev : '') + '|' + Transport.cleanName(fbName()); }
    function ensureFallback() {
      var snap = activeSnap();
      if (!snap) { return; }
      var name = fbName(), mark = fbKey();
      if (S.fbFor === mark && S.fb) { return; }
      S.fbFor = mark;
      Transport.fallback(snap, name).then(function (fb) {
        if (S.fbFor !== mark) { return; }
        S.fb = fb;
        if (V && V.didnt) { V.didnt.forEach(function (f) { if (f) { f(); } }); }
        if (V && V.main.isConnected) { var old = V.main.querySelector('.co-fb'); if (old) { var nu = fallbackPanel(old.getAttribute('data-mode')); old.parentNode.replaceChild(nu, old); if (V.gate) { V.gate(); } } }
      }, function () { /* the panel keeps its "Preparing" text; nothing else to do */ });
    }
    /* "Send again" is a plain form button (a real click is never blocked) that posts the very same list under the very same request id */
    function fillAgain() {
      var slot = V && V.againSlot, s = V && V.rec;
      if (!slot || !s) { return; }
      Util.clear(slot);
      if (S.again && S.againFor === s.sid) {
        var f = Transport.form(S.again, { visible: true, text: 'Send again', cls: 'big' }), pay = S.again;
        /* a repeat POST is a dispatch too: it is on record under its request id before it leaves (the same id keeps the first record) */
        f.addEventListener('submit', function () { var sn = activeSnap(); if (sn && sn.sid === pay.sid) { Cart.dispatched(sn, { name: pay.name, payload: pay }); } });
        slot.appendChild(f);
      }
      else { slot.appendChild(h('span', { 'class': 'muted', role: 'status', text: 'Getting Send again ready...' })); }
    }
    function ensureAgain(s) {
      if (S.again && S.againFor === s.sid) { return; }
      var snap = activeSnap();
      if (!snap) { return; }
      S.againFor = s.sid;
      var att = Cart.attempt(State.term);
      if (att && att.sid === s.sid && att.payload) { S.again = Object.assign({}, att.payload); fillAgain(); return; }      /* exactly what went out the first time */
      Transport.prepare(snap).then(function (p) {
        if (S.againFor !== s.sid) { return; }
        S.again = Object.assign({}, p, { name: s.name || getName() });
        fillAgain();
      }, function () { S.again = null; });
    }

    /* ---------------------------------------------------------------- actions */
    /* the person's own edits: the cart events they cause are held back (S.dirty) and the live parts of the page are repainted once, after the snapshot has been dealt with */
    function flushOwn() { if (S.dirty) { S.dirty = false; paintLive(); } }
    function commitNote(id, value) {
      S.own = true;
      try { var res = Cart.update(id, { note: value }, State.term); if (!res.ok) { setStatus(res.message, true); } } finally { S.own = false; }
      flushOwn();
    }
    function commitMeta(patch) {
      var held = S.snap ? Cart.same(S.snap) : false;      /* the snapshot is re-taken after every edit of their own, so a mismatch here is always someone else's change */
      S.own = true;
      try { var res = Cart.setMeta(patch, State.term); if (!res.ok) { setStatus(res.message, true); } } finally { S.own = false; }
      if (patch.why !== undefined && S.draft) { delete S.draft.why; }
      if (S.snap) {
        /* their own message or reason changed the stored cart: the same lines, a new message and a new request id, so the snapshot is taken again and the tick stays.
         * If the stored cart was not the list they checked before this edit, someone else changed it and they go back to Review. */
        if (!held) { S.dirty = false; changedNow(); return; }
        S.snap = Cart.snapshot(State.term);
      }
      flushOwn();
    }
    function takeOut(it, name) {
      var all = V.main.querySelectorAll('.co-x'), at = 0, i;
      for (i = 0; i < all.length; i++) { if (all[i].getAttribute('data-key') === 'x-' + it.id) { at = i; } }
      S.undo = 'Took out ' + name + '.';
      var res = Cart.remove(it.id, State.term);
      if (!res.ok) { S.undo = ''; setStatus(res.message, true); return; }
      var left = V.main.querySelectorAll('.co-x');
      var target = left[Math.min(at, left.length - 1)];
      if (target) { target.focus(); } else { var hd = document.getElementById('co-h'); if (hd) { hd.focus(); } }
      say('Took ' + name + ' out of the cart. ' + Util.plural(items().length, 'change') + ' left.');
    }
    function undoLast() {
      var res = Cart.undo(State.term);
      S.undo = '';
      say(res.ok ? 'Undid: ' + res.label + '.' : res.message);
      var u = document.getElementById('co-h'); if (u) { u.focus({ preventScroll: true }); }
    }
    /* snap: the list that was sent (or emailed). Nothing is recorded when the stored cart is no longer that list. */
    function markSent(mode, snap) {
      var s = Cart.markSent({ mode: mode, name: Transport.cleanName(getName()) }, State.term, snap);
      S.blocked = null;
      if (!s && snap) {
        /* the stored cart is no longer the list that was posted. If that list WAS posted (on record under its request id), say so and show its receipt; "nothing was sent" is only true when it was not */
        var att = mode === 'web' ? Cart.attempt(State.term) : null;
        if (att && att.snap.rev === snap.rev) { paintMain(true); say('Sent. Your cart has changed since, so the list that went to BigBoard is shown below.'); return; }
        if (mode === 'web' && !att) { return; }          /* the receipt of this send was closed before the callback: a closed attempt is never relabelled */
        changedNow(); return;
      }
      if (s) {
        say(mode === 'email' ? 'Marked as emailed. Your cart is kept below, read-only.' : 'Sent. Your cart is kept below, read-only.');
        var hd = document.getElementById('co-h'); if (hd) { hd.focus({ preventScroll: true }); hd.scrollIntoView({ block: 'start' }); }
      }
    }
    /* "Close this receipt" on a send whose cart has moved on: the record of the send goes, the live cart (with the changes nobody sent) is shown for review */
    function closeReceipt() {
      var att = Cart.attempt(State.term);
      if (att && flying[att.sid]) { return; }              /* the send's callback has not run yet */
      Cart.clearAttempt(State.term);
      S = fresh();                                         /* the live cart may still hold lines that went in that send: Review says which (the ledger), until they are taken out */
      paintMain(true);
      say('Receipt closed. Your cart is shown for review.');
    }
    function startNew() {
      S = fresh(); S.startedNew = true;
      Cart.reset(State.term);
      say('Started a new cart.');
      var hd = document.getElementById('co-h'); if (hd) { hd.focus({ preventScroll: true }); }
    }
    function doSend() {
      if (!snapCurrent()) { changedNow(); return; }       /* before anything opens: the stored cart is not the list that was checked */
      var b = blockers();
      if (b.list.length) { setStatus('Before you can send: ' + b.list.map(function (x) { return x.text; }).join(' '), true); return; }
      commitMeta({ why: draftWhy() });
      var snap = S.snap;
      if (!snap) { return; }                             /* commitMeta found the list changed and has already sent the person back to Review */
      S.busy = true; setStatus('Opening a new tab to send your list...', false);
      Transport.send({ term: State.term, name: getName(), prepared: S.prep, snap: snap }).then(function (res) {
        S.busy = false;
        if (res.mode === 'sent') { S.status = ''; markSent('web', snap); }
        else if (res.mode === 'changed') { changedNow(); }
        else if (res.mode === 'blocked') { S.blocked = res.payload; S.status = ''; paintMain(false); var f = V.main.querySelector('.co-form button'); if (f) { f.focus(); } say('Your browser blocked the new tab. Nothing has been sent yet. Press Open the send page.'); }
        else if (res.mode === 'fallback') { S.status = ''; paintMain(false); say('Sending from this page is not available. Use the email options.'); }
        else { setStatus(res.message || 'That could not be sent.', true); }
      });
    }

    /* ---------------------------------------------------------------- the board */
    function subscribe() {
      if (subscribed) { return; }
      subscribed = true;
      Bus.on('cart', function (e) {
        if (!V || !V.main.isConnected || document.body.getAttribute('data-route') !== 'checkout') { return; }
        if (e && e.term && e.term !== State.term) { return; }
        if (S.own) { S.dirty = true; return; }
        /* a send that has gone out is never undone by a later change to the cart (this tab's or another's): the page shows that send's receipt */
        if (!Cart.sent(State.term) && Cart.attempt(State.term)) { paintMain(false); return; }
        /* another tab changed the cart under a list that was already checked: no repaint of the old confirmation, back to Review */
        if (S.snap && !Cart.sent(State.term) && !Cart.same(S.snap)) { changedNow(); return; }
        paintMain(false);
      });
      Bus.on('term', function () { S = fresh(); });
    }
    function build() {
      var steps = h('div', { 'class': 'co-stepwrap' }), main = h('div', { 'class': 'co-main' }), aside = h('div', { 'class': 'co-aside' }), cols = h('div', { 'class': 'co-cols' }, [main, aside]);
      V = { steps: steps, main: main, aside: aside, cols: cols, status: null, gate: null };
      var nodes = [UI.back(Router.href('search', {}, { mode: State.mode }), 'Keep adding changes'),
        UI.titleNote('Check out your cart of changes', 'Review every change, sign in, then send it to BigBoard as one request. Nothing goes until the last step.')];
      if (!Data.isOpen(State.term)) { nodes.push(UI.viewOnly()); }
      nodes.push(steps, cols);
      return nodes;
    }
    /* a send that was dispatched while this page was closed or reloaded, whose cart is unchanged, is recorded as sent now (the 400 ms timer that does it did not survive) */
    function settle() {
      var att = Cart.attempt(State.term);
      if (att && !Cart.sent(State.term) && Cart.same(att.snap)) { Cart.markSent({ mode: 'web', name: att.rec.name }, State.term, att.snap); }
    }
    Boards.register('checkout', { title: 'Cart of changes', render: function () {
      subscribe();
      S = fresh();
      settle();
      var nodes = build();
      paintMain(false);
      return nodes;
    } });

    return { pure: { validate: validate, summaryRows: summaryRows, lineName: lineName, shortSid: shortSid, fmtStamp: fmtStamp, blockers: function () { return blockers().list; } },
      state: function () { return { step: S.step, confirmed: confirmedNow(), ready: !!S.prep, blocked: !!S.blocked, attempt: !!Cart.attempt(State.term), snap: S.snap ? { sid: S.snap.sid, rev: S.snap.rev, itemsRev: S.snap.itemsRev, lines: S.snap.items.length } : null }; }, name: getName, setName: setName, go: go };
  })();

  /* ======================================================================= 11h  OFFER */
  /* "Offer a departmental course" (the New Course tile), #/offer or #/offer?course=BIOL-K%20356. A catalog browser, not a section picker: it lists the courses the
   * department teaches (manifest.catalog, NSCI included) in level folders with a search box. Courses already on the term's board are tagged and, when opened, point
   * to Add a section instead (the offer would be a second copy of a course that is already scheduled). Any other course opens the Add-a-section panel in "offer"
   * mode: the model is the course's most recent section in an earlier model term (never one that is cancelled, if a better one exists), everything is copied
   * except what belongs to the old term (class dates, class status) and the section number, and only what the person changes goes in the cart line
   * (kind offer, wire k new_offering, plus m {n, t}). A course with no section in any model term starts blank and goes without m. The page path is
   * 1 Pick a course, 2 Check what is copied, 3 Add to cart. Pure parts are exported as Cork.offer.pure. */
  var Offer = (function () {
    var sp = Search.pure, det = Detail.pure;
    var S = fresh(), V = null, wired = false;

    function fresh() { return { q: '', all: false, grp: true, folders: {}, course: '', done: null, defer: false }; }
    function say(msg) { UI.announce(msg); }

    /* ---------------------------------------------------------------- pure */
    /* the "Ready to schedule?" checklist for a plan (Add.pure.planAdd with kind offer): [{key, label, ok, optional, detail}], how many required details are still missing, and the sentence.
     * Nothing here blocks the Add: BigBoard asks for anything that is missing. */
    function ready(pl) {
      var e = pl.eff, cp = pl.copy, f = pl.fields, items = [];
      function val(k) { return f[k] !== undefined ? f[k] : cp[k]; }
      function has(v) { return v !== null && v !== undefined && v !== ''; }
      var noMeet = (f.days !== undefined ? f.days : cp.days) === NO_MEET, timed = !!e.days && e.s !== null && e.e !== null;
      function add(key, label, ok, detail, optional) { items.push({ key: key, label: label, ok: !!ok, optional: !!optional, detail: detail }); }
      add('course', 'Course', true, pl.course + (pl.title && pl.title !== pl.course ? ' ' + pl.title : ''));
      add('model', 'Copied from', !pl.stub, pl.stub ? 'Nothing to copy: you fill it in' : 'sec ' + pl.model.s + ', ' + pl.model.t, true);
      add('time', 'Days and time', noMeet || timed, noMeet ? NO_MEET_TEXT : (timed ? Util.daysText(e.days) + ' ' + Util.fmtTime(e.s) + ' to ' + Util.fmtTime(e.e) : 'Not set yet'));
      add('room', 'Room', has(e.room), has(e.room) ? e.room + ' (a request)' : 'BigBoard suggests one', true);
      add('seats', 'Seats', has(e.cap), has(e.cap) ? e.cap + ' seats' : 'Not set yet');
      add('who', 'Instructor', e.names.length > 0, e.names.length ? e.names.join(', ') : 'Not set yet');
      add('mode', 'How it is taught', has(val('instruction_mode')), has(val('instruction_mode')) ? Fields.valueText('instruction_mode', val('instruction_mode')) : 'Not set yet');
      add('credits', 'Credit hours', has(val('credits')), has(val('credits')) ? det.creditsText(val('credits')) : 'Not set yet');
      add('why', 'Why it is needed', has(f.justification), has(f.justification) ? f.justification : 'Optional', true);
      var missing = items.filter(function (x) { return !x.ok && !x.optional; }).length;
      return { items: items, missing: missing, ready: missing === 0,
        msg: missing === 0 ? 'Ready to schedule. BigBoard has everything it needs.' : missing + ' more detail' + (missing === 1 ? '' : 's') + ' needed before it can be scheduled. You can still add it: BigBoard asks for the rest.' };
    }
    /* the catalog as browsable entries, sorted by subject then number */
    function entries() {
      var seen = {}, out = [];
      Data.catalog().forEach(function (e) {
        if (!e || !e.course || seen[e.course]) { return; }
        seen[e.course] = 1;
        var credits = e.credits === null || e.credits === undefined ? '' : String(e.credits).trim();
        out.push({ code: e.course, title: sp.titleCase(String(e.title || '').trim().toUpperCase()) || e.course, credits: credits, creditsText: credits ? det.creditsText(credits) : 'Credit hours not recorded',
          description: String(e.description || ''), comps: Array.isArray(e.components) ? e.components : [], subject: sp.subjectOf(e.course), number: sp.numberOf(e.course),
          level: sp.levelOf(e.course), hue: sp.hueOf(e.course) });
      });
      out.sort(function (a, b) { return a.subject < b.subject ? -1 : a.subject > b.subject ? 1 : a.number - b.number; });
      return out;
    }
    function find(code) { var l = entries(), i; for (i = 0; i < l.length; i++) { if (l[i].code === code) { return l[i]; } } return null; }
    /* how many sections of the course are on the board of the term (0 when the term is not loaded) */
    function boardCount(code, term) { var t = Data.term(term || State.term); return t && t.byCourse[code] ? t.byCourse[code].length : 0; }
    /* the section an offer is modeled on: {c, t} from a model term, or null when no loaded model term has one */
    function lastModel(code, term) { var m = Add.pure.defaultOfferModel(code, term || State.term); return m.stub ? null : m; }
    function inCart(code, term) { return Cart.items(term || State.term).filter(function (it) { return it.kind === 'offer' && it.course === code; }).length; }
    function statusOf(e, term) { term = term || State.term; return { board: boardCount(e.code, term), model: lastModel(e.code, term), cart: inCart(e.code, term) }; }
    /* every word of the search must be in the course code, title, description or credit text; "k322" finds "BIOL-K 322" */
    function matches(e, q) {
      var toks = String(q || '').toLowerCase().split(/\s+/).filter(Boolean);
      if (!toks.length) { return true; }
      var hay = (e.code + ' ' + e.title + ' ' + e.description + ' ' + e.comps.join(' ')).toLowerCase(), flat = Util.norm(hay);
      return toks.every(function (t) { return hay.indexOf(t) >= 0 || flat.indexOf(Util.norm(t)) >= 0; });
    }
    /* f {q, all}: all false leaves out the courses already on the term's board */
    function filter(list, f) {
      f = f || {};
      return list.filter(function (e) { return matches(e, f.q) && (f.all || !boardCount(e.code, f.term)); });
    }
    function addHref(code) { return Router.href('search', {}, { mode: 'add', q: code }); }
    function termLabel(code) { var i = Data.termInfo(code); return i ? i.label : code; }
    function lastText(st) { return st.model ? 'Last taught ' + termLabel(st.model.t) + ', sec ' + st.model.c.section : 'No earlier section on file'; }

    /* ---------------------------------------------------------------- stage 1: pick a course */
    function courseCard(e, i) {
      var st = statusOf(e), tags = [];
      if (st.board) { tags.push(h('span', { 'class': 'tag soft', text: 'On the schedule: use Add a section' })); }
      if (st.cart) { tags.push(h('span', { 'class': 'tag incart', text: 'In your cart' })); }
      var meta = e.creditsText + (e.comps.length ? ' · ' + e.comps.join(' + ') : '');
      return h('button', { type: 'button', 'class': 'cc c' + e.hue, style: '--i:' + Math.min(i, 8), 'data-course': e.code, 'data-key': 'course:' + e.code, 'data-board': String(st.board), onclick: function () { pick(e.code); } }, [
        h('b', { text: e.code }), h('span', { 'class': 'ct', text: e.title }), h('span', { 'class': 'mc', text: meta }),
        h('span', { 'class': 'mc', text: st.board ? Util.plural(st.board, 'section') + ' this term' : lastText(st) }), tags.length ? h('span', { 'class': 'ctags' }, tags) : null]);
    }
    function subjectGroups(list) {
      var by = {}, order = [], n = 0;
      list.forEach(function (e) { if (!by[e.subject]) { by[e.subject] = []; order.push(e.subject); } by[e.subject].push(e); });
      order.sort();
      return order.map(function (sub) {
        return h('div', { 'class': 'subj' }, [h('h4', { 'class': 'subh', text: sub }), h('div', { 'class': 'cgrid' }, by[sub].map(function (e) { return courseCard(e, n++); }))]);
      });
    }
    function paintResults(focusKey) {
      var els = V.els, filtering = !!S.q.trim(), all = filter(entries(), { q: S.q, all: true }), shown = S.all ? all : all.filter(function (e) { return !boardCount(e.code); });
      var hidden = all.length - shown.length;
      Util.clear(els.results);
      els.count.textContent = Util.plural(shown.length, 'course') + ' shown' + (hidden ? ', ' + hidden + ' already on the schedule left out' : '');
      if (!shown.length) {
        var kids = [h('b', { text: 'No course matches. ' })];
        if (hidden) {
          kids.push(hidden === 1 ? 'The one course that matches is already on the ' + termLabel(State.term) + ' schedule. ' : 'All ' + hidden + ' matching courses are already on the ' + termLabel(State.term) + ' schedule. ',
            'To add another section of one, use Add a section. ', h('button', { type: 'button', 'class': 'linkbtn', 'data-act': 'showScheduled', onclick: function () { setAll(true); }, text: 'Show them' }));
        } else { kids.push(filtering ? 'Try fewer letters, or clear the search. A brand-new course goes through the Carmen form instead.' : 'Every course in the department catalog is already on this term\'s schedule.'); }
        els.results.appendChild(h('div', { 'class': 'card nomatch', role: 'status' }, kids));
        return;
      }
      if (!S.grp) {
        els.results.appendChild(h('div', { 'class': 'lvls' }, [h('section', { 'class': 'lvl flat' }, [h('h3', { 'class': 'lvlh flatname' }, [h('span', { 'class': 'lvln', text: 'All courses' }), h('span', { 'class': 'lvlc', text: Util.plural(shown.length, 'course') })]),
          h('div', { 'class': 'lvlbody' }, subjectGroups(shown))])]));
      } else {
        var folders = [];
        Search.levels.forEach(function (lv) {
          var cs = shown.filter(function (e) { return e.level === lv; });
          if (!cs.length) { return; }
          var open = S.folders[lv] !== undefined ? S.folders[lv] : filtering, id = 'of-lvl-' + lv;
          var chev = UI.icon('chev', 22);
          chev.setAttribute('class', 'icon chev' + (open ? ' open' : ''));
          var btn = h('button', { type: 'button', 'class': 'lvlb', 'aria-expanded': String(open), 'aria-controls': id, 'data-key': 'lvl:' + lv,
            onclick: function () { S.folders[lv] = !open; paintResults('lvl:' + lv); } }, [chev, h('span', { 'class': 'lvln', text: sp.levelLabel(lv) }), h('span', { 'class': 'lvlc', text: Util.plural(cs.length, 'course') })]);
          folders.push(h('section', { 'class': 'lvl' + (open ? ' open' : ''), 'data-level': lv }, [h('h3', { 'class': 'lvlh' }, [btn]), h('div', { 'class': 'lvlbody', id: id, hidden: open ? null : true }, open ? subjectGroups(cs) : null)]));
        });
        els.results.appendChild(h('div', { 'class': 'lvls' }, folders));
      }
      if (focusKey) { var f = els.results.querySelector('[data-key="' + focusKey + '"]'); if (f) { f.focus(); } }
    }
    function setAll(on) {
      S.all = !!on; paintTool(); paintResults();
      say(S.all ? 'Courses already on the schedule are shown.' : 'Courses already on the schedule are left out.');
    }
    function setPressed(el, on) { el.setAttribute('aria-pressed', String(!!on)); el.className = el.className.replace(/\s*\bon\b/g, '') + (on ? ' on' : ''); }
    function paintTool() { setPressed(V.els.allBtn, S.all); setPressed(V.els.grpBtn, S.grp); }

    /* ---------------------------------------------------------------- stage 2 and 3: one course */
    function paintCourse() {
      var els = V.els, e = find(S.course);
      Util.clear(els.s2);
      if (!e) { S.course = ''; paint(); return; }
      var st = statusOf(e), open = Data.isOpen(State.term), nodes = [];
      nodes.push(h('h2', { 'class': 'stephd', id: 'of-stage2', tabindex: '-1' }, [h('span', { 'class': 'stepn', text: S.done ? '3' : '2' }), S.done ? 'Added to your cart' : 'Check what is copied']));
      nodes.push(h('div', { 'class': 'crumb2' }, [
        h('button', { type: 'button', 'class': 'btn', 'data-act': 'allCourses', onclick: function () { backToCourses(); } }, [UI.icon('back', 20), 'All courses']),
        h('h3', { 'class': 'cname', id: 'of-course' }, [h('span', { 'class': 'mono', text: e.code }), ' ' + e.title]), h('span', { 'class': 'pill', text: e.creditsText })]));
      if (e.description) { nodes.push(h('p', { 'class': 'hint stagenote', text: e.description })); }
      if (S.done) {
        var undoBtn = Cart.canUndo() ? h('button', { type: 'button', 'class': 'btn', 'data-act': 'undoOffer', onclick: onUndo, text: 'Undo' }) : null;
        nodes.push(h('div', { 'class': 'card offerdone', role: 'status' }, [h('h3', { text: S.done.text }), h('p', { 'class': 'muted', text: 'It is in your cart. Nothing is sent until you check out.' }),
          h('p', { 'class': 'offeracts' }, [h('button', { type: 'button', 'class': 'btn primary', 'data-act': 'another', onclick: function () { backToCourses(); }, text: 'Offer another course' }),
            h('a', { 'class': 'btn', 'data-act': 'checkout', href: Router.href('checkout'), text: 'Review and check out' }), undoBtn])]));
        els.s2.appendChild(Util.append(h('div', { 'class': 'ofstack' }), nodes));
        return;
      }
      if (st.board) {
        nodes.push(h('div', { 'class': 'card redirect', 'data-act': 'redirect', role: 'status' }, [h('h3', { text: e.code + ' is already on the ' + termLabel(State.term) + ' schedule' }),
          h('p', null, ['It has ' + Util.plural(st.board, 'section') + ' this term, so offering it again would make a second copy. To add another section, use Add a section: it copies one of the sections you pick.']),
          h('p', { 'class': 'offeracts' }, [h('a', { 'class': 'btn primary', 'data-act': 'toAdd', href: addHref(e.code), text: 'Add a section of ' + e.code }),
            h('button', { type: 'button', 'class': 'btn', onclick: function () { backToCourses(); }, text: 'Pick another course' })])]));
      } else if (!open) {
        nodes.push(UI.viewOnly());
      } else {
        els.ready = { box: h('div', { 'class': 'card readynote', role: 'region', 'aria-labelledby': 'of-ready-h' }), list: h('ul', { 'class': 'ready' }), msg: h('p', { 'class': 'rbanner' }) };
        Util.append(els.ready.box, [h('h3', { id: 'of-ready-h', text: 'Ready to schedule?' }), els.ready.list, els.ready.msg]);
        els.slot = h('div', { 'class': 'panelslot', id: 'of-panel' });
        nodes.push(els.ready.box, els.slot);
      }
      els.s2.appendChild(Util.append(h('div', { 'class': 'ofstack' }), nodes));
      /* a deep link paints this before the router has put the page on screen; the panel is opened as soon as it is there */
      if (els.slot) {
        var slot = els.slot, code = e.code;
        var openIt = function () {
          if (V.els.slot !== slot || S.course !== code || S.done || slot.firstChild) { return; }
          var ok = Add.openOffer({ course: code, slot: slot, onClose: function () { backToCourses(); }, onAdded: onAdded, onChange: paintReady });
          if (!ok) { slot.appendChild(UI.viewOnly()); }
        };
        if (slot.isConnected) { openIt(); } else { setTimeout(function () { if (slot.isConnected) { openIt(); } else { setTimeout(openIt, 60); } }, 0); }
      } else { var hd = document.getElementById('of-stage2'); if (hd) { hd.focus({ preventScroll: true }); } }
    }
    function paintReady(pl) {
      var r = V && V.els.ready;
      if (!r || !r.box.isConnected) { return; }
      var rd = ready(pl);
      Util.clear(r.list);
      rd.items.forEach(function (it) {
        r.list.appendChild(h('li', { 'class': it.ok ? 'ok' : (it.optional ? 'opt' : 'todo') }, [
          h('span', { 'class': 'ico', 'aria-hidden': 'true' }, [it.ok ? UI.icon('check', 18) : h('span', { 'class': 'dot' })]),
          h('span', { 'class': 'rk', text: it.label }), h('span', { 'class': 'rv' }, [it.ok || it.optional ? '' : h('span', { 'class': 'sr-only', text: 'Still needed: ' }), it.detail])]));
      });
      r.msg.textContent = rd.msg;
      r.box.className = 'card readynote' + (rd.ready ? ' go' : '');
    }
    function onAdded(info) {
      S.done = { course: S.course, text: Cart.offerText(Cart.items(State.term).filter(function (it) { return it.kind === 'offer' && it.course === S.course; }).pop() || { course: S.course }) + ' added to your cart' };
      paint();
      var hd = document.getElementById('of-stage2'); if (hd) { hd.focus({ preventScroll: true }); hd.scrollIntoView({ block: 'start' }); }
      say(S.done.text + '. Offer another course, or review and check out.');
    }
    function onUndo() {
      var r = Cart.undo();
      if (!r.ok) { say(r.message); return; }
      S.done = null; paint(); say('Undone. The offer is out of your cart.');
    }
    function pick(code) {
      var e = find(code);
      if (!e) { return; }
      S.course = code; S.done = null; paint();
    }
    function backToCourses() {
      var code = S.course;
      Add.close(false);
      S.course = ''; S.done = null; paint();
      var b = code ? V.els.results.querySelector('[data-course="' + code + '"]') : null;
      (b || V.els.q).focus();
      V.root.scrollIntoView({ block: 'start' });
    }

    /* ---------------------------------------------------------------- the page */
    function paintSteps() {
      var cur = !S.course ? 1 : (S.done ? 3 : 2), labels = ['Pick a course', 'Check what is copied', 'Add to cart'];
      V.els.steps.forEach(function (s, i) {
        var isCur = cur === i + 1, isDone = cur > i + 1;
        s.li.className = isCur ? 'cur' : (isDone ? 'done' : '');
        Util.clear(s.nd);
        if (isDone) { s.nd.appendChild(UI.icon('check', 18)); } else { s.nd.textContent = String(i + 1); }
        if (isCur) { s.b.setAttribute('aria-current', 'step'); } else { s.b.removeAttribute('aria-current'); }
        s.b.setAttribute('aria-label', 'Step ' + (i + 1) + ': ' + labels[i] + (isDone ? ', done' : '') + (isCur ? ', you are here' : ''));
        s.b.disabled = i > 0 && !isCur && !isDone;
      });
    }
    function paint() {
      V.els.s1.hidden = !!S.course; V.els.s2.hidden = !S.course;
      paintSteps();
      if (S.course) { paintCourse(); } else { Util.clear(V.els.s2); paintTool(); paintResults(); }
    }
    function build(failed) {
      var els = {};
      var labels = ['Pick a course', 'Check what is copied', 'Add to cart'];
      els.steps = labels.map(function (lab, i) {
        var nd = h('span', { 'class': 'nd' }), b = h('button', { type: 'button', 'class': 'yb', 'data-step': String(i + 1), onclick: function () { if (i === 0 && S.course) { backToCourses(); } } }, [nd, h('span', { 'class': 'sl', text: lab })]);
        return { li: h('li', null, [b]), b: b, nd: nd };
      });
      els.path = h('ol', { 'class': 'ypath', 'aria-label': 'Your path' }, els.steps.map(function (s) { return s.li; }));
      els.q = h('input', { id: 'of-q', type: 'search', autocomplete: 'off', spellcheck: 'false', 'aria-describedby': 'of-count', placeholder: 'Search the catalog: microbiology, K 322, immunology', value: S.q,
        oninput: function (ev) { S.q = ev.target.value; paintResults(); } });
      els.allBtn = h('button', { type: 'button', 'class': 'chip', 'aria-pressed': 'false', 'data-act': 'toggleScheduled', onclick: function () { setAll(!S.all); } }, [h('span', { 'class': 'ck', 'aria-hidden': 'true' }, [UI.icon('check', 16)]), 'Show courses already on the schedule']);
      els.grpBtn = h('button', { type: 'button', 'class': 'chip', 'aria-pressed': 'true', onclick: function () { S.grp = !S.grp; paintTool(); paintResults(); } }, [h('span', { 'class': 'ck', 'aria-hidden': 'true' }, [UI.icon('check', 16)]), 'Group by level']);
      els.count = h('span', { 'class': 'muted shown', id: 'of-count', role: 'status', 'aria-live': 'polite' });
      var tool = [h('span', { 'class': 'tape', 'aria-hidden': 'true' }), h('label', { 'class': 'lbl', 'for': 'of-q', text: 'Search the courses Biology can teach' }), els.q,
        h('div', { 'class': 'togs' }, [els.allBtn, els.grpBtn, els.count])];
      if (failed && failed.length) { tool.push(h('p', { 'class': 'hint bad', role: 'status', text: 'Could not load ' + failed.join(', ') + ', so its sections are not used to find the last time a course was taught.' })); }
      els.tool = h('div', { 'class': 'note tool' }, tool);
      els.results = h('div', { 'class': 'results', id: 'of-results' });
      els.s1 = h('div', { 'class': 'ofstack' }, [h('h2', { 'class': 'stephd', id: 'of-stage1' }, [h('span', { 'class': 'stepn', text: '1' }), 'Which departmental course do you want to offer?']),
        h('div', { 'class': 'warn brandnew', role: 'note' }, [UI.icon('warn', 20), h('span', null, [h('b', { text: 'Is your course brand new? ' }), 'A course that is not on this list is a separate process. It goes through a Carmen form and then on for review. Do not use this page for it.'])]),
        els.tool, els.results]);
      els.s2 = h('div', { 'class': 'ofstage2' });
      var nodes = [UI.back('#/', 'Back to the menu'), UI.titleNote('Offer a departmental course', 'A departmental course is one that is already on the list of courses Biology can teach. Pick it here to put it on the ' + termLabel(State.term) + ' schedule. It is modeled on the last time it was taught.', { tape: true }), els.path];
      if (!Data.isOpen(State.term)) { nodes.push(UI.viewOnly()); }
      nodes.push(els.s1, els.s2);
      return { els: els, nodes: nodes, root: els.path };
    }
    /* the model terms the board needs (the earlier terms the last offering is found in); one that will not load is named, the rest still work */
    function loadModels() {
      var codes = Add.pure.modelTerms(State.term).filter(function (c) { return !Data.term(c); });
      return Promise.all(codes.map(function (c) { return Data.loadTerm(c).then(function () { return null; }, function () { return c; }); })).then(function (r) { return r.filter(Boolean); });
    }
    function wire() {
      if (wired) { return; }
      wired = true;
      Bus.on('term', function () { S = fresh(); });
      Bus.on('cart', function () { if (V && V.root.isConnected && !S.course) { paintResults(); } });
    }
    wire();
    Boards.register('offer', { title: 'Offer a departmental course', render: function (ctx) {
      Add.close(false);
      S = fresh();
      var want = ctx.query && typeof ctx.query.course === 'string' ? ctx.query.course : '';
      if (want && find(want)) { S.course = want; }
      return loadModels().then(function (failed) {
        V = build(failed);
        paint();
        return V.nodes;
      });
    } });

    return { pick: pick, back: backToCourses, state: function () { return JSON.parse(JSON.stringify(S)); },
      pure: { ready: ready, entries: entries, find: find, matches: matches, filter: filter, boardCount: boardCount, lastModel: lastModel, statusOf: statusOf, addHref: addHref, lastText: lastText } };
  })();

  /* ======================================================================= 11i  MASTER */
  /* The Master schedule, #/grid (the board is named master; #/master still works): every published class of the chosen term on one weekly board, with
   * filters (subject, level, kind, days, instructor), collision outlines and an all-sections table. It is a "just looking" board: nothing here goes in
   * the cart, and a grid block, a no-set-time chip or a table row only opens the section drawer (Detail.open, with no tick button).
   * It reuses the search page's helpers: Search.pure.weekModel (the day order, weekend columns only when some section meets then, and the list of
   * sections with no set time) plus its section facts. A whole department does not fit a time-proportional week, so the grid is drawn as time rows by
   * level lanes (100 to grad), each block a button; sections that meet together (same time, room and instructor) can be shown as one block. */
  var Master = (function () {
    var sp = Search.pure;
    var LANES = [[100, '100'], [200, '200'], [300, '300'], [400, '400'], [500, 'grad']];
    var LEVEL_PILLS = ['100', '200', '300', '400', '500+'];
    var SIZES = [25, 50, 100];
    var CHIP_LIMIT = 30;                     /* the no-set-time chip row shows this many, then a button for the rest (the table below lists them all) */
    var SHOW = [['room', 'Room'], ['who', 'Instructor'], ['end', 'Ends']];
    var COLS = [['course', 'Course'], ['kind', 'Kind'], ['sec', 'Section'], ['who', 'Instructor'], ['days', 'Days'], ['time', 'Time'], ['room', 'Room'], ['seats', 'Seats']];
    var NOT_TEACHING = /^(supv|supervis|enrl)/i;   /* a supervisor or an enrollment assistant is listed on a section but is not in the room */
    var DAY_ORDER = 'MTWRFSU';
    var V = null, S = null;

    /* ---------- pure helpers (exported for tests as Cork.master.pure) ---------- */
    function deptOf(course) { var m = /^[A-Za-z]+/.exec(String(course || '')); return m ? m[0].toUpperCase() : ''; }
    /* 0 to 4: the 100, 200, 300 and 400 lanes, then 500 and up (grad) */
    function laneOf(course) { var n = sp.numberOf(course); return n >= 500 ? 4 : (n >= 100 ? Math.floor(n / 100) - 1 : 0); }
    /* "BIOL-K 103" -> "K103"; another subject keeps its name ("NSCI-N261") */
    function shortCode(course) { return String(course || '').replace(/^BIOL-/, '').replace(/\s+/g, ''); }
    function lastName(n) { return String(n || '').trim().split(/\s+/).pop(); }
    function teaches(role) { return !(role && NOT_TEACHING.test(role)); }
    /* "TBA", "ARR", "Online" and an empty room are not a place two sections can fight over */
    function roomKey(r) {
      r = String(r || '').toUpperCase().replace(/\s+/g, '');
      return !r || /^(ROOM)?(TBA|TBD|ARR|ARRANGED|ONLINE|NA|N\/A|NONE)$/.test(r) ? '' : r;
    }
    function dayNames(days) { return DAY_ORDER.split('').filter(function (d) { return days.indexOf(d) >= 0; }); }
    function whyText(p) {
      var parts = [];
      if (p.rooms.length) { parts.push('same room (' + p.rooms.join(', ') + ')'); }
      if (p.who.length) { parts.push('same instructor (' + p.who.join(', ') + ')'); }
      return parts.join(' and ');
    }
    /* one collision as words: "BIOL-K 103 laboratory 0101 (class 20382), same room (SL 010), Mon Wed" */
    function entryText(e) {
      var o = e.other;
      return o.course + ' ' + sp.compInfo(sp.sx(o).comp).label.toLowerCase() + ' ' + o.section + ' (class ' + o.class_nbr + '), ' + whyText(e.p) + ', ' + Util.daysText(dayNames(e.p.days).join(''));
    }
    function flagText(entries) {
      return 'Collision: ' + entryText(entries[0]) + (entries.length > 1 ? ' and ' + Util.plural(entries.length - 1, 'more collision') : '');
    }
    /* Collisions over a whole term. Two sections collide when their meetings overlap in time on a day and they are in the same room. With withInstr
     * (the "Also show instructor overlaps" switch, off by default) an instructor listed as teaching one (not just supervising) who teaches the other at
     * that time counts too. Two sections that meet together (the same days, time and room, with a shared
     * instructor, or cross-listed under each other's number) are one class meeting, not a collision. Returns {pairs: [{a, b, days, rooms, who}],
     * by: {class_nbr: [{other, p}]}}. It is computed over every section, never the filtered ones, so an outline does not change with a filter. */
    function findCollisions(classes, withInstr) {
      var byDay = {}, pairs = {}, by = {};
      function teachers(c) { return (c.instructors || []).filter(function (i) { return i && i.name && teaches(i.role); }).map(function (i) { return i.name; }); }
      function anyone(c) { return (c.instructors || []).filter(function (i) { return i && i.name; }).map(function (i) { return Util.norm(i.name); }); }
      function crossListed(a, b) { return (a.combined_with || []).indexOf(b.course) >= 0 || (b.combined_with || []).indexOf(a.course) >= 0; }
      classes.forEach(function (c) {
        sp.sx(c).ms.forEach(function (m) {
          if (m.s === null) { return; }
          var e = m.e === null || m.e <= m.s ? m.s + 50 : m.e;
          m.days.forEach(function (d) { (byDay[d] = byDay[d] || []).push({ c: c, s: m.s, e: e, room: roomKey(m.room), raw: m.room }); });
        });
      });
      Object.keys(byDay).forEach(function (d) {
        var bl = byDay[d].sort(function (a, b) { return a.s - b.s || a.e - b.e; });
        for (var i = 0; i < bl.length; i++) {
          for (var j = i + 1; j < bl.length && bl[j].s < bl[i].e; j++) {
            var a = bl[i], b = bl[j];
            if (a.c === b.c) { continue; }
            var sameRoom = !!a.room && a.room === b.room, nb = teachers(b.c).map(Util.norm);
            var who = withInstr ? teachers(a.c).filter(function (n) { return nb.indexOf(Util.norm(n)) >= 0; }) : [];
            if (!sameRoom && !who.length) { continue; }
            var na = anyone(a.c), together = a.s === b.s && a.e === b.e && a.room === b.room && (anyone(b.c).some(function (n) { return na.indexOf(n) >= 0; }) || crossListed(a.c, b.c));
            if (together) { continue; }
            var k = [String(a.c.class_nbr), String(b.c.class_nbr)].sort().join('|'), p = pairs[k];
            if (!p) { p = pairs[k] = { a: a.c, b: b.c, days: [], rooms: [], who: [] }; }
            if (p.days.indexOf(d) < 0) { p.days.push(d); }
            if (sameRoom && p.rooms.indexOf(a.raw) < 0) { p.rooms.push(a.raw); }
            who.forEach(function (n) { if (p.who.indexOf(n) < 0) { p.who.push(n); } });
          }
        }
      });
      var list = Object.keys(pairs).map(function (k) { return pairs[k]; });
      list.forEach(function (p) {
        (by[String(p.a.class_nbr)] = by[String(p.a.class_nbr)] || []).push({ other: p.b, p: p });
        (by[String(p.b.class_nbr)] = by[String(p.b.class_nbr)] || []).push({ other: p.a, p: p });
      });
      return { pairs: list, by: by };
    }
    /* f = {q, subject, lane (null or 0..4), comp, days[], instr, coll}; every active condition must hold */
    function passes(c, f, collBy) {
      var x = sp.sx(c);
      if (f.subject && deptOf(c.course) !== f.subject) { return false; }
      if (f.lane !== null && f.lane !== undefined && laneOf(c.course) !== f.lane) { return false; }
      if (f.comp && x.comp !== f.comp) { return false; }
      if (f.instr && x.names.indexOf(f.instr) < 0) { return false; }
      if (f.days && f.days.length && !x.ms.some(function (m) { return m.days.some(function (d) { return f.days.indexOf(d) >= 0; }); })) { return false; }
      if (f.q && !(sp.matchQuery(c, f.q) || Util.norm(sp.roomText(c)).indexOf(Util.norm(f.q)) >= 0)) { return false; }
      if (f.coll && !(collBy && collBy[String(c.class_nbr)])) { return false; }
      return true;
    }
    function firstTime(c) { var m = sp.sx(c).ms.filter(function (q) { return q.s !== null; })[0]; return m ? m.s : null; }
    function courseKey(c) { var n = sp.numberOf(c.course); return sp.subjectOf(c.course) + ' ' + ('0000' + n).slice(-4) + ' ' + c.course; }
    function secKey(c) { return courseKey(c) + ' ' + c.section; }
    /* the sort value of one column for one section; null sorts last when ascending */
    function sortValue(c, key) {
      var x = sp.sx(c);
      switch (key) {
        case 'kind': return sp.compInfo(x.comp).order;
        case 'sec': return c.section;
        case 'who': return x.names.length ? lastName(x.names[0]).toLowerCase() : null;
        case 'days': return x.ms.length && x.ms[0].days.length ? x.ms[0].days.join('') : null;
        case 'time': return firstTime(c);
        case 'room': return sp.roomText(c) || null;
        case 'seats': return typeof c.cap === 'number' ? c.cap : null;
        default: return courseKey(c);
      }
    }
    function sortSections(list, key, dir) {
      return list.slice().sort(function (a, b) {
        var va = sortValue(a, key), vb = sortValue(b, key), r;
        if (va === null || vb === null) { r = va === vb ? 0 : (va === null ? 1 : -1); return dir < 0 ? -r : r; }   /* a missing value is last going up, first going down */
        r = va < vb ? -1 : va > vb ? 1 : 0;
        if (r) { return r * dir; }
        var ka = secKey(a), kb = secKey(b);
        return ka < kb ? -1 : ka > kb ? 1 : 0;
      });
    }
    /* the sections of one lane cell that meet together become one block: same course, kind, time, room and instructors */
    function mergeBlocks(list, together) {
      var out = [], by = {};
      list.slice().sort(function (a, b) { return secKey(a.c) < secKey(b.c) ? -1 : secKey(a.c) > secKey(b.c) ? 1 : 0; }).forEach(function (b) {
        if (!together) { out.push({ first: b, members: [b] }); return; }
        var x = sp.sx(b.c), k = [b.c.course, x.comp, b.s, b.e, roomKey(b.room), x.nameKey.join('|')].join('~');
        if (by[k]) { by[k].members.push(b); } else { by[k] = { first: b, members: [b] }; out.push(by[k]); }
      });
      return out;
    }
    /* time rows by day by lane: {rows: [start minutes], days: [{key, cells: {start: [lane -> groups]}}]} */
    function gridModel(wm, lanesOn, together) {
      var starts = {};
      var days = wm.days.map(function (d) {
        var cells = {};
        d.blocks.forEach(function (b) {
          var lane = lanesOn ? laneOf(b.c.course) : 0, row = cells[b.s] = cells[b.s] || [[], [], [], [], []];
          row[lane].push(b);
          starts[b.s] = 1;
        });
        Object.keys(cells).forEach(function (s) { cells[s] = cells[s].map(function (l) { return mergeBlocks(l, together); }); });
        return { key: d.key, cells: cells };
      });
      return { rows: Object.keys(starts).map(Number).sort(function (a, b) { return a - b; }), days: days };
    }
    /* what a term needs once: its collisions, subjects, kinds, lanes and instructor names */
    function prepare(t) {
      if (t._mg) { return t._mg; }
      var depts = {}, comps = {}, lanes = {}, names = {};
      t.classes.forEach(function (c) {
        var x = sp.sx(c), d = deptOf(c.course);
        if (d) { depts[d] = (depts[d] || 0) + 1; }
        comps[x.comp] = 1; lanes[laneOf(c.course)] = 1;
        x.names.forEach(function (n) { names[n] = 1; });
      });
      t._mg = {
        coll: findCollisions(t.classes),
        depts: Object.keys(depts).sort(function (a, b) { return depts[b] - depts[a] || (a < b ? -1 : 1); }),
        comps: Object.keys(comps).sort(function (a, b) { return sp.compInfo(a).order - sp.compInfo(b).order; }),
        lanes: Object.keys(lanes).map(Number).sort(),
        names: Object.keys(names).sort(function (a, b) { var la = lastName(a).toLowerCase(), lb = lastName(b).toLowerCase(); return la < lb ? -1 : la > lb ? 1 : (a < b ? -1 : 1); })
      };
      return t._mg;
    }
    /* the collisions the board is showing: room overlaps only, or room and instructor overlaps when the switch is on (computed once per term, on first use) */
    function collOf() {
      if (!S.withInstr) { return V.pre.coll; }
      return V.pre.collI || (V.pre.collI = findCollisions(V.t.classes, true));
    }
    function freshState(t, pre) {
      /* the board opens on BIOL when the term has any BIOL section */
      return { term: t.code, q: '', subject: pre.depts.indexOf('BIOL') >= 0 ? 'BIOL' : '', lane: null, comp: '', days: [], instr: '', coll: false, withInstr: false,
        together: true, view: 'lanes', show: 'room', list: 'all', size: 25, page: 0, sort: 'course', dir: 1, chips: false };
    }
    function isFiltering() { return !!(S.q || S.subject || S.lane !== null || S.comp || S.days.length || S.instr || S.coll); }
    function filterCount() { return (S.q ? 1 : 0) + (S.subject ? 1 : 0) + (S.lane !== null ? 1 : 0) + (S.comp ? 1 : 0) + (S.days.length ? 1 : 0) + (S.instr ? 1 : 0) + (S.coll ? 1 : 0); }

    /* ---------- small builders ---------- */
    function pill(text, on, pick, extra) {
      return h('button', { type: 'button', 'class': 'mg-pill', 'aria-pressed': 'false', onclick: pick, 'data-key': extra || null }, text);
    }
    function fgroup(label, kids, id) {
      return h('div', { 'class': 'mg-fg', role: 'group', 'aria-label': label, id: id || null }, [h('span', { 'class': 'mg-fl', 'aria-hidden': 'true', text: label }), kids]);
    }
    function dayName(k) { var i = Util.dayInfo(k); return i ? i[1] : k; }
    function sectionsText(members) {
      var secs = members.map(function (m) { return m.c.section; });
      return secs.length > 6 ? secs.slice(0, 6).join(', ') + ' and ' + (secs.length - 6) + ' more' : secs.join(', ');
    }
    function trigger(c) {
      var n = String(c.class_nbr);
      return document.querySelector('.mg-b[data-nbrs~="' + n + '"], .mgc[data-nbr="' + n + '"], .mg-tbl tr[data-nbr="' + n + '"] .mg-rowbtn');
    }
    /* the note above the drawer's facts: why the section is outlined, and the sections that meet together with it */
    function drawerNote(c, pick, group) {
      var entries = collOf().by[String(c.class_nbr)] || [], kids = [];
      if (entries.length) {
        kids.push(h('div', { 'class': 'mg-dnote' }, [h('b', { text: 'Collision' }), h('p', { 'class': 'mg-dn1', text: 'This section overlaps another one at the same time:' }),
          h('ul', null, entries.map(function (e) { return h('li', { text: entryText(e) }); }))]));
      }
      var mates = group ? group.members.map(function (m) { return m.c; }).filter(function (o) { return o !== c; }) : [];
      if (mates.length) {
        kids.push(h('div', { 'class': 'mg-dnote mates' }, [h('b', { text: 'Meets together with ' + Util.plural(mates.length, 'other section') }),
          h('p', { 'class': 'mg-dn1', text: 'Same course, days, time, room and instructor, so the grid shows them as one block.' }),
          h('ul', { 'class': 'mg-mates' }, mates.map(function (o) {
            return h('li', null, [h('button', { type: 'button', 'class': 'linkbtn', 'data-mate': String(o.class_nbr), 'aria-label': 'Open ' + sp.sectionLabel(o), onclick: function () { pick(o); } }, 'Section ' + o.section + ', class ' + o.class_nbr)]);
          }))]));
      }
      return kids.length ? h('div', { 'class': 'mg-dnotes' }, kids) : null;
    }
    function openSection(c, group) {
      Detail.open(c, { note: function (cc, pick) { return drawerNote(cc, pick, group); }, returnTo: trigger });
    }

    /* ---------- the grid ---------- */
    function blockNode(g, dayKey) {
      var b = g.first, c = b.c, x = sp.sx(c), info = sp.compInfo(x.comp), n = g.members.length, nbrs = g.members.map(function (m) { return String(m.c.class_nbr); });
      var flagged = g.members.filter(function (m) { return collOf().by[String(m.c.class_nbr)]; })[0], who = x.names.join(', ');
      var when = dayName(dayKey) + ' ' + Util.fmtTime(b.s) + ' to ' + Util.fmtTime(b.e);
      var label = (n > 1 ? c.course + ' ' + info.label.toLowerCase() + ', ' + n + ' sections that meet together (' + sectionsText(g.members) + ')' : sp.sectionLabel(c)) +
        ', ' + when + (b.room ? ', ' + b.room : '') + (who ? ', ' + who : '') + (flagged ? '. ' + flagText(collOf().by[String(flagged.c.class_nbr)]) : '');
      var third = S.show === 'who' ? x.names.map(lastName).join(', ') : (S.show === 'end' ? 'to ' + Util.fmtTime(b.e).replace(' ', '') : (b.room || ''));
      return h('button', { type: 'button', 'class': 'mg-b k-' + x.comp + (flagged ? ' coll' : '') + (n > 1 ? ' multi' : ''), 'data-nbrs': nbrs.join(' '), 'data-key': 'blk:' + dayKey + ':' + nbrs[0],
        title: label, 'aria-label': label, onclick: function () { openSection(c, g); } }, [
        h('span', { 'class': 'mg-n', text: shortCode(c.course) }),
        h('span', { 'class': 'mg-k', text: n > 1 ? x.comp + ' x' + n : x.comp + ' ' + c.section }),
        third ? h('span', { 'class': 'mg-x', text: third }) : null,
        flagged ? h('i', { 'class': 'mg-flag', 'aria-hidden': 'true', text: '!' }) : null]);
    }
    function gridNode(wm) {
      var lanesOn = S.view === 'lanes', gm = gridModel(wm, lanesOn, S.together), D = gm.days.length;
      var grid = h('div', { 'class': 'mg-grid' + (lanesOn ? '' : ' flat'), style: '--days:' + D });
      var head = h('div', { 'class': 'mg-hrow' }, [h('div', { 'class': 'mg-corner', 'aria-hidden': 'true' })]);
      gm.days.forEach(function (d) {
        head.appendChild(h('div', { 'class': 'mg-dh', 'aria-hidden': 'true' }, [h('b', { text: dayName(d.key) }),
          lanesOn ? h('div', { 'class': 'mg-keys' }, LANES.map(function (l, i) { return h('span', { 'class': 'lkey l' + (i + 1), text: l[1] }); })) : null]));
      });
      grid.appendChild(head);
      gm.rows.forEach(function (s) {
        var row = h('div', { 'class': 'mg-row' }, [h('div', { 'class': 'mg-time', text: Util.fmtTime(s) })]);
        gm.days.forEach(function (d) {
          var cell = d.cells[s], el = h('div', { 'class': 'mg-cell' + (lanesOn ? '' : ' flat') });
          if (cell) {
            if (lanesOn) { cell.forEach(function (groups) { el.appendChild(h('div', { 'class': 'mg-lane' }, groups.map(function (g) { return blockNode(g, d.key); }))); }); }
            else { cell[0].forEach(function (g) { el.appendChild(blockNode(g, d.key)); }); }
          } else if (lanesOn) { for (var i = 0; i < 5; i++) { el.appendChild(h('div', { 'class': 'mg-lane' })); } }
          row.appendChild(el);
        });
        grid.appendChild(row);
      });
      return h('div', { 'class': 'mg-scroll', tabindex: '0', role: 'region', 'aria-label': 'Weekly schedule grid, ' + gm.days.map(function (d) { return dayName(d.key); }).join(', ') + '. Scrolls in both directions.' }, [grid]);
    }
    function chipNode(c) {
      var x = sp.sx(c), n = String(c.class_nbr), info = sp.compInfo(x.comp), full = sp.sectionLabel(c) + ', ' + sp.whenText(c) + (x.names.length ? ', ' + x.names.join(', ') : '');
      return h('li', null, [h('button', { type: 'button', 'class': 'mgc k-' + x.comp, 'data-nbr': n, 'data-key': 'chip:' + n, title: full, 'aria-label': full, onclick: function () { openSection(c, null); } },
        shortCode(c.course) + ' ' + x.comp + ' ' + c.section)]);
    }

    /* ---------- the table ---------- */
    function rowNode(c) {
      var x = sp.sx(c), n = String(c.class_nbr), info = sp.compInfo(x.comp), room = sp.roomText(c), flagged = collOf().by[n];
      var days = x.ms.length && x.ms[0].days.length ? Util.daysText(x.ms[0].days.join('')) : '';
      var m0 = x.ms.filter(function (q) { return q.s !== null; })[0], time = m0 ? Util.fmtTime(m0.s) + (m0.e !== null ? ' to ' + Util.fmtTime(m0.e) : '') : 'No set time';
      var seats = typeof c.cap === 'number' ? (typeof c.enrolled === 'number' ? c.enrolled + ' / ' + c.cap : String(c.cap)) : '';
      var btn = h('button', { type: 'button', 'class': 'mg-rowbtn', 'data-key': 'row:' + n, 'aria-label': 'Details for ' + sp.sectionLabel(c) + (flagged ? '. ' + flagText(flagged) : ''), onclick: function (ev) { ev.stopPropagation(); openSection(c, null); } }, c.course);
      var tr = h('tr', { 'data-nbr': n, 'class': flagged ? 'coll' : null, onclick: function () { openSection(c, null); } }, [
        h('td', null, [btn, flagged ? h('span', { 'class': 'tag coll', text: 'Collision' }) : null, h('div', { 'class': 'mg-ttl', text: sp.titleCase(c.topic || c.title) })]),
        h('td', null, [h('span', { 'class': 'ctag k-' + x.comp, text: info.label })]),
        h('td', { 'class': 'mono', text: c.section }),
        h('td', { text: x.names.join(', ') || 'None listed' }),
        h('td', { text: days || 'None' }),
        h('td', { text: time }),
        h('td', { text: room || 'None' }),
        h('td', { 'class': 'num', text: seats })]);
      return tr;
    }

    /* ---------- the page ---------- */
    function build(t, pre) {
      var info = Data.termInfo(State.term), label = info ? info.label : t.code, els = {}, ctl = { pills: [] };
      V = { t: t, pre: pre, els: els, ctl: ctl, tmr: null };
      function reg(btn, on) { ctl.pills.push({ el: btn, on: on }); return btn; }
      function changed(keepPage) { if (!keepPage) { S.page = 0; } paint(); sync(); }

      /* head */
      var asOf = t.sis_as_of ? 'BigBoard · as of ' + Util.fmtDate(t.sis_as_of) : '';
      var head = UI.note({ cls: 'mg-head', tag: 'header' }, [
        h('span', { 'class': 'mg-kick', text: 'Biology' }),
        h('div', { 'class': 'mg-titleline' }, [h('h1', { id: 'page-title', text: 'Master schedule' }), h('span', { 'class': 'mg-sub', text: label + ' · every section on the weekly board' }),
          h('div', { 'class': 'mg-acts mg-noprint' }, [UI.link({ href: Router.href('rooms'), text: 'Open rooms', cls: 'mg-rooms' }),
            UI.btn({ text: 'Print', cls: 'mg-print', onclick: function () { window.print(); } })])]),
        asOf ? h('span', { 'class': 'mg-asof', text: asOf }) : null]);

      /* tiles */
      els.tSections = h('span', { 'class': 'vl' }); els.tSectionsTx = h('span', { 'class': 'tx' });
      els.tColl = h('span', { 'class': 'vl' }); els.tCollTx = h('span', { 'class': 'tx' }); els.tDepts = h('span', { 'class': 'vl' }); els.tDeptsTx = h('span', { 'class': 'tx' });
      els.tUntimed = h('span', { 'class': 'vl' });
      var tiles = h('ul', { 'class': 'mg-tiles', 'aria-label': 'Summary of what is on the board' }, [
        h('li', { 'class': 'mg-tile blue' }, [h('span', { 'class': 'lb', text: 'Sections' }), els.tSections, els.tSectionsTx]),
        h('li', { 'class': 'mg-tile red' }, [h('span', { 'class': 'lb', text: 'Collisions' }), els.tColl, els.tCollTx]),
        h('li', { 'class': 'mg-tile blue' }, [h('span', { 'class': 'lb', text: 'Subjects' }), els.tDepts, els.tDeptsTx]),
        h('li', { 'class': 'mg-tile yel' }, [h('button', { type: 'button', 'class': 'mg-tilebtn', 'data-key': 'untimed', onclick: function () { S.list = 'untimed'; S.page = 0; paint(); sync(); els.tblHead.focus(); els.tblHead.scrollIntoView({ block: 'start' }); } },
          [h('span', { 'class': 'lb', text: 'No set time' }), els.tUntimed, h('span', { 'class': 'tx', text: 'Arranged or online. List them' })])])]);

      /* filters */
      els.q = h('input', { type: 'search', id: 'mg-q', autocomplete: 'off', placeholder: 'Course, instructor, room', 'aria-label': 'Search courses, instructors or rooms',
        oninput: function () { window.clearTimeout(V.tmr); V.tmr = window.setTimeout(function () { S.q = els.q.value.trim(); changed(); }, 140); } });
      var subj = [reg(pill('All', 0, function () { S.subject = ''; changed(); }, 'subj:'), function () { return !S.subject; })].concat(pre.depts.map(function (d) {
        return reg(pill(d, 0, function () { S.subject = d; changed(); }, 'subj:' + d), function () { return S.subject === d; });
      }));
      var lv = [reg(pill('All', 0, function () { S.lane = null; changed(); }, 'level:'), function () { return S.lane === null; })].concat(pre.lanes.map(function (l) {
        return reg(pill(LEVEL_PILLS[l], 0, function () { S.lane = l; changed(); }, 'level:' + l), function () { return S.lane === l; });
      }));
      var kinds = [reg(pill('All', 0, function () { S.comp = ''; changed(); }, 'kind:'), function () { return !S.comp; })].concat(pre.comps.map(function (k) {
        return reg(pill(sp.compInfo(k).label, 0, function () { S.comp = k; changed(); }, 'kind:' + k), function () { return S.comp === k; });
      }));
      var days = DAY_ORDER.split('').map(function (d) {
        return reg(pill(dayName(d), 0, function () { var i = S.days.indexOf(d); if (i >= 0) { S.days.splice(i, 1); } else { S.days.push(d); } changed(); }, 'day:' + d), function () { return S.days.indexOf(d) >= 0; });
      });
      els.instr = h('select', { id: 'mg-instr', 'class': 'mg-sel', onchange: function () { S.instr = els.instr.value; changed(); } },
        [h('option', { value: '', text: 'All instructors' })].concat(pre.names.map(function (n) { return h('option', { value: n, text: n }); })));
      var views = [['lanes', 'By level'], ['flat', 'One column']].map(function (v) { return reg(pill(v[1], 0, function () { S.view = v[0]; changed(true); }, 'view:' + v[0]), function () { return S.view === v[0]; }); });
      var tog = [[true, 'Combined'], [false, 'Separate']].map(function (v) { return reg(pill(v[1], 0, function () { S.together = v[0]; changed(true); }, 'together:' + v[0]), function () { return S.together === v[0]; }); });
      var shows = SHOW.map(function (v) { return reg(pill(v[1], 0, function () { S.show = v[0]; changed(true); }, 'show:' + v[0]), function () { return S.show === v[0]; }); });
      els.collOnly = reg(pill('Collisions only', 0, function () { S.coll = !S.coll; changed(); }, 'coll'), function () { return S.coll; });
      /* off by default: a collision is two sections in one room at one time; this adds a teacher in two places at once */
      els.collInstr = reg(pill('Also show instructor overlaps', 0, function () { S.withInstr = !S.withInstr; changed(true); }, 'collinstr'), function () { return S.withInstr; });
      els.clear = h('button', { type: 'button', 'class': 'linkbtn mg-clear', 'data-key': 'clear', onclick: function () { clearFilters(); } }, 'Clear filters');
      /* on a phone the filter rows fold away behind one Filters button (the search box stays); elsewhere they are always open */
      var phone = !!(window.matchMedia && window.matchMedia('(max-width: 560px)').matches);
      els.fcount = h('span', { 'class': 'mg-fcount' });
      els.ftog = h('button', { type: 'button', 'class': 'btn sm mg-ftog', 'data-key': 'filters', 'aria-expanded': String(!phone), 'aria-controls': 'mg-fbody', onclick: function () {
        var open = els.filters.classList.toggle('open'); els.ftog.setAttribute('aria-expanded', String(open)); } }, [UI.icon('filter', 18), 'Filters ', els.fcount]);
      els.fbody = h('div', { 'class': 'mg-fbody', id: 'mg-fbody' }, [
        h('div', { 'class': 'mg-frow' }, [fgroup('Subject', subj, 'mg-subject'), fgroup('Level', lv, 'mg-level')]),
        h('div', { 'class': 'mg-frow' }, [fgroup('Kind', kinds, 'mg-kind'), fgroup('Days', days, 'mg-days'), h('div', { 'class': 'mg-fg' }, [h('label', { 'class': 'mg-fl', 'for': 'mg-instr', text: 'Instructor' }), els.instr])]),
        h('div', { 'class': 'mg-frow' }, [fgroup('View', views), fgroup('Sections that meet together', tog), fgroup('Show on blocks', shows), els.collOnly, els.collInstr, els.clear])]);
      var filters = els.filters = h('div', { 'class': 'mg-filters mg-noprint' + (phone ? '' : ' open') }, [
        h('div', { 'class': 'mg-frow mg-searchrow' }, [h('div', { 'class': 'mg-fg' }, [h('label', { 'class': 'mg-fl', 'for': 'mg-q', text: 'Search' }), els.q]), els.ftog]), els.fbody]);

      /* the grid card */
      els.status = h('span', { 'class': 'mg-status', role: 'status' });
      els.gridBody = h('div', { 'class': 'mg-gridbody' });
      els.legend = h('div', { 'class': 'mg-legendbox' });
      els.offTitle = h('h3', { 'class': 'lhead', id: 'mg-offgrid' });
      els.chips = h('ul', { 'class': 'mg-chips', 'aria-labelledby': 'mg-offgrid' });
      els.chipMore = h('button', { type: 'button', 'class': 'btn sm mg-more', 'data-key': 'chipmore', 'aria-expanded': 'false', onclick: function () { S.chips = !S.chips; paintChips(); } });
      els.off = h('div', { 'class': 'mg-off' }, [els.offTitle, els.chips, els.chipMore]);
      var gridCard = UI.note({ cls: 'mg-card', id: 'mg-grid' }, [
        h('div', { 'class': 'mg-cardhead' }, [h('h2', { id: 'mg-grid-h', text: 'Weekly grid' }), h('span', { 'class': 'mono mg-term', text: label }), els.status]),
        filters, els.gridBody, els.legend, els.off]);
      gridCard.setAttribute('aria-labelledby', 'mg-grid-h');

      /* the table card */
      els.tblCount = h('span', { 'class': 'mono mg-count' });
      els.tblHead = h('h2', { id: 'mg-all-h', tabindex: '-1' }, ['All sections ', els.tblCount]);
      var listBtns = [['all', 'All sections'], ['untimed', 'No set time']].map(function (v) { return reg(pill(v[1], 0, function () { S.list = v[0]; changed(); }, 'list:' + v[0]), function () { return S.list === v[0]; }); });
      var sizeBtns = SIZES.map(function (n) { return reg(pill(String(n), 0, function () { S.size = n; changed(); }, 'size:' + n), function () { return S.size === n; }); });
      els.thead = h('tr', null, COLS.map(function (col) {
        var th = h('th', { scope: 'col', 'aria-sort': 'none', 'data-col': col[0] }, [h('button', { type: 'button', 'data-key': 'sort:' + col[0], onclick: function () {
          if (S.sort === col[0]) { S.dir = -S.dir; } else { S.sort = col[0]; S.dir = 1; }
          S.page = 0; paintTable(); UI.announce('Sorted by ' + col[1] + ', ' + (S.dir > 0 ? 'ascending' : 'descending') + '.'); els.thead.querySelector('[data-col="' + col[0] + '"] button').focus();
        } }, col[1])]);
        return th;
      }));
      els.tbody = h('tbody');
      var table = h('table', { 'class': 'mg-tbl' }, [h('caption', { 'class': 'sr-only', text: 'All sections shown, sortable by column' }), h('thead', null, [els.thead]), els.tbody]);
      els.tblEmpty = h('p', { 'class': 'mg-empty', role: 'status' });
      els.pageText = h('span', { 'class': 'mg-pagetext', role: 'status' });
      els.prev = h('button', { type: 'button', 'class': 'btn sm', 'data-key': 'prev', 'aria-disabled': 'true', onclick: function () { if (S.page > 0) { S.page -= 1; paintTable(); } } }, 'Previous');
      els.next = h('button', { type: 'button', 'class': 'btn sm', 'data-key': 'next', 'aria-disabled': 'true', onclick: function () { if (S.page < V.pages - 1) { S.page += 1; paintTable(); } } }, 'Next');
      var tblCard = UI.note({ cls: 'mg-card mg-tblcard', id: 'all-sections' }, [
        h('div', { 'class': 'mg-cardhead' }, [els.tblHead, h('div', { 'class': 'mg-fg mg-noprint' }, [h('span', { 'class': 'mg-fl', 'aria-hidden': 'true', text: 'List' }), h('div', { 'class': 'mg-segs', role: 'group', 'aria-label': 'Which sections to list' }, listBtns)]),
          h('div', { 'class': 'mg-fg mg-noprint' }, [h('span', { 'class': 'mg-fl', 'aria-hidden': 'true', text: 'Rows' }), h('div', { 'class': 'mg-segs', role: 'group', 'aria-label': 'Rows per page' }, sizeBtns)])]),
        h('div', { 'class': 'mg-tblwrap', tabindex: '0', role: 'region', 'aria-label': 'All sections table. Scrolls sideways on a small screen.' }, [table]), els.tblEmpty,
        h('div', { 'class': 'mg-pager mg-noprint' }, [els.pageText, els.prev, els.next])]);
      tblCard.setAttribute('aria-labelledby', 'mg-all-h');

      V.nodes = [UI.back('#/', 'Back to the menu'), head, tiles, gridCard, tblCard];
      return V;
    }
    function clearFilters() {
      S.q = ''; S.subject = ''; S.lane = null; S.comp = ''; S.days = []; S.instr = ''; S.coll = false; S.page = 0;
      V.els.q.value = ''; V.els.instr.value = '';
      paint(); sync();
    }
    function sync() {
      V.ctl.pills.forEach(function (p) { p.el.setAttribute('aria-pressed', String(!!p.on())); });
      V.els.clear.hidden = !isFiltering();
      V.els.fcount.textContent = filterCount() ? '(' + filterCount() + ' on)' : '';
      V.els.thead.querySelectorAll('th').forEach(function (th) {
        th.setAttribute('aria-sort', th.getAttribute('data-col') === S.sort ? (S.dir > 0 ? 'ascending' : 'descending') : 'none');
      });
    }

    /* ---------- painting ---------- */
    function legendNode(shown) {
      var kinds = {}; shown.forEach(function (c) { kinds[sp.sx(c).comp] = 1; });
      var items = Object.keys(kinds).sort(function (a, b) { return sp.compInfo(a).order - sp.compInfo(b).order; }).map(function (k) {
        return h('li', null, [h('i', { 'class': 'sw k-' + k, 'aria-hidden': 'true' }), sp.compInfo(k).label]);
      });
      items.push(h('li', { 'class': 'mg-lcoll' }, [h('i', { 'class': 'mg-flagkey', 'aria-hidden': 'true', text: '!' }), S.withInstr ? 'Collision: same room or same instructor (red outline)' : 'Collision: same room (red outline)']),
        h('li', null, [h('b', { 'class': 'mono', text: 'x3' }), 'Sections that meet together, shown as one block']));
      return [h('ul', { 'class': 'legend mg-legend', 'aria-label': 'Key to the grid' }, items),
        h('p', { 'class': 'hint mg-explain' }, 'A red outline with a ! marks a collision: the section overlaps another one in time and is in the same room. ' +
          (S.withInstr ? 'With "Also show instructor overlaps" on, a section whose instructor teaches another section at the same time is outlined too, and an instructor listed only as supervisor is not counted. '
            : 'Instructor overlaps are left out unless you turn on "Also show instructor overlaps". ') +
          'Sections that meet together (same days, time, room and instructor) are not collisions. Weekend columns show only when a section meets then.')];
    }
    function paintChips() {
      var list = V.untimed, els = V.els, over = list.length > CHIP_LIMIT, shownList = S.chips || !over ? list : list.slice(0, CHIP_LIMIT);
      Util.clear(els.chips);
      shownList.slice().sort(function (a, b) { return secKey(a) < secKey(b) ? -1 : 1; }).forEach(function (c) { els.chips.appendChild(chipNode(c)); });
      els.off.hidden = !list.length;
      els.offTitle.textContent = 'No set time (online / arranged) (' + list.length + ')';
      els.chipMore.hidden = !over;
      els.chipMore.setAttribute('aria-expanded', String(S.chips));
      els.chipMore.textContent = S.chips ? 'Show fewer' : 'Show all ' + list.length;
    }
    function paintTable() {
      var els = V.els, list = S.list === 'untimed' ? V.untimed : V.shown, sorted = sortSections(list, S.sort, S.dir), pages = Math.max(1, Math.ceil(sorted.length / S.size));
      if (S.page >= pages) { S.page = pages - 1; }
      var from = S.page * S.size, rows = sorted.slice(from, from + S.size);
      Util.clear(els.tbody);
      rows.forEach(function (c) { els.tbody.appendChild(rowNode(c)); });
      els.tblCount.textContent = '(' + sorted.length + ')';
      els.tblEmpty.textContent = sorted.length ? '' : (S.list === 'untimed' ? 'No sections without a set time match these filters.' : 'No sections match these filters.');
      els.tblEmpty.hidden = !!sorted.length;
      els.pageText.textContent = sorted.length ? 'Showing ' + (from + 1) + ' to ' + (from + rows.length) + ' of ' + sorted.length + (pages > 1 ? ', page ' + (S.page + 1) + ' of ' + pages : '') : '';
      els.prev.setAttribute('aria-disabled', String(S.page <= 0));
      els.next.setAttribute('aria-disabled', String(S.page >= pages - 1));
      V.pages = pages;
      sync();
    }
    function paint() {
      var els = V.els, t = V.t;
      V.shown = t.classes.filter(function (c) { return passes(c, S, collOf().by); });
      var wm = sp.weekModel(V.shown), placed = {};
      wm.days.forEach(function (d) { d.blocks.forEach(function (b) { placed[String(b.c.class_nbr)] = 1; }); });
      V.untimed = wm.extra;
      var onGrid = Object.keys(placed).length, flagged = V.shown.filter(function (c) { return collOf().by[String(c.class_nbr)]; }).length;
      var depts = {}; V.shown.forEach(function (c) { var d = deptOf(c.course); if (d) { depts[d] = 1; } });
      els.tSections.textContent = String(V.shown.length);
      els.tSectionsTx.textContent = isFiltering() ? 'Matching your filters' : 'Every section this term';
      els.tColl.textContent = String(flagged);
      els.tCollTx.textContent = S.withInstr ? 'Sections that overlap in the same room or for the same instructor, outlined in red' : 'Sections that overlap in the same room, outlined in red';
      els.tDepts.textContent = String(Object.keys(depts).length);
      els.tDeptsTx.textContent = Object.keys(depts).sort().join(', ') || 'None';
      els.tUntimed.textContent = String(wm.extra.length);
      els.status.textContent = Util.plural(onGrid, 'section') + ' on the grid';
      Util.clear(els.gridBody); Util.clear(els.legend);
      if (!V.shown.length) {
        els.gridBody.appendChild(h('div', { 'class': 'mg-none' }, [h('p', { text: 'No sections match these filters.' }), h('button', { type: 'button', 'class': 'btn', 'data-key': 'clear2', onclick: clearFilters }, 'Clear filters')]));
      } else if (!onGrid) {
        els.gridBody.appendChild(h('p', { 'class': 'hint mg-none', text: 'None of these sections has a set meeting time, so there is no week to draw. They are listed below.' }));
      } else {
        els.gridBody.appendChild(gridNode(wm));
      }
      Util.append(els.legend, V.shown.length ? legendNode(V.shown) : null);
      paintChips();
      paintTable();
    }

    var BOARD = { title: 'Master schedule', render: function (ctx) {
      var t = ctx.term;
      if (!t) { throw new Error('The schedule for this term did not load.'); }
      var pre = prepare(t);
      S = freshState(t, pre);
      if (!t.classes.length) {
        var info = ctx.termInfo, label = info ? info.label : t.code;
        return [UI.back('#/', 'Back to the menu'), UI.note({ cls: 'mg-head', tag: 'header' }, [h('span', { 'class': 'mg-kick', text: 'Biology' }), h('div', { 'class': 'mg-titleline' }, [h('h1', { id: 'page-title', text: 'Master schedule' }), h('span', { 'class': 'mg-sub', text: label }),
          h('div', { 'class': 'mg-acts' }, [UI.link({ href: Router.href('rooms'), text: 'Open rooms', cls: 'mg-rooms' })])])]),
          UI.note({ cls: 'mg-card mg-nodata', pin: true }, [h('h2', { text: 'No classes are published for ' + label + ' yet' }), h('p', { text: 'There is nothing to show on the weekly board. Pick another term in the Term list at the top.' })])];
      }
      build(t, pre);
      paint(); sync();
      return V.nodes;
    } };
    Boards.register('master', BOARD);

    return { state: function () { return S ? JSON.parse(JSON.stringify(S)) : null; },
      pure: { deptOf: deptOf, laneOf: laneOf, shortCode: shortCode, teaches: teaches, roomKey: roomKey, findCollisions: findCollisions, passes: passes, sortSections: sortSections, mergeBlocks: mergeBlocks, gridModel: gridModel, entryText: entryText } };
  })();

  /* ======================================================================= 11j  ROOMS */
  /* Rooms & labs, #/rooms: where classes meet and which rooms are free. A "just looking" board: nothing here goes in the cart, and nothing can be
   * booked, edited, corrected or saved. It reads the term file's room_week (department rooms: a course code or "Reserved" per block) and free_index
   * (every campus room BigBoard knows: busy spans only, so those cells say "Reserved"), plus manifest.rooms (kind, seats, fume hoods).
   * Time is drawn to scale (not as start-time rows: classes start at 1:30 PM as well as on the hour), and one half-open overlap test drives the
   * grid cells, the hours count, the free times and the "free at" filter. "Not published" (no room data in the term file at all) is told apart
   * from "nothing scheduled" (the room is listed and has no blocks). */
  var Rooms = (function () {
    var WEEK = ['M', 'T', 'W', 'R', 'F', 'S', 'U'];
    var DAY_LONG = { M: 'Monday', T: 'Tuesday', W: 'Wednesday', R: 'Thursday', F: 'Friday', S: 'Saturday', U: 'Sunday' };
    var DAY_SHORT = { M: 'Mon', T: 'Tue', W: 'Wed', R: 'Thu', F: 'Fri', S: 'Sat', U: 'Sun' };
    var WEEKDAYS = ['M', 'T', 'W', 'R', 'F'];
    var OPEN_LO = 7 * 60, OPEN_HI = 21 * 60;              /* the hours a room can be asked for: 7:00 AM to 9:00 PM */
    var MIN_GAP = 30;                                      /* a free gap shorter than this is only a passing period */
    var TYPES = { wet_lab: 'Wet lab', dry_lab: 'Dry lab', lecture: 'Lecture room', seminar: 'Seminar room', computer: 'Computer lab', lab: 'Teaching lab', other: 'Room' };
    var SEAT_STEPS = [20, 30, 40, 60, 100, 200];
    var PAGE = 24;                                         /* campus rooms are listed this many at a time */
    var V = null, S = null;

    /* ---------- pure helpers (exported for tests as Cork.rooms.pure) ---------- */
    function typeLabel(t) {
      t = String(t || '');
      if (TYPES[t]) { return TYPES[t]; }
      return t ? t.charAt(0).toUpperCase() + t.slice(1).replace(/_/g, ' ') : 'Room';
    }
    /* two spans [s, e) overlap when each starts before the other ends: back to back (9:50 to 10:00) is not an overlap */
    function overlap(s1, e1, s2, e2) { return s1 < e2 && s2 < e1; }
    /* room_week blocks ({days: "MW", start, end, label}) -> one use per day: {day, s, e, label}; a block with no usable time is dropped */
    function expand(blocks) {
      var out = [];
      (blocks || []).forEach(function (b) {
        var s = Util.toMin(b.start), e = Util.toMin(b.end);
        if (s === null || e === null || e <= s) { return; }
        Util.dayList(b.days).forEach(function (d) { out.push({ day: d, s: s, e: e, label: b.label || 'Reserved', anon: false }); });
      });
      return out;
    }
    function byTime(a, b) { return (WEEK.indexOf(a.day) - WEEK.indexOf(b.day)) || (a.s - b.s) || (a.e - b.e); }
    /* the parts of [s, e) that the covering spans do not cover */
    function subtract(s, e, covers) {
      var pieces = [[s, e]];
      covers.forEach(function (c) {
        var next = [];
        pieces.forEach(function (p) {
          if (!overlap(p[0], p[1], c.s, c.e)) { next.push(p); return; }
          if (p[0] < c.s) { next.push([p[0], c.s]); }
          if (c.e < p[1]) { next.push([c.e, p[1]]); }
        });
        pieces = next;
      });
      return pieces;
    }
    /* every use of one room in a term: labelled blocks from room_week, plus busy spans from free_index that no labelled block already accounts for
     * (another department's class: BigBoard knows the time, not the course, so the cell says "Reserved") */
    function usesFor(term, id) {
      var uses = expand(((term && term.room_week) || {})[id]), busy = (((term && term.free_index) || {}).busy || {})[id] || [];
      var labelled = uses.slice();
      busy.forEach(function (b) {
        var d = Util.dayList(b[0])[0], s = Number(b[1]), e = Number(b[2]);
        if (!d || !(e > s)) { return; }
        subtract(s, e, labelled.filter(function (u) { return u.day === d; })).forEach(function (p) { uses.push({ day: d, s: p[0], e: p[1], label: 'Reserved', anon: true }); });
      });
      /* identical blocks (the same course, days and time listed twice) are one use */
      var seen = {};
      return uses.filter(function (u) { var k = u.day + '|' + u.s + '|' + u.e + '|' + u.label + '|' + u.anon; if (seen[k]) { return false; } seen[k] = 1; return true; }).sort(byTime);
    }
    /* a room is free for the whole window on every one of these days when no use overlaps it */
    function isFree(uses, days, s, e) {
      return !uses.some(function (u) { return days.indexOf(u.day) >= 0 && overlap(u.s, u.e, s, e); });
    }
    function union(uses) {
      var spans = uses.map(function (u) { return [u.s, u.e]; }).sort(function (a, b) { return a[0] - b[0]; }), out = [];
      spans.forEach(function (p) { if (out.length && p[0] <= out[out.length - 1][1]) { out[out.length - 1][1] = Math.max(out[out.length - 1][1], p[1]); } else { out.push([p[0], p[1]]); } });
      return out;
    }
    function hoursIn(uses) {
      var total = 0;
      WEEK.forEach(function (d) { union(uses.filter(function (u) { return u.day === d; })).forEach(function (p) { total += p[1] - p[0]; }); });
      return total / 60;
    }
    /* the gaps in one day between lo and hi (minutes) that are at least MIN_GAP long */
    function freeWindows(uses, day, lo, hi) {
      var out = [], at = lo;
      union(uses.filter(function (u) { return u.day === day; })).forEach(function (p) {
        if (p[0] > at && p[0] - at >= MIN_GAP) { out.push([at, Math.min(p[0], hi)]); }
        at = Math.max(at, p[1]);
      });
      if (hi - at >= MIN_GAP) { out.push([at, hi]); }
      return out.filter(function (w) { return w[1] > w[0]; });
    }
    /* side-by-side lanes for uses that overlap each other in one day (two sections claiming one room); returns [{use, lane, lanes}] */
    function lanesOf(list) {
      var sorted = list.slice().sort(function (a, b) { return a.s - b.s || a.e - b.e; }), out = [], cluster = [], ends = [], maxEnd = -1;
      function flush() { cluster.forEach(function (o) { o.lanes = ends.length; }); cluster = []; ends = []; maxEnd = -1; }
      sorted.forEach(function (u) {
        if (cluster.length && u.s >= maxEnd) { flush(); }
        var i = 0;
        while (i < ends.length && ends[i] > u.s) { i += 1; }
        ends[i] = u.e; maxEnd = Math.max(maxEnd, u.e);
        var o = { use: u, lane: i, lanes: 1 };
        cluster.push(o); out.push(o);
      });
      flush();
      return out;
    }
    function seatText(r) { return r.seats === null ? 'Seats not listed' : (r.seatsEst ? 'About ' : '') + Util.plural(r.seats, 'seat'); }
    function hoodText(n) { return Util.plural(n, 'fume hood'); }
    function rangeText(s, e) { return Util.fmtTime(s) + ' to ' + Util.fmtTime(e); }
    function numeric(a, b) { return String(a).localeCompare(String(b), undefined, { numeric: true, sensitivity: 'base' }); }
    function roomOrder(a, b) { return numeric(a.building || '~', b.building || '~') || numeric(a.label, b.label); }

    /* one room as the board uses it. spec: {id, label, building, type, seats, seats_est, hoods} */
    function makeRoom(spec, dept, term, published) {
      var uses = published ? usesFor(term, spec.id) : [], seats = typeof spec.seats === 'number' ? spec.seats : null;
      var r = { id: spec.id, label: spec.label || spec.id, building: spec.building || '', type: spec.type || '', typeLabel: dept ? typeLabel(spec.type) : '', seats: seats, seatsEst: !!spec.seats_est,
        hoods: typeof spec.hoods === 'number' && spec.hoods > 0 ? spec.hoods : 0, dept: dept, published: published, uses: uses, hours: hoursIn(uses) };
      var labels = {}; uses.forEach(function (u) { if (!u.anon && u.label !== 'Reserved') { labels[u.label] = 1; } });
      r.courses = Object.keys(labels).sort();
      /* search text: the room's own facts as one string, and each course on its own (so "k 103" means one course, not a K here and a 103 there) */
      r.hay = Util.norm([r.label, r.building, r.typeLabel, r.type, r.hoods ? 'fume hood fume hoods hood hoods ' + r.hoods : ''].join(' '));
      r.courseHay = r.courses.map(Util.norm);
      return r;
    }
    /* every room of a term: the department's rooms first (manifest.rooms), then the other campus rooms that free_index lists */
    function buildModel(term) {
      var rw = (term && term.room_week) || {}, fi = (term && term.free_index) || {}, fiRooms = fi.rooms || [], mRooms = Data.rooms();
      var noClasses = !((term && term.classes) || []).length;
      /* with no classes published there is nothing to draw, and a blank week would read as "every room is free" */
      var published = !noClasses && (Object.keys(rw).length > 0 || fiRooms.length > 0 || Object.keys(fi.busy || {}).length > 0);
      var seen = {}, dept = [], other = [];
      mRooms.forEach(function (m) { if (!m || !m.id || seen[m.id]) { return; } seen[m.id] = 1; dept.push(makeRoom(m, true, term, published)); });
      fiRooms.forEach(function (f) { if (!f || !f.id || seen[f.id]) { return; } seen[f.id] = 1; other.push(makeRoom(f, false, term, published)); });
      dept.sort(roomOrder); other.sort(roomOrder);
      var all = dept.concat(other), lo = 8 * 60, hi = 18 * 60, hoods = false;
      all.forEach(function (r) {
        if (r.hoods) { hoods = true; }
        r.uses.forEach(function (u) { lo = Math.min(lo, Math.floor(u.s / 60) * 60); hi = Math.max(hi, Math.ceil(u.e / 60) * 60); });
      });
      lo = Math.max(0, lo); hi = Math.min(24 * 60, hi);           /* the grid follows the data, so a class that runs past 9:00 PM is still drawn inside it */
      return { published: published, noClasses: noClasses, dept: dept, other: other, all: all, anyHoods: hoods, axis: { lo: lo, hi: hi } };
    }
    /* does a room pass these filters? f: {q, building, type, seats, hoods, days, start, end} (see freshState) */
    function freeActive(f) { return !!f.days.length && f.start !== null && f.end !== null && f.end > f.start; }
    function passes(r, f) {
      if (f.building && r.building !== f.building) { return false; }
      if (f.type && r.type !== f.type) { return false; }
      if (f.seats && (r.seats === null || r.seats < f.seats)) { return false; }
      if (f.hoods && !r.hoods) { return false; }
      var toks = String(f.q || '').toLowerCase().split(/\s+/).map(Util.norm).filter(Boolean);
      var inRoom = toks.every(function (t) { return r.hay.indexOf(t) >= 0; });
      if (toks.length && !inRoom && !r.courseHay.some(function (c) { return toks.every(function (t) { return c.indexOf(t) >= 0; }); })) { return false; }
      if (freeActive(f) && r.published && !isFree(r.uses, f.days, f.start, f.end)) { return false; }
      return true;
    }

    /* ---------- the weekly grid, drawn to scale ---------- */
    function useText(u) { return DAY_LONG[u.day] + ', ' + u.label + ', ' + rangeText(u.s, u.e); }
    /* Monday to Friday, plus Saturday and Sunday for a room that has a use then */
    function daysOf(r) { return r.uses.some(function (u) { return u.day === 'S' || u.day === 'U'; }) ? WEEK : WEEKDAYS; }
    function weekNode(r, big) {
      var ax = V.model.axis, days = daysOf(r), span = ax.hi - ax.lo, hours = [], t;
      for (t = ax.lo; t < ax.hi; t += 60) { hours.push(t); }
      var wrap = h('div', { 'class': 'rm-week' + (big ? ' big' : ''), style: '--n:' + days.length + ';--t0:' + ax.lo + ';--span:' + span, role: 'group',
        'aria-label': 'Weekly use of ' + r.label + ', ' + DAY_LONG[days[0]] + ' to ' + DAY_LONG[days[days.length - 1]] + '. Blank space is free.' });
      wrap.appendChild(h('div', { 'class': 'rm-wh', 'aria-hidden': 'true' }, [h('span')].concat(days.map(function (d) { return h('b', { text: DAY_SHORT[d] }); }))));
      var body = h('div', { 'class': 'rm-wb' }, [h('div', { 'class': 'rm-axis', 'aria-hidden': 'true' }, hours.map(function (m) {
        return h('span', { style: '--at:' + (m - ax.lo), text: Util.fmtTime(m).replace(':00 ', ' ') });
      }))]);
      days.forEach(function (d) {
        var list = r.uses.filter(function (u) { return u.day === d; }), laid = lanesOf(list);
        var ul = h('ul', { 'class': 'rm-day', role: 'list', 'aria-label': DAY_LONG[d] + ', ' + (list.length ? Util.plural(list.length, 'use') : 'nothing scheduled') });
        if (!list.length) { ul.appendChild(h('li', { 'class': 'sr-only', text: 'Nothing scheduled' })); }
        laid.forEach(function (o) {
          var u = o.use, tall = (u.e - u.s) >= 90;
          ul.appendChild(h('li', { 'class': 'rm-b' + (u.anon ? ' anon' : (u.label === 'Reserved' ? ' res' : '')) + (tall ? ' tall' : ''), 'data-day': d, 'data-label': u.label,
            style: '--s:' + u.s + ';--e:' + u.e + ';--lane:' + o.lane + ';--lanes:' + o.lanes, title: useText(u) }, [
            h('span', { 'class': 'rm-c', text: u.label }),
            h('span', { 'class': tall ? 'rm-t' : 'sr-only', text: (tall ? '' : ', ') + rangeText(u.s, u.e) })]));
        });
        body.appendChild(ul);
      });
      wrap.appendChild(body);
      return wrap;
    }

    /* ---------- the details pop-up ---------- */
    function factRow(k, v) { return [h('dt', { text: k }), h('dd', { text: v })]; }
    function openRoom(r, trigger) {
      var facts = [factRow('Building', r.building || 'Not listed')];
      if (r.dept) { facts.push(factRow('Kind', r.typeLabel)); }
      facts.push(factRow('Seats', r.seats === null ? 'Not listed' : (r.seatsEst ? 'About ' + r.seats + ' (from the largest class held there)' : String(r.seats))));
      if (r.hoods) { facts.push(factRow('Equipment', hoodText(r.hoods))); }
      if (r.published) { facts.push(factRow('This week', Util.plural(r.uses.length, 'class block') + ', ' + (Math.round(r.hours * 10) / 10) + ' hours reserved')); }
      var body = [h('dl', { 'class': 'rm-facts' }, facts)];
      if (!r.published) {
        body.push(h('p', { 'class': 'hint', text: (V.model.noClasses ? 'No classes are published for this term yet' : 'Room use is not published for this term') + ', so there is no weekly grid or list of free times.' }));
      } else {
        body.push(h('h3', { text: 'Week' }), weekNode(r, true));
        var free = [];
        daysOf(r).forEach(function (d) {
          var w = freeWindows(r.uses, d, OPEN_LO, OPEN_HI);
          free.push(h('li', null, [h('b', { text: DAY_LONG[d] + ' ' }), w.length ? (w.length === 1 && w[0][0] === OPEN_LO && w[0][1] === OPEN_HI ? 'Free all day' : w.map(function (p) { return rangeText(p[0], p[1]); }).join(', ')) : 'No free time of ' + MIN_GAP + ' minutes or more']));
        });
        body.push(h('h3', { text: 'Free times, ' + rangeText(OPEN_LO, OPEN_HI) }), h('ul', { 'class': 'rm-free' }, free));
        if (r.uses.length) {
          var groups = {}, order = [];
          r.uses.forEach(function (u) {
            var k = u.label + '|' + u.s + '|' + u.e;
            if (!groups[k]) { groups[k] = { u: u, days: [] }; order.push(k); }
            groups[k].days.push(u.day);
          });
          order.sort(function (a, b) { return byTime({ day: groups[a].days[0], s: groups[a].u.s, e: groups[a].u.e }, { day: groups[b].days[0], s: groups[b].u.s, e: groups[b].u.e }); });
          body.push(h('h3', { text: 'Every use' }), h('div', { 'class': 'rm-tblwrap', tabindex: '0', role: 'region', 'aria-label': 'Every use of ' + r.label + '. Scrolls sideways on a small screen.' }, [
            h('table', { 'class': 'rm-uses' }, [h('caption', { 'class': 'sr-only', text: 'Every use of ' + r.label }),
              h('thead', null, [h('tr', null, ['Days', 'Time', 'Course'].map(function (c) { return h('th', { scope: 'col', text: c }); }))]),
              h('tbody', null, order.map(function (k) {
                var g = groups[k];
                return h('tr', null, [h('td', { text: g.days.map(function (d) { return DAY_SHORT[d]; }).join(' ') }), h('td', { text: rangeText(g.u.s, g.u.e) }), h('td', { 'class': g.u.anon ? '' : 'mono', text: g.u.label })]);
              }))])]));
        }
      }
      body.push(h('p', { 'class': 'hint rm-note', text: 'This is a look at the schedule. Nothing is booked from this page.' }));
      UI.dialog({ title: r.label, sub: [r.dept ? r.typeLabel : '', r.building].filter(Boolean).join(' · '), body: body, scroll: true, xClose: true, cls: 'rm-dialog',
        returnTo: function () { return trigger && document.documentElement.contains(trigger) ? trigger : (V.els.q || null); } });
    }
    function detailsBtn(r) {
      var b = h('button', { type: 'button', 'class': 'btn sm rm-details', 'data-room': r.id, 'aria-haspopup': 'dialog', 'aria-label': 'Details for ' + r.label, onclick: function () { openRoom(r, b); } }, 'Details');
      return b;
    }

    /* ---------- cards and rows ---------- */
    function usageText(r) {
      if (!r.published) { return V.model.noClasses ? 'No classes are published for this term yet' : 'Room use is not published for this term'; }
      if (!r.uses.length) { return 'Nothing scheduled this term'; }
      return Util.plural(r.uses.length, 'class block') + ' a week · ' + (Math.round(r.hours * 10) / 10) + ' hours reserved';
    }
    function cardNode(r) {
      var id = 'rm-h-' + r.id;
      var card = UI.note({ cls: 'rm-card', tag: 'article' }, [
        h('div', { 'class': 'rm-ch' }, [h('h3', { id: id, 'class': 'rm-name' }, [h('span', { 'class': 'mono', text: r.label }), h('span', { 'class': 'rm-kind', text: r.typeLabel })]),
          h('span', { 'class': 'rm-seats', text: seatText(r) })]),
        h('p', { 'class': 'rm-bld', text: r.building || 'Building not listed' }),
        h('p', { 'class': 'rm-use' }, [usageText(r), r.hoods ? h('span', { 'class': 'chip rm-hood', text: hoodText(r.hoods) }) : null]),
        r.published ? weekNode(r, false) : null,
        h('div', { 'class': 'rm-ca' }, [detailsBtn(r)])]);
      card.setAttribute('aria-labelledby', id); card.setAttribute('data-room', r.id);
      return card;
    }
    function rowNode(r) {
      return h('li', { 'class': 'rm-row', 'data-room': r.id }, [
        h('span', { 'class': 'rm-rn mono', text: r.label }), h('span', { 'class': 'rm-rb', text: r.building || 'Building not listed' }), h('span', { 'class': 'rm-rs', text: seatText(r) }),
        h('span', { 'class': 'rm-ru', text: usageText(r) }), detailsBtn(r)]);
    }

    /* ---------- the page ---------- */
    function freshState() { return { q: '', building: '', type: '', seats: 0, hoods: false, days: [], start: null, end: null, tab: 'dept', more: PAGE, open: false }; }
    function isFiltering() { return !!(S.q || S.building || S.type || S.seats || S.hoods || S.days.length || S.start !== null || S.end !== null); }
    function timeOptions(from, to, first) {
      var opts = [h('option', { value: '', text: first })], m;
      for (m = from; m <= to; m += 15) { opts.push(h('option', { value: String(m), text: Util.fmtTime(m) })); }
      return opts;
    }
    function build(t, model) {
      var info = Data.termInfo(State.term), label = info ? info.label : t.code, els = {}, ctl = { pills: [] };
      V = { t: t, model: model, els: els, ctl: ctl, label: label };
      function reg(btn, on) { ctl.pills.push({ el: btn, on: on }); return btn; }
      function changed() { S.more = PAGE; paint(); sync(); }
      function pill(text, on, fn, key, aria) { return reg(h('button', { type: 'button', 'class': 'mg-pill', 'aria-pressed': 'false', 'data-key': key, 'aria-label': aria || null, onclick: fn }, text), on); }
      var asOf = t.sis_as_of ? 'Room use from BigBoard · as of ' + Util.fmtDate(t.sis_as_of) : '';
      var head = UI.note({ cls: 'mg-head rm-head', tag: 'header' }, [
        h('span', { 'class': 'mg-kick rm-kick', text: 'Spaces' }),
        h('div', { 'class': 'mg-titleline' }, [h('h1', { id: 'page-title', text: 'Rooms & labs' }), h('span', { 'class': 'mg-sub', text: label + ' · View only, nothing is booked' }),
          h('div', { 'class': 'mg-acts' }, [UI.link({ href: Router.href('master'), text: 'Master schedule', cls: 'rm-master' })])]),
        h('p', { 'class': 'rm-lead', text: 'Where classes meet and which rooms are free.' }),
        asOf ? h('span', { 'class': 'mg-asof', text: asOf }) : null]);

      /* filters */
      var buildings = {}, types = {};
      model.all.forEach(function (r) { if (r.building) { buildings[r.building] = 1; } if (r.dept && r.type) { types[r.type] = r.typeLabel; } });
      els.q = h('input', { type: 'search', id: 'rm-q', autocomplete: 'off', placeholder: 'Room, building, kind of room or equipment', 'aria-describedby': 'rm-qhint',
        oninput: function () { S.q = els.q.value; changed(); } });
      els.building = h('select', { id: 'rm-building', 'class': 'mg-sel', onchange: function () { S.building = els.building.value; changed(); } },
        [h('option', { value: '', text: 'All buildings' })].concat(Object.keys(buildings).sort(numeric).map(function (b) { return h('option', { value: b, text: b }); })));
      els.type = h('select', { id: 'rm-type', 'class': 'mg-sel', onchange: function () { S.type = els.type.value; changed(); } },
        [h('option', { value: '', text: 'All kinds' })].concat(Object.keys(types).sort(function (a, b) { return numeric(types[a], types[b]); }).map(function (k) { return h('option', { value: k, text: types[k] }); })));
      els.seats = h('select', { id: 'rm-seats', 'class': 'mg-sel', onchange: function () { S.seats = Number(els.seats.value) || 0; changed(); } },
        [h('option', { value: '0', text: 'Any size' })].concat(SEAT_STEPS.map(function (n) { return h('option', { value: String(n), text: n + ' seats or more' }); })));
      els.start = h('select', { id: 'rm-start', 'class': 'mg-sel', onchange: function () { S.start = els.start.value === '' ? null : Number(els.start.value); changed(); } }, timeOptions(OPEN_LO, OPEN_HI - 15, 'Start'));
      els.end = h('select', { id: 'rm-end', 'class': 'mg-sel', onchange: function () { S.end = els.end.value === '' ? null : Number(els.end.value); changed(); } }, timeOptions(OPEN_LO + 15, OPEN_HI, 'End'));
      var dayPills = WEEKDAYS.map(function (d) {
        return pill(DAY_SHORT[d], function () { return S.days.indexOf(d) >= 0; }, function () {
          var i = S.days.indexOf(d); if (i >= 0) { S.days.splice(i, 1); } else { S.days.push(d); }
          changed();
        }, 'day:' + d, DAY_LONG[d]);
      });
      els.fhint = h('p', { 'class': 'hint rm-fhint', id: 'rm-fhint' }); els.ferr = h('p', { 'class': 'rm-ferr', role: 'alert' });
      els.hoodBtn = model.anyHoods ? pill('Has fume hoods', function () { return S.hoods; }, function () { S.hoods = !S.hoods; changed(); }, 'hoods') : null;
      els.clear = h('button', { type: 'button', 'class': 'btn sm rm-clear', 'data-key': 'clear', onclick: clearFilters }, 'Clear filters');
      els.ftog = h('button', { type: 'button', 'class': 'btn sm rm-ftog', 'data-key': 'ftog', 'aria-expanded': 'false', 'aria-controls': 'rm-fbody', onclick: function () { S.open = !S.open; sync(); } });
      els.status = h('p', { 'class': 'mg-status rm-status', role: 'status' });
      var fg = function (lbl, id, kids) { return h('div', { 'class': 'mg-fg' }, [h('label', { 'class': 'mg-fl', 'for': id, text: lbl }), kids]); };
      els.qhint = h('p', { 'class': 'hint rm-qhint', id: 'rm-qhint', text: model.anyHoods ? 'Try a room such as SL 311, a building, a kind of room, a course that meets there, or fume hood.' :
        'Try a room such as SL 311, a building, a kind of room, or a course that meets there. Equipment lists are not published yet.' });
      var filters = UI.note({ cls: 'mg-card rm-fil', id: 'rm-find' }, [
        h('div', { 'class': 'mg-cardhead' }, [h('h2', { id: 'rm-find-h', text: 'Find a room' }), els.status]),
        h('div', { 'class': 'mg-filters' }, [
          h('div', { 'class': 'mg-frow' }, [fg('Room or equipment', 'rm-q', els.q), els.ftog, els.clear]), els.qhint,
          els.fbody = h('div', { 'class': 'rm-fbody', id: 'rm-fbody' }, [h('div', { 'class': 'mg-frow' }, [fg('Building', 'rm-building', els.building), fg('Kind', 'rm-type', els.type), fg('Seats', 'rm-seats', els.seats), els.hoodBtn ? h('div', { 'class': 'mg-fg' }, [h('span', { 'class': 'mg-fl', 'aria-hidden': 'true', text: 'Equipment' }), els.hoodBtn]) : null]),
          h('div', { 'class': 'mg-frow rm-free-row', role: 'group', 'aria-labelledby': 'rm-free-l' }, [
            h('span', { 'class': 'mg-fl', id: 'rm-free-l', text: 'Free at' }), h('div', { 'class': 'mg-segs', role: 'group', 'aria-label': 'Days' }, dayPills),
            h('div', { 'class': 'mg-fg' }, [h('label', { 'class': 'sr-only', 'for': 'rm-start', text: 'Free from' }), els.start, h('span', { 'class': 'mg-fl', 'aria-hidden': 'true', text: 'to' }), h('label', { 'class': 'sr-only', 'for': 'rm-end', text: 'Free until' }), els.end])]),
          els.fhint, els.ferr])])]);
      filters.setAttribute('aria-labelledby', 'rm-find-h');

      /* the lists */
      els.tabs = h('div', { 'class': 'rm-tabs', role: 'group', 'aria-label': 'Which rooms to show' });
      els.note = h('div', { 'class': 'rm-notes' }); els.list = h('div', { 'class': 'rm-list' });
      var listCard = UI.note({ cls: 'mg-card rm-listcard', id: 'rm-rooms' }, [h('div', { 'class': 'mg-cardhead' }, [h('h2', { id: 'rm-rooms-h', text: 'Rooms' }), els.tabs]), els.note, els.list]);
      listCard.setAttribute('aria-labelledby', 'rm-rooms-h');
      V.nodes = [UI.back('#/', 'Back to the menu'), head, filters, listCard];
      return V;
    }
    function clearFilters() {
      var e = V.els;
      var tab = S.tab, open = S.open;
      S = freshState(); S.tab = tab; S.open = open;
      e.q.value = ''; e.building.value = ''; e.type.value = ''; e.seats.value = '0'; e.start.value = ''; e.end.value = '';
      paint(); sync();
      e.q.focus();
    }
    function sync() {
      var e = V.els, on = freeActive(S);
      V.ctl.pills.forEach(function (p) { p.el.setAttribute('aria-pressed', String(!!p.on())); });
      e.clear.hidden = !isFiltering();
      var nBody = (S.building ? 1 : 0) + (S.type ? 1 : 0) + (S.seats ? 1 : 0) + (S.hoods ? 1 : 0) + (S.days.length || S.start !== null || S.end !== null ? 1 : 0);
      e.ftog.textContent = (S.open ? 'Fewer filters' : 'More filters') + (nBody ? ' (' + nBody + ' on)' : '');
      e.ftog.setAttribute('aria-expanded', String(S.open));
      e.fbody.classList.toggle('open', S.open);
      var bad = S.start !== null && S.end !== null && S.end <= S.start;
      e.ferr.textContent = bad ? 'Pick an end time that is after the start time.' : '';
      e.ferr.hidden = !bad;
      if (!V.model.published) { e.fhint.textContent = (V.model.noClasses ? 'No classes are published for this term yet' : 'Room use is not published for this term') + ', so free times cannot be searched.'; }
      else if (on) { e.fhint.textContent = 'Showing rooms free on ' + S.days.map(function (d) { return DAY_SHORT[d]; }).join(' ') + ' from ' + rangeText(S.start, S.end) + '.'; }
      else { e.fhint.textContent = 'To see which rooms are free, pick one or more days and a start and end time.'; }
      Array.prototype.forEach.call(e.start.parentNode.querySelectorAll('select'), function (s) { s.disabled = !V.model.published; });
      Array.prototype.forEach.call(V.ctl.pills, function (p) { if (/^day:/.test(p.el.getAttribute('data-key') || '')) { p.el.disabled = !V.model.published; } });
    }
    function summary(rs) {
      var seats = 0, est = false, blocks = 0, hoods = 0;
      rs.forEach(function (r) { if (r.seats !== null) { seats += r.seats; if (r.seatsEst) { est = true; } } blocks += r.uses.length; hoods += r.hoods; });
      var parts = [Util.plural(rs.length, 'room'), (est ? 'about ' : '') + Util.plural(seats, 'seat')];
      if (V.model.published) { parts.push(Util.plural(blocks, 'class block')); }
      if (hoods) { parts.push(hoodText(hoods)); }
      return parts.join(' · ');
    }
    function paint() {
      var els = V.els, m = V.model, label = V.label, dept = m.dept.filter(function (r) { return passes(r, S); }), other = m.other.filter(function (r) { return passes(r, S); });
      var hasOther = m.other.length > 0;
      if (!hasOther) { S.tab = 'dept'; }
      V.shown = { dept: dept, other: other };
      var cur = S.tab === 'dept' ? dept : other;
      /* tabs */
      Util.clear(els.tabs);
      if (hasOther) {
        [['dept', 'Department spaces', dept.length], ['other', 'Other campus rooms', other.length]].forEach(function (t) {
          els.tabs.appendChild(h('button', { type: 'button', 'class': 'rm-tab', 'data-key': 'tab:' + t[0], 'aria-pressed': String(S.tab === t[0]), onclick: function () { S.tab = t[0]; S.more = PAGE; paint(); var again = els.tabs.querySelector('[data-key="tab:' + t[0] + '"]'); if (again) { again.focus(); } } }, t[1] + ' · ' + t[2]));
        });
      }
      els.status.textContent = summary(cur);
      /* notes */
      Util.clear(els.note);
      if (!m.published) {
        els.note.appendChild(h('p', { 'class': 'warn rm-unpub', role: 'note' }, [h('span', null, [h('b', { text: (m.noClasses ? 'No classes are published for ' + label + ' yet. ' : 'Room use is not published for ' + label + '. ') }),
          'The rooms are listed, but there is no weekly grid or free-time search until BigBoard publishes the term\'s schedule.'])]));
      }
      if (S.seats && m.all.some(function (r) { return r.seats === null; })) {
        var hidden = (S.tab === 'dept' ? m.dept : m.other).filter(function (r) { return r.seats === null; }).length;
        if (hidden) { els.note.appendChild(h('p', { 'class': 'hint rm-seatnote', text: Util.plural(hidden, 'room') + ' with no seat count listed ' + (hidden === 1 ? 'is' : 'are') + ' hidden while the seat filter is on.' })); }
      }
      /* the list */
      Util.clear(els.list);
      if (!m.all.length) {
        els.list.appendChild(h('div', { 'class': 'mg-none' }, [h('p', { text: 'No rooms are published for this term yet.' })]));
      } else if (!cur.length) {
        var otherN = (S.tab === 'dept' ? other : dept).length;
        els.list.appendChild(h('div', { 'class': 'mg-none' }, [h('p', { text: 'No rooms match these filters.' }),
          otherN && hasOther ? h('p', { 'class': 'hint', text: Util.plural(otherN, 'room') + ' match on the ' + (S.tab === 'dept' ? 'Other campus rooms' : 'Department spaces') + ' tab.' }) : null,
          h('button', { type: 'button', 'class': 'btn', 'data-key': 'clear2', onclick: clearFilters }, 'Clear filters')]));
      } else if (S.tab === 'dept') {
        els.list.appendChild(h('div', { 'class': 'rm-cards' }, cur.map(cardNode)));
      } else {
        var shown = cur.slice(0, S.more);
        els.list.appendChild(h('ul', { 'class': 'rm-rows', 'aria-label': 'Other campus rooms' }, shown.map(rowNode)));
        if (cur.length > shown.length) {
          els.list.appendChild(h('p', { 'class': 'rm-more' }, [h('span', { 'class': 'rm-moretx', role: 'status', text: 'Showing ' + shown.length + ' of ' + cur.length + '. ' }),
            h('button', { type: 'button', 'class': 'btn sm', 'data-key': 'more', onclick: function () { S.more += PAGE; paint(); var rows = V.els.list.querySelectorAll('.rm-row .rm-details'); if (rows[S.more - PAGE]) { rows[S.more - PAGE].focus(); } } }, 'Show ' + Math.min(PAGE, cur.length - shown.length) + ' more')]));
        }
      }
    }

    Boards.register('rooms', { title: 'Rooms & labs', render: function (ctx) {
      var t = ctx.term;
      if (!t) { throw new Error('The room schedule for this term did not load.'); }
      S = freshState();
      build(t, buildModel(t));
      paint(); sync();
      return V.nodes;
    } });

    return { state: function () { return S ? JSON.parse(JSON.stringify(S)) : null; },
      pure: { typeLabel: typeLabel, overlap: overlap, expand: expand, usesFor: usesFor, isFree: isFree, union: union, hoursIn: hoursIn, freeWindows: freeWindows, lanesOf: lanesOf,
        buildModel: buildModel, passes: passes, seatText: seatText } };
  })();

  /* ======================================================================= 11k  CALENDAR */
  /* Calendar, #/dates (#/calendar is an alias): the department's key dates in a Month, a Term and a List view. A "just looking" board: nothing here goes
   * in the cart and nothing can be added, edited or saved. It reads manifest.key_dates only ({date, label, term?, kind?, end?, note?}) and shows whatever range those
   * dates cover: there is no fixed window. kind is reg, sched or dept and is used when the data has it; a date with none is sorted into a kind from its
   * label (kindOf, a documented fallback). end (yyyy-mm-dd) makes the date a span: it is drawn across its days in the Month and Term views and as a range
   * in the List. note is small text under the title in the List and the day dialog, and a row in the details dialog. Pressing a kind focuses on it: the others turn grey, or go away
   * with "Hide the others". Kind is also shown by border style and a marker, never by colour alone. The pure helpers take "today" as a parameter. */
  var Calendar = (function () {
    var MON = ['January', 'February', 'March', 'April', 'May', 'June', 'July', 'August', 'September', 'October', 'November', 'December'];
    var MON3 = ['Jan', 'Feb', 'Mar', 'Apr', 'May', 'Jun', 'Jul', 'Aug', 'Sep', 'Oct', 'Nov', 'Dec'];
    var DOW = ['Sunday', 'Monday', 'Tuesday', 'Wednesday', 'Thursday', 'Friday', 'Saturday'];
    var KINDS = [{ id: 'reg', label: 'Registration and terms', mark: 'square' }, { id: 'sched', label: 'Scheduling and requests', mark: 'circle' }, { id: 'dept', label: 'Department', mark: 'diamond' }];
    var KIND_BY = {}; KINDS.forEach(function (k) { KIND_BY[k.id] = k; });
    var VIEWS = [['month', 'Month'], ['term', 'Term'], ['list', 'List']];
    var MAX_CHIPS = 3;                                    /* a day shows this many dates, or one fewer than this and a "+N more" button */
    var CHARW = 6.6, EST = 900, LANE = 26;                /* term strips: an estimate of a bar's text width, and the height of one lane */
    var V = null, S = null;

    /* ---------- pure helpers (exported for tests as Cork.calendar.pure) ---------- */
    function pad(n) { return (n < 10 ? '0' : '') + n; }
    function isoOf(y, m, d) { return y + '-' + pad(m + 1) + '-' + pad(d); }
    function numOf(iso) { var p = iso.split('-'); return Math.round(Date.UTC(+p[0], +p[1] - 1, +p[2]) / 864e5); }
    function fromNum(n) { var d = new Date(n * 864e5); return isoOf(d.getUTCFullYear(), d.getUTCMonth(), d.getUTCDate()); }
    function partsOf(iso) { var p = iso.split('-'); return { y: +p[0], m: +p[1] - 1, d: +p[2] }; }
    function dowOf(iso) { return new Date(numOf(iso) * 864e5).getUTCDay(); }
    function daysIn(y, m) { return new Date(Date.UTC(y, m + 1, 0)).getUTCDate(); }
    /* a real calendar date written yyyy-mm-dd (2027-02-30 is not one) */
    function validIso(s) { return typeof s === 'string' && /^\d{4}-\d{2}-\d{2}$/.test(s) && fromNum(numOf(s)) === s; }
    function shortOf(iso) { var p = partsOf(iso); return MON3[p.m] + ' ' + p.d; }
    function longOf(iso) { var p = partsOf(iso); return DOW[dowOf(iso)] + ', ' + MON[p.m] + ' ' + p.d + ', ' + p.y; }
    function rangeText(s, e) { return s === e ? shortOf(s) : shortOf(s) + ' to ' + shortOf(e); }
    function whenText(ev) { return ev.s === ev.e ? longOf(ev.s) : longOf(ev.s) + ' to ' + longOf(ev.e); }
    function monthKey(iso) { return iso.slice(0, 7); }
    /* The three kinds, from the label. A kind given by the data wins. Order matters: department words first ("Department meeting on the Fall schedule"
     * is a department date although it says "schedule"), then scheduling and requests, then registration and terms. A label that matches none of them
     * is a Department date: those are the free-text ones someone in the department typed in. */
    var DEPT_RE = /\b(meeting|advising|advisor|retreat|colloquium|workshop|committee|party|picnic|faculty|chair|seminar series)\b/i;
    var SCHED_RE = /\b(requests?|schedul\w*|draft|room assignments?|course offerings?)\b/i;
    var REG_RE = /\b(regist\w*|enroll\w*|enrol\w*|classes\s+(begin|began|start\w*|end\w*|resume\w*)|first day|last day|drop|withdraw\w*|grades?|exams?|finals?|break|holiday|no classes|commencement|term|semester|session|orientation)\b/i;
    function kindOf(label, given) {
      if (given && KIND_BY[given]) { return given; }
      label = String(label || '');
      if (DEPT_RE.test(label)) { return 'dept'; }
      if (SCHED_RE.test(label)) { return 'sched'; }
      if (REG_RE.test(label)) { return 'reg'; }
      return 'dept';
    }
    /* manifest.key_dates -> events {id, s, e, label, term, kind, note} in date order. A row with no real date or no label is skipped, never an error. */
    function normalize(raw) {
      var out = [];
      (Array.isArray(raw) ? raw : []).forEach(function (r) {
        if (!r || typeof r !== 'object' || !validIso(r.date) || typeof r.label !== 'string' || !r.label.trim()) { return; }
        var end = validIso(r.end) && r.end >= r.date ? r.end : r.date;
        out.push({ s: r.date, e: end, label: r.label.trim(), term: typeof r.term === 'string' ? r.term : '', kind: kindOf(r.label, r.kind), note: typeof r.note === 'string' ? r.note.trim() : '' });
      });
      var rank = function (k) { return KINDS.map(function (x) { return x.id; }).indexOf(k); };
      out.sort(function (a, b) { return a.s < b.s ? -1 : a.s > b.s ? 1 : a.e < b.e ? -1 : a.e > b.e ? 1 : (rank(a.kind) - rank(b.kind)) || (a.label < b.label ? -1 : a.label > b.label ? 1 : 0); });
      out.forEach(function (e, i) { e.id = 'e' + i; });
      return out;
    }
    /* the first and last date the data covers, or null */
    function bounds(events) {
      if (!events.length) { return null; }
      var min = events[0].s, max = events[0].e;
      events.forEach(function (e) { if (e.s < min) { min = e.s; } if (e.e > max) { max = e.e; } });
      return { min: min, max: max };
    }
    /* the month to open on: today's month when the data covers it, otherwise the nearest end of what the data covers */
    function startMonth(events, today) {
      var b = bounds(events), t = validIso(today) ? today : b ? b.min : '2000-01-01', iso = t;
      if (b) { if (monthKey(t) < monthKey(b.min)) { iso = b.min; } else if (monthKey(t) > monthKey(b.max)) { iso = b.max; } }
      var p = partsOf(iso);
      return { y: p.y, m: p.m };
    }
    function monthIndex(y, m) { return y * 12 + m; }
    function eventsOn(events, iso) { return events.filter(function (e) { return e.s <= iso && iso <= e.e; }); }
    /* the days shown for a month, Sunday first: whole weeks, as yyyy-mm-dd */
    function monthDays(y, m) {
      var first = isoOf(y, m, 1), start = numOf(first) - dowOf(first), last = numOf(isoOf(y, m, daysIn(y, m))), n = Math.ceil((last - start + 1) / 7) * 7, out = [], i;
      for (i = 0; i < n; i++) { out.push(fromNum(start + i)); }
      return out;
    }
    /* every month from the first to the last date, as [y, m] */
    function monthsBetween(events) {
      var b = bounds(events), out = [], p, q, i;
      if (!b) { return out; }
      p = partsOf(b.min); q = partsOf(b.max);
      for (i = monthIndex(p.y, p.m); i <= monthIndex(q.y, q.m); i++) { out.push([Math.floor(i / 12), i % 12]); }
      return out;
    }
    function haystack(ev) {
      return [ev.label, ev.note, KIND_BY[ev.kind].label, ev.term, ev.s, ev.e, rangeText(ev.s, ev.e), longOf(ev.s), longOf(ev.e)].join(' ').toLowerCase();
    }
    /* 'on' (shown in colour), 'dim' (shown grey) or 'off' (not shown). opts: {view, focus: [kind ids], hide, q} */
    function visibility(ev, opts) {
      var q = String(opts.q || '').trim().toLowerCase(), focus = opts.focus || [];
      var kindOk = !focus.length || focus.indexOf(ev.kind) >= 0, qOk = !q || haystack(ev).indexOf(q) >= 0;
      if (opts.view === 'list' && !qOk) { return 'off'; }
      if (!kindOk && opts.hide && focus.length) { return 'off'; }
      return kindOk && qOk ? 'on' : 'dim';
    }
    /* The List: dates still ahead of today (or all of them), grouped by month. A date that began earlier but runs on is listed under this month. */
    function upcoming(events, today, includePast) {
      var groups = [];
      events.filter(function (e) { return includePast || e.e >= today; }).forEach(function (e) {
        var at = !includePast && e.s < today ? today : e.s, p = partsOf(at), title = MON[p.m] + ' ' + p.y, g = groups[groups.length - 1];
        if (!g || g.title !== title) { g = { title: title, rows: [] }; groups.push(g); }
        g.rows.push(e);
      });
      return groups;
    }
    /* One month of the Term view: each date as a bar placed by day, with lanes so bars never overlap. A bar is as wide as its text needs (or its span),
     * and one that would run off the right end is right-aligned to its last day instead. */
    function stripItems(events, y, m) {
      var nd = daysIn(y, m), f1 = isoOf(y, m, 1), fl = isoOf(y, m, nd), items = [], lanes = [];
      events.forEach(function (e) {
        if (e.s > fl || e.e < f1) { return; }
        var s0 = e.s < f1 ? 1 : partsOf(e.s).d, e0 = e.e > fl ? nd : partsOf(e.e).d, label = rangeText(e.s, e.e) + ' · ' + e.label;
        var wPct = Math.min(100, (label.length * CHARW + 26) / EST * 100), spanPct = (e0 - s0 + 1) / nd * 100;
        var left = (s0 - 1) / nd * 100, w = Math.max(spanPct, wPct), ra = false;
        if (left + w > 100) { ra = true; left = Math.max(0, e0 / nd * 100 - w); }
        items.push({ e: e, label: label, left: left, w: w, ra: ra, lane: 0 });
      });
      items.forEach(function (it) {
        var li = 0;
        while (li < lanes.length && lanes[li] > it.left + 0.2) { li++; }
        if (li === lanes.length) { lanes.push(0); }
        lanes[li] = it.left + it.w; it.lane = li;
      });
      return { items: items, lanes: Math.max(1, lanes.length), days: nd };
    }

    /* ---------- the board ---------- */
    function freshState(events, today, view) {
      var sm = startMonth(events, today);
      return { view: view || 'month', y: sm.y, m: sm.m, focus: [], hide: false, q: '', past: false, today: today, events: events };
    }
    function opts() { return { view: S.view, focus: S.focus, hide: S.hide, q: S.q }; }
    function shown() { var o = opts(); return S.events.map(function (e) { return { e: e, vis: visibility(e, o) }; }).filter(function (x) { return x.vis !== 'off'; }); }
    function kindChip(kind, cls) {
      var k = KIND_BY[kind];
      return h('span', { 'class': 'cl-chip k-' + kind + (cls ? ' ' + cls : '') }, [h('span', { 'class': 'cl-mk mk-' + k.mark, 'aria-hidden': 'true' }), k.label]);
    }
    function evLabel(e) { return e.label + ', ' + KIND_BY[e.kind].label + ', ' + rangeText(e.s, e.e) + '. Opens details.'; }
    function termLabel(code) { var t = code ? Data.termInfo(code) : null; return t ? t.label : code; }

    function openEvent(e) {
      var rows = [['When', whenText(e)]];
      if (e.term) { rows.push(['Term', termLabel(e.term)]); }
      if (e.note) { rows.push(['Note', e.note]); }
      UI.dialog({ title: e.label, cls: 'cl-dialog', returnTo: function () { return V.els.q; },
        body: [h('p', { 'class': 'cl-dkind' }, [kindChip(e.kind)]),
          h('dl', { 'class': 'cl-dl' }, rows.map(function (r) { return [h('dt', { text: r[0] }), h('dd', { text: r[1] })]; })),
          h('p', { 'class': 'hint', text: 'View only. Dates are set by BigBoard.' })] });
    }
    function openDay(iso) {
      var list = eventsOn(shown().map(function (x) { return x.e; }), iso);
      UI.dialog({ title: longOf(iso), cls: 'cl-dialog', returnTo: function () { return V.els.q; },
        body: [h('p', { 'class': 'hint', text: Util.plural(list.length, 'date') + ' on this day. Press one for details.' }),
          h('ul', { 'class': 'cl-daylist' }, list.map(function (e) {
            return h('li', null, [h('button', { type: 'button', 'class': 'btn cl-dayrow', 'data-id': e.id, onclick: function () { openEvent(e); } }, [kindChip(e.kind), h('span', { 'class': 'cl-dayrow-t' }, [h('span', { text: e.label }), e.s !== e.e ? h('span', { 'class': 'cl-rng', text: rangeText(e.s, e.e) }) : null, e.note ? h('small', { 'class': 'cl-note', text: e.note }) : null])])]);
          }))] });
    }
    /* a date that runs over several days is drawn as one joined band: cont-l when it began on an earlier day, cont-r when it runs on to a later one */
    function evButton(e, vis, iso) {
      var span = iso && e.s !== e.e ? (e.s < iso ? ' cont-l' : '') + (e.e > iso ? ' cont-r' : '') + ' span' : '';
      return h('button', { type: 'button', 'class': 'cl-ev k-' + e.kind + span + (vis === 'dim' ? ' dim' : ''), 'data-id': e.id, 'aria-label': evLabel(e), onclick: function () { openEvent(e); } },
        [h('span', { 'class': 'cl-mk mk-' + KIND_BY[e.kind].mark, 'aria-hidden': 'true' }), h('span', { 'class': 'cl-evt', text: e.label })]);
    }
    function monthNode() {
      var days = monthDays(S.y, S.m), sh = shown(), today = S.today, rows = [], i, cells;
      var head = h('tr', null, DOW.map(function (d) { return h('th', { scope: 'col', 'class': 'cl-dowh' }, [h('abbr', { title: d, text: d.slice(0, 3) })]); }));
      for (i = 0; i < days.length; i += 7) {
        cells = days.slice(i, i + 7).map(function (iso, k) {
          var p = partsOf(iso), list = sh.filter(function (x) { return x.e.s <= iso && iso <= x.e.e; });
          var cls = 'cl-cell' + (p.m !== S.m ? ' out' : '') + (k === 0 || k === 6 ? ' wkend' : '') + (iso === today ? ' today' : '') + (list.length ? ' has' : '');
          var kids = [h('span', { 'class': 'cl-dn', 'aria-current': iso === today ? 'date' : null, text: String(p.d) })];
          if (list.length) {
            var showN = list.length > MAX_CHIPS ? MAX_CHIPS - 1 : list.length, more = list.length - showN;
            kids.push(h('div', { 'class': 'cl-evs' }, list.slice(0, showN).map(function (x) { return evButton(x.e, x.vis, iso); }).concat(more ? [
              h('button', { type: 'button', 'class': 'cl-ev more', 'aria-label': more + ' more ' + (more === 1 ? 'date' : 'dates') + ' on ' + longOf(iso) + '. Opens the day.', onclick: function () { openDay(iso); }, text: '+' + more + ' more' })] : [])));
            /* on a phone the dates become markers in the day, and the day is one button */
            kids.push(h('button', { type: 'button', 'class': 'cl-dayb', 'data-day': iso, 'aria-label': longOf(iso) + (iso === today ? ', today' : '') + '. ' + Util.plural(list.length, 'date') + '. Opens the day.', onclick: function () { openDay(iso); } },
              [h('span', { 'class': 'cl-dn', 'aria-hidden': 'true', text: String(p.d) }), h('span', { 'class': 'cl-dots', 'aria-hidden': 'true' }, list.slice(0, 4).map(function (x) {
                return h('span', { 'class': 'cl-dot k-' + x.e.kind + (x.vis === 'dim' ? ' dim' : '') + ' mk-' + KIND_BY[x.e.kind].mark });
              }))]));
          }
          return h('td', { 'class': cls, 'data-day': iso }, kids);
        });
        rows.push(h('tr', null, cells));
      }
      return h('table', { 'class': 'cl-month' }, [h('caption', { 'class': 'sr-only', text: MON[S.m] + ' ' + S.y }), h('thead', null, head), h('tbody', null, rows)]);
    }
    function termNode() {
      var sh = shown(), vis = {}, evs = sh.map(function (x) { vis[x.e.id] = x.vis; return x.e; }), months = monthsBetween(S.events);
      return h('div', { 'class': 'cl-terms' }, months.map(function (ym) {
        var y = ym[0], m = ym[1], st = stripItems(evs, y, m), ruler = [], d, iso;
        for (d = 1; d <= st.days; d++) { iso = isoOf(y, m, d); ruler.push(h('span', { 'class': 'cl-rc' + (dowOf(iso) === 0 || dowOf(iso) === 6 ? ' we' : '') + (iso === S.today ? ' tdy' : ''), text: d === 1 || d % 5 === 0 ? String(d) : '' })); }
        return h('section', { 'class': 'cl-strip', 'aria-label': MON[m] + ' ' + y + ', ' + Util.plural(st.items.length, 'date') }, [
          h('h3', null, [MON[m] + ' ' + y, h('span', { text: Util.plural(st.items.length, 'date') })]),
          h('div', { 'class': 'cl-strip-body' }, [
            h('div', { 'class': 'cl-ruler', 'aria-hidden': 'true', style: 'grid-template-columns:repeat(' + st.days + ',minmax(0,1fr))' }, ruler),
            h('div', { 'class': 'cl-lanes', style: 'height:' + (st.lanes * LANE) + 'px' }, st.items.map(function (it) {
              return h('button', { type: 'button', 'class': 'cl-bar k-' + it.e.kind + (vis[it.e.id] === 'dim' ? ' dim' : '') + (it.ra ? ' ra' : ''), 'data-id': it.e.id, 'aria-label': evLabel(it.e),
                style: 'left:' + it.left.toFixed(2) + '%;width:' + it.w.toFixed(2) + '%;top:' + (it.lane * LANE + 2) + 'px', onclick: function () { openEvent(it.e); } },
                [h('span', { 'class': 'cl-mk mk-' + KIND_BY[it.e.kind].mark, 'aria-hidden': 'true' }), h('span', { 'class': 'cl-evt', text: it.label })]);
            }).concat(st.items.length ? [] : [h('span', { 'class': 'hint cl-nothing', text: 'Nothing this month.' })]))])]);
      }));
    }
    function listNode() {
      var sh = shown(), vis = {}, evs = sh.map(function (x) { vis[x.e.id] = x.vis; return x.e; }), groups = upcoming(evs, S.today, S.past);
      if (!groups.length) {
        var anyHidden = S.q.trim() || S.focus.length, early = !S.past && S.events.some(function (e) { return e.e < S.today; }) && !anyHidden;
        return h('div', { 'class': 'mg-none cl-none' }, [
          h('p', { text: anyHidden ? 'No dates match.' : S.past || !early ? 'There are no dates to list.' : 'No dates are coming up.' }),
          anyHidden ? h('button', { type: 'button', 'class': 'btn', 'data-key': 'clear', onclick: clearAll }, 'Clear search and kinds') :
            early ? h('button', { type: 'button', 'class': 'btn', 'data-key': 'past2', onclick: function () { S.past = true; sync(); paint(); } }, 'Show dates already past') : null]);
      }
      return h('div', { 'class': 'cl-list' }, groups.map(function (g) {
        return h('section', { 'class': 'cl-lgrp', 'aria-label': g.title }, [h('h3', { text: g.title }), h('ul', null, g.rows.map(function (e) {
          return h('li', { 'class': 'cl-lrow' + (vis[e.id] === 'dim' ? ' dim' : ''), 'data-id': e.id }, [
            h('span', { 'class': 'cl-ld', text: e.s === e.e ? DOW[dowOf(e.s)].slice(0, 3) + ' ' + shortOf(e.s) : rangeText(e.s, e.e) }),
            h('button', { type: 'button', 'class': 'cl-lt', 'aria-label': evLabel(e), onclick: function () { openEvent(e); } }, e.label), kindChip(e.kind),
            e.note ? h('small', { 'class': 'cl-note cl-lnote', text: e.note }) : null]);
        }))]);
      }));
    }
    function statusText() {
      var sh = shown().map(function (x) { return x.e; });
      /* the List leaves out dates already past, so it counts the rows it lists */
      var n = S.view === 'list' ? upcoming(sh, S.today, S.past).reduce(function (t, g) { return t + g.rows.length; }, 0) : sh.length;
      var bits = [VIEWS.filter(function (v) { return v[0] === S.view; })[0][1] + ' view. ', Util.plural(n, 'date') + ' shown.'];
      if (S.q.trim()) { bits.push(S.view === 'list' ? ' Only dates that match "' + S.q.trim() + '".' : ' Dates that match "' + S.q.trim() + '" stay in colour, the others are grey.'); }
      if (S.focus.length) { bits.push(' Focused on ' + S.focus.map(function (k) { return KIND_BY[k].label; }).join(' and ') + (S.hide ? '; the other kinds are hidden.' : '; the other kinds are grey.')); }
      return bits.join('');
    }
    function paint() {
      var e = V.els, b = bounds(S.events);
      Util.clear(e.body);
      e.body.appendChild(S.view === 'month' ? monthNode() : S.view === 'term' ? termNode() : listNode());
      e.status.textContent = statusText();
      e.title.textContent = MON[S.m] + ' ' + S.y;
      var i = monthIndex(S.y, S.m);
      e.prev.disabled = i <= monthIndex(partsOf(b.min).y, partsOf(b.min).m);
      e.next.disabled = i >= monthIndex(partsOf(b.max).y, partsOf(b.max).m);
      e.printhead.textContent = 'Key dates, ' + (S.view === 'month' ? 'Month view: ' + MON[S.m] + ' ' + S.y : S.view === 'term' ? 'Term view: ' + Util.fmtDate(b.min, true) + ' to ' + Util.fmtDate(b.max, true) : 'List view: ' + (S.past ? 'all dates' : 'from ' + longOf(S.today))) + (S.q.trim() ? '. Search: "' + S.q.trim() + '"' : '') + (S.focus.length ? '. Kinds: ' + S.focus.map(function (k) { return KIND_BY[k].label; }).join(', ') + (S.hide ? ' only' : ' (the others grey)') : '') + '. Printed ' + longOf(S.today) + '.';
    }
    function sync() {
      var e = V.els, anyFocus = S.focus.length > 0;
      e.views.forEach(function (v) { v.el.setAttribute('aria-pressed', String(S.view === v.id)); });
      e.kinds.forEach(function (k) {
        var on = S.focus.indexOf(k.id) >= 0;
        k.el.setAttribute('aria-pressed', String(on));
        k.el.classList.toggle('dim', anyFocus && !on);
      });
      e.hidewrap.hidden = !anyFocus; e.showall.hidden = !anyFocus; e.kindhint.hidden = anyFocus;
      e.hide.checked = S.hide && anyFocus;
      e.mhead.hidden = S.view !== 'month'; e.listbar.hidden = S.view !== 'list';
      e.past.checked = S.past;
      document.body.setAttribute('data-calview', S.view);
    }
    function clearAll() { S.focus = []; S.hide = false; S.q = ''; V.els.q.value = ''; sync(); paint(); V.els.q.focus(); }
    function setView(v) { S.view = v; sync(); paint(); }
    /* the arrow that reaches the end of the data turns itself off, so focus moves to the other arrow instead of being lost */
    function go(delta) {
      var i = monthIndex(S.y, S.m) + delta, e = V.els;
      S.y = Math.floor(i / 12); S.m = i % 12; paint();
      if (document.activeElement && document.activeElement.disabled) { (delta > 0 ? e.prev : e.next).focus(); }
    }

    function build(ctx) {
      var events = normalize(Data.manifest() ? Data.manifest().key_dates : []), today = Util.todayIso(), view = VIEWS.some(function (v) { return v[0] === ctx.query.view; }) ? ctx.query.view : 'month';
      var b = bounds(events), generated = Data.manifest() && Data.manifest().generated_at;
      var covers = b ? 'Covers ' + Util.fmtDate(b.min, true) + ' to ' + Util.fmtDate(b.max, true) : '';
      var asOf = [generated && Util.parseDate(generated) ? 'From BigBoard, as of ' + Util.fmtDate(generated, true) : 'From BigBoard', covers].filter(Boolean).join(' · ');
      var head = UI.note({ cls: 'mg-head cl-head', tag: 'header' }, [
        h('span', { 'class': 'mg-kick', text: 'Key dates' }),
        h('div', { 'class': 'mg-titleline' }, [h('h1', { id: 'page-title', text: 'Calendar' }), h('span', { 'class': 'mg-sub', text: 'View only, nothing is added to your cart' }),
          h('div', { 'class': 'mg-acts cl-noprint' }, [UI.link({ href: Router.href('master'), text: 'Master schedule', cls: 'cl-master' }), UI.link({ href: Router.href('rooms'), text: 'Rooms', cls: 'cl-rooms' })])]),
        h('p', { 'class': 'cl-lead', text: 'When registration opens and closes, and when scheduling and requests are open.' }),
        h('span', { 'class': 'mg-asof', text: asOf })]);
      var back = UI.back('#/', 'Back to the menu');
      if (!events.length) {
        V = { els: {} };
        return [back, head, UI.note({ cls: 'cl-empty', id: 'cl-empty' }, [h('h2', { text: 'No key dates are published yet' }),
          h('p', { text: 'BigBoard has not published any registration, scheduling or department dates. When it does, they appear here in a month, term and list view.' }),
          h('p', { 'class': 'hint', text: 'In the meantime the Master schedule and Rooms show what is scheduled.' })])];
      }
      S = freshState(events, today, view);
      var els = { views: [], kinds: [] };
      V = { els: els };
      els.views = VIEWS.map(function (v) { return { id: v[0], el: h('button', { type: 'button', 'data-key': 'view:' + v[0], 'aria-pressed': 'false', onclick: function () { setView(v[0]); } }, v[1]) }; });
      els.q = h('input', { type: 'search', id: 'cl-q', 'class': 'cl-q', autocomplete: 'off', placeholder: 'Title, note or date', oninput: function () { S.q = els.q.value; paint(); } });
      els.kinds = KINDS.map(function (k) {
        var n = events.filter(function (e) { return e.kind === k.id; }).length;
        return { id: k.id, el: h('button', { type: 'button', 'class': 'cl-kc k-' + k.id, 'data-key': 'kind:' + k.id, 'aria-pressed': 'false', 'aria-label': k.label + ', ' + Util.plural(n, 'date') + '. Press to focus on this kind.',
          onclick: function () { var i = S.focus.indexOf(k.id); if (i >= 0) { S.focus.splice(i, 1); } else { S.focus.push(k.id); } sync(); paint(); } },
          [h('span', { 'class': 'cl-mk mk-' + k.mark, 'aria-hidden': 'true' }), h('span', { 'class': 'cl-kl', text: k.label }), h('span', { 'class': 'cl-cnt', text: String(n) })]) };
      });
      els.hide = h('input', { type: 'checkbox', id: 'cl-hide', 'data-key': 'hide', onchange: function () { S.hide = els.hide.checked; sync(); paint(); } });
      els.hidewrap = h('label', { 'class': 'cl-chk', 'for': 'cl-hide' }, [els.hide, 'Hide the others']);
      els.showall = h('button', { type: 'button', 'class': 'btn sm', 'data-key': 'showall', onclick: function () { S.focus = []; S.hide = false; sync(); paint(); els.kinds[0].el.focus(); } }, 'Show all');
      els.kindhint = h('span', { 'class': 'hint cl-kh', text: 'Press a kind to focus on it. The others turn grey.' });
      els.status = h('p', { 'class': 'cl-status', role: 'status' });
      els.title = h('h2', { 'class': 'cl-mt', 'aria-live': 'polite' });
      els.prev = h('button', { type: 'button', 'class': 'btn cl-nav', 'data-key': 'prev', 'aria-label': 'Previous month', onclick: function () { go(-1); } }, '‹');
      els.next = h('button', { type: 'button', 'class': 'btn cl-nav', 'data-key': 'next', 'aria-label': 'Next month', onclick: function () { go(1); } }, '›');
      els.today = h('button', { type: 'button', 'class': 'btn', 'data-key': 'today', onclick: function () { var sm = startMonth(S.events, S.today); S.y = sm.y; S.m = sm.m; paint(); } }, 'Today');
      els.mhead = h('div', { 'class': 'cl-mhead cl-noprint' }, [els.prev, els.title, els.next, els.today]);
      els.past = h('input', { type: 'checkbox', id: 'cl-past', 'data-key': 'past', onchange: function () { S.past = els.past.checked; paint(); } });
      els.listbar = h('div', { 'class': 'cl-listbar cl-noprint' }, [h('label', { 'class': 'cl-chk', 'for': 'cl-past' }, [els.past, 'Include dates already past']), h('span', { 'class': 'hint', text: 'Otherwise the list starts today.' })]);
      els.body = h('div', { 'class': 'cl-body' });
      els.printhead = h('p', { 'class': 'cl-printhead' });
      var card = UI.note({ cls: 'mg-card cl-card', id: 'cl-card' }, [
        h('div', { 'class': 'cl-row cl-noprint' }, [h('div', { 'class': 'cl-seg', role: 'group', 'aria-label': 'View' }, els.views.map(function (v) { return v.el; })),
          h('div', { 'class': 'cl-search' }, [h('label', { 'class': 'mg-fl', 'for': 'cl-q', text: 'Search' }), els.q]),
          h('span', { 'class': 'cl-sp' }), h('button', { type: 'button', 'class': 'btn', 'data-key': 'print', onclick: function () { try { window.print(); } catch (e) { /* a browser with no print */ } } }, 'Print')]),
        h('div', { 'class': 'cl-row cl-kinds cl-noprint', role: 'group', 'aria-label': 'Kinds of dates' }, [h('span', { 'class': 'mg-fl', 'aria-hidden': 'true', text: 'Show' })].concat(els.kinds.map(function (k) { return k.el; }), [els.hidewrap, els.showall, els.kindhint])),
        els.printhead,
        els.status, els.mhead, els.listbar, els.body,
        h('p', { 'class': 'hint cl-foot cl-noprint', text: 'Dates come from BigBoard. This page is view only: nothing here can be added, changed or saved, and nothing goes in your cart.' })]);
      card.setAttribute('aria-label', 'Key dates calendar');
      sync(); paint();
      return [back, head, card];
    }

    Boards.register('calendar', { title: 'Calendar', needsTerm: false, render: function (ctx) { return build(ctx); } });

    return { state: function () { return S ? { view: S.view, y: S.y, m: S.m, focus: S.focus.slice(), hide: S.hide, q: S.q, past: S.past, today: S.today } : null; },
      pure: { validIso: validIso, numOf: numOf, fromNum: fromNum, daysIn: daysIn, dowOf: dowOf, kindOf: kindOf, normalize: normalize, bounds: bounds, startMonth: startMonth, monthDays: monthDays,
        monthsBetween: monthsBetween, eventsOn: eventsOn, visibility: visibility, upcoming: upcoming, stripItems: stripItems, haystack: haystack, rangeText: rangeText, whenText: whenText, KINDS: KINDS } };
  })();

  /* ======================================================================= 12  CORK */
  var Cork = window.Cork = {
    version: VERSION,
    /* modules, so later boards and tests can reach everything through one name */
    util: Util, fields: Fields, forms: Forms, data: Data, cart: Cart, wire: Wire, transport: Transport, pure: Pure, ui: UI, shell: Shell, router: Router, boards: Boards, search: Search, detail: Detail, master: Master, rooms: Rooms, calendar: Calendar, edit: Edit, add: Add, remove: Remove, checkout: Checkout, offer: Offer,
    /* state and navigation */
    on: Bus.on, emit: Bus.emit,
    term: function () { return State.term; }, termInfo: function () { return Data.termInfo(State.term); }, setTerm: setTerm,
    canRequest: function () { return Data.isOpen(State.term); },
    mode: function () { return State.mode; }, setMode: setMode,
    go: Router.go, href: Router.href, meetingText: meetingText, meetingsText: meetingsText,
    limits: LIMITS, kinds: WIRE_KIND, cancelAck: CANCEL_ACK, dataPrefix: DATA_PREFIX,
    /* names carried over from the first site */
    validWebappUrl: Wire.validWebappUrl, buildIcs: Pure.buildIcs, icsUntil: Pure.icsUntil, freeRooms: Pure.freeRooms,
    norm: Util.norm, fmtTime: Util.fmtTime,
    ready: null
  };

  Cork.ready = Data.loadManifest().then(function () {
    var saved = Util.store.get(KEYS.term), mode = Util.store.get(KEYS.mode);
    State.term = Data.termInfo(saved) ? saved : Data.defaultTerm();
    State.mode = SEARCH_MODES.indexOf(mode) >= 0 ? mode : 'edit';
    Shell.mount();
    Router.start();
  }).catch(function (err) { Shell.fatal(err); });
})();
