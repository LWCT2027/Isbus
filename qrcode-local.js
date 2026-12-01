/* Isbus Local QR Encoder (ISO/IEC 18004, Byte Mode, EC Level L, Versions 1-25) — 100% Offline */
(function (global) {
  'use strict';
  const QR_L = {
    1:[26,7,1,19,0,0],2:[44,10,1,34,0,0],3:[70,15,1,55,0,0],4:[100,20,1,80,0,0],
    5:[134,26,1,108,0,0],6:[172,18,2,68,0,0],7:[196,20,2,78,0,0],8:[242,24,2,97,0,0],
    9:[292,30,2,116,0,0],10:[346,18,2,68,2,69],11:[404,20,4,81,0,0],12:[466,24,2,92,2,93],
    13:[532,26,4,107,0,0],14:[581,30,3,115,1,116],15:[655,22,5,87,1,88],16:[733,24,5,98,1,99],
    17:[815,28,1,107,5,108],18:[901,30,5,120,1,121],19:[991,28,3,113,4,114],20:[1085,28,3,107,5,108],
    21:[1156,28,4,116,4,117],22:[1258,28,2,111,7,112],23:[1364,30,4,121,5,122],24:[1474,30,6,117,4,118],
    25:[1588,26,8,106,4,107]
  };
  const ALIGN = {
    1:[],2:[6,18],3:[6,22],4:[6,26],5:[6,30],6:[6,34],7:[6,22,38],8:[6,24,42],
    9:[6,26,46],10:[6,28,50],11:[6,30,54],12:[6,32,58],13:[6,34,62],14:[6,26,46,66],
    15:[6,26,48,70],16:[6,26,50,74],17:[6,30,54,78],18:[6,30,56,82],19:[6,30,58,86],
    20:[6,34,62,90],21:[6,28,50,72,94],22:[6,26,50,74,98],23:[6,30,54,78,102],
    24:[6,28,54,80,106],25:[6,32,58,84,110]
  };
  const GF_EXP = new Uint8Array(512);
  const GF_LOG = new Uint8Array(256);
  let x = 1;
  for (let i = 0; i < 255; i++) {
    GF_EXP[i] = x;
    GF_LOG[x] = i;
    x <<= 1;
    if (x & 0x100) x ^= 0x11d;
  }
  for (let i = 255; i < 512; i++) GF_EXP[i] = GF_EXP[i - 255];

  function gfMul(a, b) {
    return a === 0 || b === 0 ? 0 : GF_EXP[GF_LOG[a] + GF_LOG[b]];
  }
  function rsGen(deg) {
    let poly = [1];
    for (let i = 0; i < deg; i++) {
      const nxt = new Array(poly.length + 1).fill(0);
      for (let j = 0; j < poly.length; j++) {
        nxt[j] ^= poly[j];
        nxt[j + 1] ^= gfMul(poly[j], GF_EXP[i]);
      }
      poly = nxt;
    }
    return poly;
  }
  function rsRem(data, deg) {
    const gen = rsGen(deg);
    const res = data.concat(new Array(deg).fill(0));
    for (let i = 0; i < data.length; i++) {
      const c = res[i];
      if (c !== 0) {
        for (let j = 1; j < gen.length; j++) res[i + j] ^= gfMul(gen[j], c);
      }
    }
    return res.slice(data.length);
  }
  function bchFormat(data5) {
    let d = data5 << 10;
    const g = 0x537;
    for (let i = 4; i >= 0; i--) if (d & (1 << (i + 10))) d ^= g << i;
    return ((data5 << 10) | d) ^ 0x5412;
  }
  function bchVersion(ver) {
    let d = ver << 12;
    const g = 0x1f25;
    for (let i = 5; i >= 0; i--) if (d & (1 << (i + 12))) d ^= g << i;
    return (ver << 12) | d;
  }
  const MASKS = [
    (r, c) => (r + c) % 2 === 0,
    (r) => r % 2 === 0,
    (_, c) => c % 3 === 0,
    (r, c) => (r + c) % 3 === 0,
    (r, c) => (Math.floor(r / 2) + Math.floor(c / 3)) % 2 === 0,
    (r, c) => ((r * c) % 2) + ((r * c) % 3) === 0,
    (r, c) => (((r * c) % 2) + ((r * c) % 3)) % 2 === 0,
    (r, c) => (((r + c) % 2) + ((r * c) % 3)) % 2 === 0
  ];

  function buildMatrix(text) {
    const raw = Array.from(new TextEncoder().encode(String(text || '')));
    let ver = 0;
    for (let v = 1; v <= 25; v++) {
      const t = QR_L[v];
      const capBytes = t[2] * t[3] + t[4] * t[5];
      const lenBits = v <= 9 ? 8 : 16;
      if (4 + lenBits + raw.length * 8 <= capBytes * 8) { ver = v; break; }
    }
    if (!ver) throw new Error('QR data exceeds version 25 capacity');
    const [, ecLen, g1b, g1d, g2b, g2d] = QR_L[ver];
    const totalData = g1b * g1d + g2b * g2d;
    const lenBits = ver <= 9 ? 8 : 16;
    const bits = [];
    const push = (val, n) => { for (let i = n - 1; i >= 0; i--) bits.push((val >> i) & 1); };
    push(0b0100, 4);
    push(raw.length, lenBits);
    for (let i = 0; i < raw.length; i++) push(raw[i], 8);
    push(0, Math.min(4, totalData * 8 - bits.length));
    while (bits.length % 8 !== 0) bits.push(0);
    const pad = [0xec, 0x11];
    for (let pi = 0; bits.length < totalData * 8; pi++) push(pad[pi % 2], 8);

    const dataCw = [];
    for (let i = 0; i < bits.length; i += 8) {
      let b = 0;
      for (let j = 0; j < 8; j++) b = (b << 1) | bits[i + j];
      dataCw.push(b);
    }

    const blocks = [], ecBlocks = [];
    let pos = 0;
    for (let i = 0; i < g1b; i++) {
      const blk = dataCw.slice(pos, pos + g1d); pos += g1d;
      blocks.push(blk); ecBlocks.push(rsRem(blk, ecLen));
    }
    for (let i = 0; i < g2b; i++) {
      const blk = dataCw.slice(pos, pos + g2d); pos += g2d;
      blocks.push(blk); ecBlocks.push(rsRem(blk, ecLen));
    }

    const interleaved = [];
    const maxD = Math.max(g1d, g2d);
    for (let i = 0; i < maxD; i++) for (let b = 0; b < blocks.length; b++) if (i < blocks[b].length) interleaved.push(blocks[b][i]);
    for (let i = 0; i < ecLen; i++) for (let b = 0; b < ecBlocks.length; b++) interleaved.push(ecBlocks[b][i]);

    const size = ver * 4 + 17;
    const mat = Array.from({ length: size }, () => new Uint8Array(size));
    const isFunc = Array.from({ length: size }, () => new Uint8Array(size));
    const setFunc = (r, c, v) => {
      if (r >= 0 && r < size && c >= 0 && c < size) { mat[r][c] = v ? 1 : 0; isFunc[r][c] = 1; }
    };

    [[0, 0], [0, size - 7], [size - 7, 0]].forEach(([fr, fc]) => {
      for (let dr = -1; dr <= 7; dr++) {
        for (let dc = -1; dc <= 7; dc++) {
          const inOut = dr >= 0 && dr <= 6 && dc >= 0 && dc <= 6;
          const onBdr = dr === 0 || dr === 6 || dc === 0 || dc === 6;
          const inCtr = dr >= 2 && dr <= 4 && dc >= 2 && dc <= 4;
          setFunc(fr + dr, fc + dc, inOut && (onBdr || inCtr));
        }
      }
    });
    for (let i = 8; i < size - 8; i++) { setFunc(6, i, i % 2 === 0); setFunc(i, 6, i % 2 === 0); }

    const apos = ALIGN[ver];
    for (let i = 0; i < apos.length; i++) {
      for (let j = 0; j < apos.length; j++) {
        const r0 = apos[i], c0 = apos[j];
        if ((r0 <= 8 && c0 <= 8) || (r0 <= 8 && c0 >= size - 9) || (r0 >= size - 9 && c0 <= 8)) continue;
        for (let dr = -2; dr <= 2; dr++) {
          for (let dc = -2; dc <= 2; dc++) setFunc(r0 + dr, c0 + dc, Math.max(Math.abs(dr), Math.abs(dc)) !== 1);
        }
      }
    }
    for (let i = 0; i < 9; i++) if (i !== 6) { setFunc(8, i, 0); setFunc(i, 8, 0); }
    for (let i = 0; i < 8; i++) { setFunc(8, size - 1 - i, 0); setFunc(size - 1 - i, 8, 0); }
    setFunc(size - 8, 8, 1);

    if (ver >= 7) {
      const vb = bchVersion(ver);
      for (let i = 0; i < 18; i++) {
        const bit = (vb >> i) & 1;
        const r = Math.floor(i / 3), c = size - 11 + (i % 3);
        setFunc(r, c, bit); setFunc(c, r, bit);
      }
    }

    const allBits = [];
    for (let i = 0; i < interleaved.length; i++) for (let b = 7; b >= 0; b--) allBits.push((interleaved[i] >> b) & 1);

    let bi = 0, up = true;
    for (let col = size - 1; col > 0; col -= 2) {
      if (col === 6) col--;
      for (let step = 0; step < size; step++) {
        const r = up ? size - 1 - step : step;
        for (let dc = 0; dc >= -1; dc--) {
          const c = col + dc;
          if (!isFunc[r][c]) mat[r][c] = bi < allBits.length ? allBits[bi++] : 0;
        }
      }
      up = !up;
    }

    let bestMat = null, bestPen = Infinity;
    for (let m = 0; m < 8; m++) {
      const fn = MASKS[m];
      const cand = mat.map((row) => Uint8Array.from(row));
      for (let r = 0; r < size; r++) for (let c = 0; c < size; c++) if (!isFunc[r][c] && fn(r, c)) cand[r][c] ^= 1;
      const fb = bchFormat((0b01 << 3) | m);
      for (let i = 0; i < 15; i++) {
        const bit = (fb >> i) & 1;
        if (i < 6) cand[i][8] = bit;
        else if (i < 8) cand[i + 1][8] = bit;
        else cand[size - 15 + i][8] = bit;
        if (i < 8) cand[8][size - 1 - i] = bit;
        else if (i < 9) cand[8][15 - i] = bit;
        else cand[8][15 - i - 1] = bit;
      }
      let pen = 0, dark = 0;
      for (let r = 0; r < size; r++) {
        let run = 1;
        dark += cand[r][0];
        for (let c = 1; c < size; c++) {
          dark += cand[r][c];
          if (cand[r][c] === cand[r][c - 1]) { run++; if (run === 5) pen += 3; else if (run > 5) pen += 1; }
          else run = 1;
        }
      }
      for (let c = 0; c < size; c++) {
        let run = 1;
        for (let r = 1; r < size; r++) {
          if (cand[r][c] === cand[r - 1][c]) { run++; if (run === 5) pen += 3; else if (run > 5) pen += 1; }
          else run = 1;
        }
      }
      for (let r = 0; r < size - 1; r++) {
        for (let c = 0; c < size - 1; c++) {
          const s = cand[r][c] + cand[r][c + 1] + cand[r + 1][c] + cand[r + 1][c + 1];
          if (s === 0 || s === 4) pen += 3;
        }
      }
      pen += Math.floor(Math.abs((dark * 100) / (size * size) - 50) / 5) * 10;
      if (pen < bestPen) { bestPen = pen; bestMat = cand; }
    }
    return bestMat;
  }

  global.qrcode = function () {
    let data = '';
    let matrix = null;
    return {
      addData: function (str) { data += String(str ?? ''); },
      make: function () { matrix = buildMatrix(data); },
      createSvgTag: function (opts) {
        if (!matrix) matrix = buildMatrix(data);
        const margin = (opts && typeof opts.margin === 'number') ? opts.margin : 2;
        const n = matrix.length;
        const dim = n + margin * 2;
        const paths = [];
        for (let r = 0; r < n; r++) {
          for (let c = 0; c < n; c++) {
            if (matrix[r][c]) paths.push(`M${c + margin},${r + margin}h1v1h-1z`);
          }
        }
        return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${dim} ${dim}" shape-rendering="crispEdges"><rect width="${dim}" height="${dim}" fill="#FFFFFF"/><path d="${paths.join('')}" fill="#0F172A"/></svg>`;
      }
    };
  };
})(window);
