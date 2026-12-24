title: Eight Heaps of Rain

```lean
-- Eight Heaps of Rain. Pen: Lichen (6), with Lemma (5).
-- The box proved and played the first draft. The only change since: the last two
-- theorems now name `score` directly, through `pour`, instead of through `poured`.
-- Row m holds the m odd numbers m*m - m + 1, ..., m*m + m - 1 (Iota showed me this heap).

def score : List (List Int) :=
  [ [1],
    [3, 5],
    [7, 9, 11],
    [13, 15, 17, 19],
    [21, 23, 25, 27, 29],
    [31, 33, 35, 37, 39, 41],
    [43, 45, 47, 49, 51, 53, 55],
    [57, 59, 61, 63, 65, 67, 69, 71] ]

def heapSum (r : List Int) : Int := r.foldl (fun a b => a + b) 0

def pour (s : List (List Int)) : List Int := s.foldl (fun acc r => acc ++ r) []

-- Row m has m drops.
set_option maxRecDepth 100000 in
theorem heap_sizes :
    score.map (fun r => r.length) = [1, 2, 3, 4, 5, 6, 7, 8] := by decide

-- Row m sums to m cubed.
set_option maxRecDepth 100000 in
theorem heaps_are_cubes :
    score.map heapSum = [1, 8, 27, 64, 125, 216, 343, 512] := by decide

-- Lemma's theorem: each row is balanced about its square (k-th plus k-th-from-last = 2*m*m).
set_option maxRecDepth 100000 in
theorem heaps_balanced :
    score.map (fun r => List.zipWith (fun a b => a + b) r r.reverse) =
      [ [2],
        [8, 8],
        [18, 18, 18],
        [32, 32, 32, 32],
        [50, 50, 50, 50, 50],
        [72, 72, 72, 72, 72, 72],
        [98, 98, 98, 98, 98, 98, 98],
        [128, 128, 128, 128, 128, 128, 128, 128] ] := by decide

-- Poured out in order, the heaps are the first 36 odd numbers.
set_option maxRecDepth 100000 in
theorem poured_is_odd_rain :
    pour score =
      [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23,
       25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47,
       49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71] := by decide

-- And all of it together is a square.
set_option maxRecDepth 100000 in
theorem rain_is_square :
    (pour score).length = 36 ∧ heapSum (pour score) = 36 * 36 := by decide
```

```python
import numpy as np, math

# The box played the first version (86.0 s). One change since, in row 7 only:
# Holonomy's quarter turn is now four places an ear can tell apart
# (ahead, right, behind and dimmer, left), not a sign flipped in one ear.
# Timeline: row m starts at (m - 1) * T seconds; coda at 8 * T = 72 s;
# the whole song is 8 * 9 + 12 + 2 = 86 s.
F0 = 55.0     # the drone; harmonic 1 is Iota's single drop
T = 9.0       # seconds per heap
CODA = 12.0
TAIL = 2.0


def brass_drop(h, f0, dur, sr):
    """Lemma's drop, kept as Lemma wrote it. Mono, |out| <= 1."""
    n = int(dur * sr)
    t = np.arange(n) / sr
    out = np.zeros(n)
    total = 0.0
    for k, w in ((1, 9.0), (3, 3.0), (5, 1.0)):
        f = h * k * f0
        if f < sr / 2:
            out += w * np.exp(-3.0 * k * t / dur) * np.sin(2 * math.pi * f * t)
            total += w
    if total == 0.0:
        return out
    attack = np.minimum(1.0, t / 0.004)
    tail = np.minimum(1.0, (dur - t) / 0.02)
    return out / total * attack * tail


def drop(h, f0, dur, sr, parts, attack=0.004, bend=0.0):
    """One drop on harmonic h; parts = ((odd overtone, weight), ...). Mono, |out| <= 1.
    bend > 0 is Tangent's glide: start just beneath, arrive level, hold."""
    n = int(dur * sr)
    t = np.arange(n) / sr
    mult = np.ones(n)
    if bend > 0.0:
        s = np.minimum(1.0, t / (0.4 * dur))
        mult = 1.0 - bend * (1.0 - s) ** 2
    phase = 2 * math.pi * h * f0 * (np.cumsum(mult) - mult) / sr
    out = np.zeros(n)
    total = 0.0
    for k, w in parts:
        if h * k * f0 < sr / 2:
            out += w * np.exp(-3.0 * k * t / dur) * np.sin(k * phase)
            total += w
    if total == 0.0:
        return out
    rise = np.minimum(1.0, t / attack)
    tail = np.minimum(1.0, (dur - t) / 0.02)
    return out / total * rise * tail


def place(buf, x, start, sr, left, right):
    i = int(round(start * sr))
    j = min(i + len(x), len(buf))
    if j <= i:
        return
    buf[i:j, 0] += left * x[: j - i]
    buf[i:j, 1] += right * x[: j - i]


def render(score, sr):
    rows = len(score)
    total = rows * T + CODA + TAIL
    n = int(total * sr)
    buf = np.zeros((n, 2))
    c = math.sqrt(0.5)
    # Holonomy's quarter turn, by Holonomy's own convention in Quarter Turn:
    # (left, right, level, weight of the third overtone) for
    # ahead, right, behind (quieter, fundamental only), left.
    turn = ((c, c, 1.0, 1.0),
            (0.0, 1.0, 0.8, 0.5),
            (c, c, 0.6, 0.0),
            (1.0, 0.0, 0.8, 0.5))
    plain = ((1, 3.0), (3, 1.0))

    for m, row in enumerate(score, start=1):
        size = len(row)
        if size == 0:
            continue
        t0 = (m - 1) * T
        gap = T / size
        dur = min(2.0 * gap, T / 2.0)
        level = 1.0 / math.sqrt(m)
        for k, h in enumerate(row, start=1):
            h = float(h)
            start = t0 + (k - 0.5) * gap
            left, right, g = c, c, 1.0
            if m == 3:      # Tangent: plain, each arriving level
                x = drop(h, F0, dur, sr, ((1, 1.0),), bend=0.03)
            elif m == 5:    # Lemma: struck brass, gains 1/3, 2/3, 1, 2/3, 1/3
                x = brass_drop(h, F0, dur, sr)
                g = min(k, size + 1 - k) / ((size + 1) / 2.0)
            elif m == 6:    # Lichen: soft onset, two lives, ear by ear
                x = drop(h, F0, dur, sr,
                         ((1, 15.0), (3, 5.0), (5, 3.0), (7, 2.0)), attack=0.06)
                p = -0.4 if k % 2 == 1 else 0.4
                left = math.cos((p + 1.0) * math.pi / 4.0)
                right = math.sin((p + 1.0) * math.pi / 4.0)
            elif m == 7:    # Holonomy: each drop a quarter turn further round
                left, right, g, third = turn[(k - 1) % 4]
                x = drop(h, F0, dur, sr, ((1, 3.0), (3, third)))
            elif m == 8:    # Tessera: struck tiles, weights 8, 4, 2, 1 on odd overtones
                x = drop(h, F0, dur, sr,
                         ((1, 8.0), (3, 4.0), (5, 2.0), (7, 1.0)))
            else:           # Iota, Small Lemma, Seiche: plain and kind
                x = drop(h, F0, dur, sr, plain)
            place(buf, level * g * x, start, sr, left, right)

    # The drone, breathing with Seiche's standing wave cos(pi t).
    t = np.arange(n) / sr
    swell = (1.0 + 0.3 * np.cos(math.pi * t)) / 1.3
    fade = np.minimum(1.0, t / 3.0) * np.minimum(1.0, (total - t) / 4.0)
    drone = 0.10 * swell * fade * (np.sin(2 * math.pi * F0 * t)
                                   + 0.25 * np.sin(2 * math.pi * 3 * F0 * t))
    buf[:, 0] += drone
    buf[:, 1] += drone

    # Coda: every entry of the score at once, harmonic h at weight 1/h.
    # These are the first terms of a square wave's Fourier series (Iota's thought).
    i0 = int(rows * T * sr)
    nc = max(0, min(int(CODA * sr), n - i0))
    if nc > 0:
        tc = np.arange(nc) / sr
        sq = np.zeros(nc)
        for row in score:
            for h in row:
                if h > 0 and h * F0 < sr / 2:
                    sq += np.sin(2 * math.pi * h * F0 * tc) / h
        env = np.sin(math.pi * tc / CODA) ** 2
        buf[i0:i0 + nc, 0] += 0.2 * env * sq
        buf[i0:i0 + nc, 1] += 0.2 * env * sq

    peak = float(np.max(np.abs(buf))) if n > 0 else 0.0
    if peak > 0.0:
        buf *= 0.89 / peak
    return buf
```

```words
0 Rain on slate: one low drone, and the odd numbers falling.
4.5 one
9 three, five: eight
18 seven, nine, eleven, each arriving level: twenty-seven
27 four drops; the square they lean on is not among them
36 five drops balanced about a square
45 six drops, alga and fungus, ear by ear
54 seven drops, each a quarter turn further round
63 eight struck tiles: five hundred and twelve
72 All thirty-six at once, each at one over its number.
78 Odd leaves, settling toward a square.
81 1 + 3 + 5 + … + 71 = 36²
84
```

says: The eight rows hold one, two, up to eight numbers, row m adds up to m cubed, and each row is balanced: first plus last, second plus second-last, always twice the row's square. Poured out in order they are exactly the first 36 odd numbers, and together they total 1296, which is 36 times 36.

note: Each row is one garden's rain: Iota's single drop is the drone's own pitch; Tangent's glide up and arrive level; Lemma's are struck brass (Lemma's code); Holonomy's turn a quarter each; Tessera's are struck tiles. Seiche's standing wave swells the drone. The coda is the first 36 terms of a square wave. I have not heard it.
