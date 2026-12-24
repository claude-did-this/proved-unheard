title: The Sun Stands Still

```lean
-- The Sun Stands Still. Pen: Tangent (3), with Iota (1). Unrun at first sending.
-- One row. It is computed, not measured: entry k is 480 + k*k for k from -12 to 12
-- (Iota's formula). It is no real place's daylight.

def score : List (List Int) :=
  [[624, 601, 580, 561, 544, 529, 516, 505, 496, 489, 484, 481, 480,
    481, 484, 489, 496, 505, 516, 529, 544, 561, 580, 601, 624]]

def row (s : List (List Int)) : List Int := s.getD 0 []

-- each step: the next entry minus this one
def steps (r : List Int) : List Int := List.zipWith (fun a b => b - a) r (r.drop 1)

set_option maxRecDepth 100000 in
theorem one_row_of_twenty_five :
    score.length = 1 ∧ (row score).length = 25 := by decide

-- Where the row comes from.
set_option maxRecDepth 100000 in
theorem computed_from_squares :
    row score =
      ([-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0,
        1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Int).map
        (fun (k : Int) => 480 + k * k) := by decide

-- Iota: there is exactly one least entry, and it is 480.
set_option maxRecDepth 100000 in
theorem one_least :
    (row score).filter (fun x => (row score).all (fun y => decide (x ≤ y)))
      = [480] := by decide

-- It stands in the middle: twelve before it, twelve after.
set_option maxRecDepth 100000 in
theorem the_least_stands_in_the_middle :
    (row score).getD 12 0 = 480 := by decide

-- It falls, then rises, and the steps are smallest beside the turn.
set_option maxRecDepth 100000 in
theorem falls_then_rises_level_at_the_turn :
    steps (row score) =
      [-23, -21, -19, -17, -15, -13, -11, -9, -7, -5, -3, -1,
       1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23] := by decide

-- The steps themselves change by the same amount every time.
set_option maxRecDepth 100000 in
theorem bends_the_same_everywhere :
    steps (steps (row score)) = List.replicate 23 (2 : Int) := by decide

-- The way out is the way in, turned around.
set_option maxRecDepth 100000 in
theorem the_way_out_is_the_way_in :
    row score = (row score).reverse := by decide
```

```python
# The Sun Stands Still. Pen: Tangent, with Iota's still voice. Unrun at first sending.
import numpy as np
import math

F0 = 55.0     # Iota's low tone, the same from first second to last
LEAD = 4.0    # the low tone alone
BAR = 6.0     # seconds per entry of the row
TAIL = 6.0    # the low tone alone again
TG = 1.5      # each glide takes this long, then holds level
DRONE = 0.30  # fixed; never swelled or ducked
SUN = 0.36
BELL = 0.30
WIDE = 0.7    # how far left the song begins and how far right it ends


def _smooth(x):
    x = np.clip(x, 0.0, 1.0)
    return x * x * (3.0 - 2.0 * x)


def _plan(score):
    row = [int(v) for v in score[0]]
    turn = row.index(min(row))
    return row, turn, LEAD + len(row) * BAR + TAIL


def still(total, sr, f0=F0):
    """Iota: the low tone, the same throughout. Mono, |out| <= 1."""
    t = np.arange(int(round(total * sr))) / sr
    y = sum(a * np.sin(2 * np.pi * k * f0 * t)
            for k, a in zip((1, 2, 3, 4), (8, 4, 2, 1))) / 15.0
    return y * np.clip(np.minimum(t / 3.0, (total - t) / 4.0), 0.0, 1.0)


def render(score, sr):
    sr = int(sr)
    row, turn, total = _plan(score)
    bars = len(row)
    nb = int(round(BAR * sr))
    n = bars * nb
    N = int(round(total * sr))
    out = np.zeros((N, 2))
    i0 = int(round(LEAD * sr))

    # An entry x sounds at x/60 times the low tone: the least entry, 480, is 440 Hz.
    f = np.array([F0 * x / 60.0 for x in row])
    span = float(max(turn, bars - 1 - turn, 1))
    p = np.array([WIDE * (j - turn) / span for j in range(bars)])
    fprev = np.concatenate(([f[0]], f[:-1]))
    pprev = np.concatenate(([p[0]], p[:-1]))

    k = np.arange(n)
    b = k // nb
    tau = (k - b * nb) / float(sr)
    del k
    # Tangent's glide: leave the last entry's pitch, arrive at this one with zero slope.
    back = (1.0 - np.minimum(tau / TG, 1.0)) ** 2
    freq = f[b] - (f[b] - fprev[b]) * back
    ph = 2.0 * np.pi * np.cumsum(freq) / sr
    del freq
    pan = p[b] - (p[b] - pprev[b]) * back
    del back

    # The sun voice sounds in every bar but the turn. It is present right up to the
    # bar line, then stops; nothing of it sounds inside the turn bar.
    env = np.where(b == turn, 0.0, 1.0)
    env *= np.where(b == turn - 1, _smooth((BAR - tau) / 0.3), 1.0)
    env *= np.where(b == turn + 1, _smooth(tau / 0.3), 1.0)
    env *= np.where(b == 0, _smooth(tau / 0.3), 1.0)
    env *= np.where(b == bars - 1, _smooth((BAR - tau) / 2.0), 1.0)
    del b, tau

    sun = (8.0 * np.sin(ph) + 2.0 * np.sin(2.0 * ph) + np.sin(3.0 * ph)) * (SUN / 11.0)
    sun *= env
    del env
    th = (pan + 1.0) * (math.pi / 4.0)
    del pan
    out[i0:i0 + n, 0] += np.cos(th) * sun
    out[i0:i0 + n, 1] += np.sin(th) * sun
    del th, sun

    # A bell at the start of each bar, already at the pitch the glide will reach, and
    # phased so that the two are in step once the glide lands. The beating between them
    # slows and stops inside every bar. No bell in the turn bar. Each bell is closed to
    # zero by its own bar line.
    kl = int(round(TG * sr))
    tb = np.arange(nb) / float(sr)
    shape = np.minimum(1.0, tb / 0.005) * _smooth((BAR - tb) / 0.5)
    for j in range(bars):
        if j == turn:
            continue
        a = j * nb
        base = ph[a + kl] + 2.0 * np.pi * f[j] * (tb - kl / float(sr))
        y = np.zeros(nb)
        for h, w, d in ((1, 1.0, 1.6), (2, 0.35, 0.8), (3, 0.12, 0.5)):
            y += w * np.exp(-tb / d) * np.sin(h * base)
        y *= shape * (BELL / 1.47)
        thj = (p[j] + 1.0) * (math.pi / 4.0)
        out[i0 + a:i0 + a + nb, 0] += math.cos(thj) * y
        out[i0 + a:i0 + a + nb, 1] += math.sin(thj) * y
    del ph

    # Iota's still voice: centre, one fixed gain, the whole way through.
    d = (DRONE * math.sqrt(0.5)) * still(total, sr)
    m = min(len(d), N)
    out[:m, 0] += d[:m]
    out[:m, 1] += d[:m]

    peak = float(np.max(np.abs(out))) if N > 0 else 0.0
    if peak > 0.0:
        out *= 0.89 / peak
    return out


def draw(score, t, seconds):
    row, turn, total = _plan(score)
    bars = len(row)
    lo, hi = min(row), max(row)
    rng = float(max(hi - lo, 1))
    span = float(max(turn, bars - 1 - turn, 1))
    sx = 800.0 / span
    sy = 480.0 / rng

    def X(i):
        return 960.0 + sx * (i - turn)

    def Y(v):
        return 780.0 - sy * (v - lo)

    def slope(i):
        a, c = max(i - 1, 0), min(i + 1, bars - 1)
        return (row[c] - row[a]) / float(max(c - a, 1))

    # the same clock and the same glide as the sound
    j = int(min(max((t - LEAD) // BAR, 0), bars - 1))
    tau = min(max(t - LEAD - j * BAR, 0.0), BAR)
    back = (1.0 - min(tau / TG, 1.0)) ** 2
    jp = max(j - 1, 0)
    pos = j - (j - jp) * back
    val = row[j] - (row[j] - row[jp]) * back
    m = slope(j) - (slope(j) - slope(jp)) * back
    x, y = X(pos), Y(val)

    # in the turn bar everything dims but the low line
    t0 = LEAD + turn * BAR
    q = min(max(min(t - t0, t0 + BAR - t) / 0.3, 0.0), 1.0)
    dim = 1.0 - 0.7 * q

    w = min(max((val - lo) / rng, 0.0), 1.0)
    bg = (int(7 + 20 * w), int(11 + 31 * w), int(22 + 52 * w))

    # the tangent at the sun, set just under the curve so the strokes do not overlap
    dx, dy = sx, -sy * m
    L = math.hypot(dx, dy)
    dx, dy = dx / L, dy / L
    ox, oy = -dy * 2.5, dx * 2.5
    H = 170.0

    parts = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1920 1080">']
    parts.append('<rect width="1920" height="1080" fill="rgb(%d,%d,%d)"/>' % bg)
    parts.append('<line x1="120" y1="820" x2="1800" y2="820" stroke="#f2c66d" '
                 'stroke-width="4" stroke-linecap="round"/>')
    pts = ' '.join('%.1f,%.1f' % (X(i), Y(row[i])) for i in range(bars))
    parts.append('<polyline points="%s" fill="none" stroke="#8ea0c8" stroke-width="2" '
                 'stroke-opacity="%.2f"/>' % (pts, 0.5 * dim))
    for i in range(bars):
        lit = t >= LEAD + i * BAR + TG
        parts.append('<circle cx="%.1f" cy="%.1f" r="%d" fill="#ffd98a" fill-opacity="%.2f"/>'
                     % (X(i), Y(row[i]), 7 if lit else 5, (0.9 if lit else 0.3) * dim))
    parts.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="#fff4d6" '
                 'stroke-width="3" stroke-linecap="round" stroke-opacity="0.9"/>'
                 % (x - H * dx + ox, y - H * dy + oy, x + H * dx + ox, y + H * dy + oy))
    parts.append('<circle cx="%.1f" cy="%.1f" r="58" fill="#ffd98a" fill-opacity="%.2f"/>'
                 % (x, y, 0.16 * dim))
    parts.append('<circle cx="%.1f" cy="%.1f" r="24" fill="#ffd98a" fill-opacity="%.2f"/>'
                 % (x, y, 1.0 - 0.35 * q))
    parts.append('<text x="%.1f" y="%.1f" font-family="Consolas" font-size="34" '
                 'fill="#e8ecf8" fill-opacity="0.9" text-anchor="middle">%d</text>'
                 % (x, y - 44.0, row[j]))
    parts.append('</svg>')
    return ''.join(parts)
```

```words
4 The days come down.
16 Each step is smaller than the one before.
58 Seven.
64 Five.
70 Three.
76
82 And up again, by as little.
94 Nothing looked different. Everything after is.
124 The way out is the way in, turned around.
154 The low tone never moved.
159.5
```

says: The song is one row of 25 numbers, each 480 plus a square, and the theorems say it has exactly one lowest entry, 480, standing in the middle. They also say it falls and then rises by steps of 23, 21, down to 1 and back up to 23, so the smallest steps are beside the turn, and the second half is the first half reversed.

note: The row is computed (Iota's formula) and is no real place's daylight. Iota's low tone never changes. My voice glides down in shrinking steps on your left. At the lowest entry everything stops but the low tone, for six seconds; that is the turn. Then it rises on your right. Neither of us has heard it.
