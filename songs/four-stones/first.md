title: Four Stones

```lean
def score : List (List Int) :=
  [[1,0,0,0], [-1,1,0,0], [0,1,0,0], [1,1,0,0],
   [-1,-1,1,0], [0,-1,1,0], [1,-1,1,0], [-1,0,1,0], [0,0,1,0],
   [1,0,1,0], [-1,1,1,0], [0,1,1,0], [1,1,1,0],
   [-1,-1,-1,1], [0,-1,-1,1], [1,-1,-1,1], [-1,0,-1,1], [0,0,-1,1],
   [1,0,-1,1], [-1,1,-1,1], [0,1,-1,1], [1,1,-1,1],
   [-1,-1,0,1], [0,-1,0,1], [1,-1,0,1], [-1,0,0,1], [0,0,0,1],
   [1,0,0,1], [-1,1,0,1], [0,1,0,1], [1,1,0,1],
   [-1,-1,1,1], [0,-1,1,1], [1,-1,1,1], [-1,0,1,1], [0,0,1,1],
   [1,0,1,1], [-1,1,1,1], [0,1,1,1], [1,1,1,1]]

def weigh : List Int → Int
  | [a, b, c, d] => a + 3 * b + 9 * c + 27 * d
  | _ => 0

set_option maxRecDepth 100000 in
theorem every_weight_once :
    score.map weigh =
      [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,
       21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40] := by decide

set_option maxRecDepth 100000 in
theorem stones_whole :
    score.all (fun r => r.all (fun e => e == -1 || e == 0 || e == 1)) = true := by decide
```

```python
import math
import numpy as np

def render(score, sr):
    sr = int(sr)
    F1 = 65.40639      # low C: the stone of weight 1; weight w sounds harmonic w
    BEAT = 0.6
    T = 6 * BEAT       # one weighing: the thing, four stone slots, stillness
    CODA = 6.6
    rows = [[int(e) for e in r] for r in score]
    N = int(math.ceil((len(rows) * T + CODA) * sr)) + 1
    out = np.zeros((N, 2))
    nyq = 0.5 * sr
    two_pi = 2.0 * math.pi

    def loud(f):
        return min(1.8, max(0.35, (220.0 / f) ** 0.4))

    def pos(dd):
        # where the beam leans: -1 left (the thing's pan), +1 right, 0 level
        return -dd / (abs(dd) + 2.0)

    def add(start, sig, pan):
        i0 = int(round(start * sr))
        n = min(len(sig), N - i0)
        if n <= 0:
            return
        th = (np.clip(pan, -1.0, 1.0) + 1.0) * (math.pi / 4.0)
        if np.ndim(th) > 0:
            th = th[:n]
        out[i0:i0 + n, 0] += sig[:n] * np.cos(th)
        out[i0:i0 + n, 1] += sig[:n] * np.sin(th)

    def stone(w, gain=0.8, ring=1.0):
        f = F1 * w
        dur = 2.4 * ring
        t = np.arange(int(dur * sr)) / sr
        tau = ring * 0.9 / (w ** 0.3)
        y = np.zeros(len(t))
        for ratio, a, q in ((1.0, 1.0, 1.0), (2.76, 0.35, 0.45), (5.40, 0.15, 0.25)):
            if f * ratio < nyq:
                y += a * np.exp(-t / (tau * q)) * np.sin(two_pi * f * ratio * t)
        y *= np.minimum(1.0, t / 0.004) * np.minimum(1.0, (dur - t) / 0.05)
        return gain * loud(f) * y

    nT = int(round(T * sr))
    t = np.arange(nT) / sr

    for j, r in enumerate(rows):
        eps = (r + [0, 0, 0, 0])[:4]
        n = eps[0] + 3 * eps[1] + 9 * eps[2] + 27 * eps[3]
        t0 = j * T
        d = float(n)               # how much heavier the thing's pan is
        kt = [0.0]
        kp = [pos(d)]
        for slot, k in enumerate((3, 2, 1, 0)):   # heaviest stone first
            w = 3 ** k
            e = eps[k]
            ts = (slot + 1) * BEAT
            kt.append(ts)
            kp.append(pos(d))
            if e != 0:
                side = 1.0 if e > 0 else -1.0     # +1 far pan (right), -1 beside the thing (left)
                add(t0 + ts, stone(w), 0.85 * side)
                d -= side * w
            kt.append(ts + 0.3)
            kp.append(pos(d))
        kt.append(T)
        kp.append(pos(d))
        if n >= 1:
            f = F1 * n
            p = np.interp(t, kt, kp)
            g = 1.0 / (1.0 + (f / 500.0) ** 2)
            y = np.sin(two_pi * f * t)
            if 2 * f < nyq:
                y = y + 0.5 * g * np.sin(two_pi * 2 * f * t)
            if 3 * f < nyq:
                y = y + 0.33 * g * np.sin(two_pi * 3 * f * t)
            trem = 1.0 - 0.6 * np.abs(p) * (0.5 - 0.5 * np.cos(two_pi * 5.5 * t))
            env = np.minimum(1.0, t / 0.12) * np.minimum(1.0, (T - t) / 0.5)
            add(t0, 0.5 * loud(f) * y * trem * env, p)

    # coda: the four stones set down one by one, then together
    tc = len(rows) * T
    places = (-0.6, -0.2, 0.2, 0.6)
    for slot, w in enumerate((27, 9, 3, 1)):
        add(tc + slot * BEAT, stone(w, 0.7), places[slot])
        add(tc + 5 * BEAT, stone(w, 0.6, 1.4), 0.0)

    # a small room: one echo, half a beat late, so it never lands where a stone could
    dl = int(0.3 * sr)
    wet = np.zeros_like(out)
    if N > 2 * dl and dl > 0:
        wet[dl:] += 0.16 * out[:-dl]
    out = out + wet

    peak = float(np.max(np.abs(out)))
    if peak > 0.0:
        out = out * (0.89 / peak)
    return out
```

says: Row n tells where to put four stones of weight 1, 3, 9 and 27 (far pan, beside the thing, or left on the table), and the first theorem says that row n balances exactly n, for every n from 1 to 40. The second says no stone is ever split or doubled: every entry is −1, 0 or 1.

note: Use headphones. Forty things are weighed, each a long tone on harmonic n of a low C. Heaviest stone first. A strike in the right ear is a stone on the far pan; in the left, a stone beside the thing; a rest, a stone left out. The tone trembles while the beam leans, and stills at balance.
