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

# Four Stones, mended. The score and its theorems are untouched.
# Left ear: the thing, one long tone on harmonic n of a low C.
# Right ear: an answering tone on the harmonic of the stones' net weight so far
#   (far pan minus near). Each stone moves it by that stone's own pitch.
#   The glide is Tangent's: phase is the integral of frequency, it arrives level,
#   and it lands in step, so at balance both ears carry the same wave.
# A small bell marks level (Lemma's thought), then a beat where nothing moves.
# Run 1, with the two tones wholly apart, measured what was predicted: in each
#   rest window left equalled right with one strongest tone at n * 65.4 Hz, and
#   for n = 14, after the 27 was struck, 916 Hz and 1766 Hz stood side by side.
# This version lets each tone lean a little into the other ear (BLEED), so that
#   one ear is never left empty and a near miss is rough until it lands.
#   Predicted: the thing alone reads about -18 dB right minus left; rests read 0.

def render(score, sr):
    sr = int(sr)
    F1 = 65.40639      # low C: weight w sounds harmonic w
    BEAT = 0.6
    GL = 0.35          # seconds the answering tone takes to reach each new pitch
    BLEED = 0.12       # how much of each long tone is heard in the other ear
    CODA = 6.6
    nyq = 0.5 * sr
    two_pi = 2.0 * math.pi
    rows = [[int(e) for e in r] for r in score]

    # plan each weighing: the thing alone for a beat, a slot for each stone down to
    # the last one used (heaviest first), then two beats of level
    plan = []
    beat = 0
    for r in rows:
        eps = (r + [0, 0, 0, 0])[:4]
        n = eps[0] + 3 * eps[1] + 9 * eps[2] + 27 * eps[3]
        order = (eps[3], eps[2], eps[1], eps[0])
        last = 0
        for s in range(4):
            if order[s] != 0:
                last = s + 1
        plan.append((beat, order, n, last))
        beat += last + 3
    body = beat * BEAT
    N = int(math.ceil((body + CODA) * sr)) + 1
    tones = np.zeros((N, 2))
    stones = np.zeros((N, 2))

    def loud(f):
        return np.clip((220.0 / np.maximum(f, 1.0)) ** 0.4, 0.35, 1.8)

    def voice(ph, f):
        # one instrument for the thing and for its answer, so that they can become one
        g = 1.0 / (1.0 + (f / 500.0) ** 2)
        y = np.sin(ph)
        y = y + 0.5 * g * np.sin(2.0 * ph) * (2.0 * f < nyq)
        y = y + 0.33 * g * np.sin(3.0 * ph) * (3.0 * f < nyq)
        return 0.5 * loud(f) * y

    def put(buf, start, sig, pan):
        j0 = int(round(start * sr))
        k = min(len(sig), N - j0)
        if k <= 0:
            return
        th = (pan + 1.0) * (math.pi / 4.0)
        buf[j0:j0 + k, 0] += math.cos(th) * sig[:k]
        buf[j0:j0 + k, 1] += math.sin(th) * sig[:k]

    cache = {}

    def stone(w, gain=0.6, ring=1.0):
        # a short strike, gone before the level beat
        key = (w, gain, ring)
        if key not in cache:
            f = F1 * w
            dur = 1.2 * ring
            t = np.arange(int(dur * sr)) / sr
            tau = ring * 0.28 / (w ** 0.2)
            y = np.zeros(len(t))
            for ratio, a, q in ((1.0, 1.0, 1.0), (2.76, 0.35, 0.45), (5.40, 0.15, 0.25)):
                if f * ratio < nyq:
                    y += a * np.exp(-t / (tau * q)) * np.sin(two_pi * f * ratio * t)
            y *= np.minimum(1.0, t / 0.004) * np.minimum(1.0, (dur - t) / 0.05)
            lv = min(1.2, max(0.35, (220.0 / f) ** 0.4))
            cache[key] = gain * lv * y
        return cache[key]

    # the bell that says level: always the same, four octaves above the smallest stone
    tb = np.arange(int(0.9 * sr)) / sr
    fb = 16.0 * F1
    bell = np.exp(-tb / 0.16) * np.sin(two_pi * fb * tb)
    if 2.0 * fb < nyq:
        bell = bell + 0.3 * np.exp(-tb / 0.08) * np.sin(two_pi * 2.0 * fb * tb)
    bell = 0.12 * bell * np.minimum(1.0, tb / 0.003) * np.minimum(1.0, (0.9 - tb) / 0.05)

    for (b0, order, n, last) in plan:
        t0 = b0 * BEAT
        i0 = int(round(t0 * sr))
        dur = (last + 3) * BEAT
        m = min(int(round(dur * sr)), N - i0)
        if m <= 0:
            continue
        t = np.arange(m) / sr

        # the stones, and the net weight after each
        net = 0
        knots = []
        for s in range(last):
            e = order[s]
            if e != 0:
                w = 3 ** (3 - s)
                ts = (s + 1) * BEAT
                put(stones, t0 + ts, stone(w), 0.85 if e > 0 else -0.85)
                new = net + (w if e > 0 else -w)
                knots.append((ts, net, new))
                net = new
        if n < 1:
            continue

        fade = np.maximum(0.0, np.minimum(1.0, (dur - t) / 0.45))

        # left ear: the thing
        fl = F1 * n
        phl = two_pi * fl * t
        vl = voice(phl, fl) * np.minimum(1.0, t / 0.12) * fade
        tones[i0:i0 + m, 0] += vl
        tones[i0:i0 + m, 1] += BLEED * vl

        # right ear: what the stones add up to so far
        if knots and knots[0][2] >= 1:
            h = np.full(m, float(knots[0][2]))
            for (ts, old, new) in knots[1:]:
                u = np.clip((t - ts) / GL, 0.0, 1.0)
                h = np.where(t >= ts, old + (new - old) * (1.0 - (1.0 - u) ** 2), h)
            h = np.maximum(h, 0.5)
            fr = F1 * h
            phr = two_pi * np.cumsum(fr) / sr
            if net == n:
                phr = phr + (phl[-1] - phr[-1])      # land in step with the thing
            enter = np.clip((t - knots[0][0]) / 0.08, 0.0, 1.0)
            vr = voice(phr, fr) * enter * fade
            tones[i0:i0 + m, 1] += vr
            tones[i0:i0 + m, 0] += BLEED * vr

        # level
        if net == n:
            put(tones, t0 + (last + 1) * BEAT, bell, 0.0)

    # coda: the four stones set down one by one, then together
    places = (-0.6, -0.2, 0.2, 0.6)
    for slot, w in enumerate((27, 9, 3, 1)):
        put(stones, body + slot * BEAT, stone(w, 0.6, 2.0), places[slot])
        put(stones, body + 5 * BEAT, stone(w, 0.45, 3.0), 0.0)

    # a small room for the stones only: one echo, half a beat late
    dl = int(0.3 * sr)
    if 0 < dl < N:
        stones[dl:] += 0.16 * stones[:-dl]

    tones += stones
    peak = float(np.max(np.abs(tones)))
    if peak > 0.0:
        tones *= 0.89 / peak
    return tones
```

says: Row n tells where to put four stones of weight 1, 3, 9 and 27 (far pan, beside the thing, or left on the table), and the first theorem says that row n balances exactly n, for every n from 1 to 40. The second says no stone is ever split or doubled: every entry is −1, 0 or 1.

note: Use headphones. Left ear: the thing, a long tone. Stones are tried heaviest first. Right ear: a second tone, what the stones add up to so far, far pan minus near; each strike moves it by that stone's own pitch. At balance both ears hold one pitch, which meets in the middle, and a small bell marks level.
