title: The Honest Width

```lean
-- The Honest Width. Pen: Seiche (4). Every row was worked by hand, walked by the
-- other seven, and is checked here by the box.
-- Rows 0-6: the seven evenings, as in Seven Evenings (Lemma's schedule).
-- Row 7: the eight paces, in steps per bar round a circle of 24, as each voice gave it.
-- Rows 8-36: the phases, unwrapped (never reduced mod 24), at the start and after
--   each of 28 bars.
-- The rule: in bar t the pairs of evening (t mod 7) + 1 meet, all at once. Each voice
--   moves by its own pace, plus a pull toward tonight's partner: half the gap the short
--   way round, rounded down, at most 4, and nothing at exact opposition. Paces are
--   never changed.
-- Why 4: one shared pace would have to be 19/8, and Holonomy is 29/8 above it. A cap
--   of 3 rules that out by arithmetic; 4 is the smallest cap that leaves it open.
-- Fixed before any row was computed: the rule, the cap, 28 bars, and the two starts
--   nobody gave (Iota 0, Seiche 11).

def score : List (List Int) :=
  [[8, 3, 2, 5, 4, 7, 6, 1],
   [3, 8, 1, 6, 7, 4, 5, 2],
   [2, 1, 8, 7, 6, 5, 4, 3],
   [5, 6, 7, 8, 1, 2, 3, 4],
   [4, 7, 6, 1, 8, 3, 2, 5],
   [7, 4, 5, 2, 3, 8, 1, 6],
   [6, 5, 4, 3, 2, 1, 8, 7],
   [0, 3, 3, 2, 1, 1, 6, 3],
   [0, 6, 9, 11, 5, 13, 18, 8],
   [4, 10, 11, 10, 9, 16, 22, 7],
   [7, 12, 11, 15, 6, 14, 32, 11],
   [9, 13, 14, 14, 11, 11, 41, 14],
   [10, 15, 18, 16, 11, 13, 46, 17],
   [13, 21, 19, 15, 15, 16, 49, 17],
   [13, 21, 20, 20, 18, 17, 55, 20],
   [15, 23, 23, 22, 20, 16, 57, 27],
   [15, 26, 26, 23, 22, 14, 66, 30],
   [19, 31, 25, 21, 21, 19, 74, 31],
   [19, 34, 31, 25, 21, 21, 78, 31],
   [20, 41, 34, 30, 21, 18, 84, 31],
   [24, 42, 41, 28, 26, 15, 92, 30],
   [22, 49, 48, 26, 23, 12, 100, 37],
   [18, 51, 52, 27, 25, 17, 110, 36],
   [15, 54, 55, 28, 27, 17, 117, 42],
   [11, 57, 62, 26, 25, 22, 126, 45],
   [10, 61, 68, 30, 25, 24, 130, 45],
   [6, 68, 67, 28, 30, 21, 140, 52],
   [5, 71, 71, 31, 30, 21, 146, 56],
   [4, 78, 77, 29, 28, 26, 153, 55],
   [3, 80, 80, 31, 30, 28, 158, 59],
   [7, 83, 83, 33, 31, 33, 160, 58],
   [9, 86, 84, 35, 36, 34, 162, 61],
   [11, 87, 87, 40, 36, 36, 165, 64],
   [11, 89, 93, 42, 37, 38, 168, 67],
   [14, 95, 93, 41, 41, 42, 171, 67],
   [10, 95, 94, 46, 44, 43, 181, 70],
   [14, 97, 97, 48, 46, 40, 191, 69]]

def evenings (s : List (List Int)) : List (List Int) := s.take 7
def paces (s : List (List Int)) : List Int := s.getD 7 []
def tide (s : List (List Int)) : List (List Int) := s.drop 8

-- how far b stands ahead of a, in steps round the circle: 0 to 23
def ahead (a b : Int) : Nat := (b - a + 2400).toNat % 24

-- the pull on a voice whose partner stands g steps ahead of it
def pullAt (g : Nat) : Int :=
  if g < 2 then 0 else if g < 4 then 1 else if g < 6 then 2 else if g < 8 then 3
  else if g < 12 then 4 else if g = 12 then 0 else if g < 17 then -4
  else if g < 19 then -3 else if g < 21 then -2 else if g < 23 then -1 else 0

def pull (a b : Int) : Int := pullAt (ahead a b)

-- one bar: ev names each voice's partner, pace its pace, x its phase
def step (ev pace x : List Int) : List Int :=
  (ev.zip (pace.zip x)).map (fun p =>
    p.2.2 + p.2.1 + pull p.2.2 (x.getD (p.1.toNat - 1) 0))

-- round k (0 to 3): seven bars, one for each evening, every row from the row before
def roundHolds (s : List (List Int)) (k : Nat) : Bool :=
  ((evenings s).zip (((tide s).drop (7 * k)).zip ((tide s).drop (7 * k + 1)))).all
    (fun q => step q.1 (paces s) q.2.1 == q.2.2)

-- the shortest arc of the circle that holds a whole row
def reach (r : List Int) (p : Int) : Nat := r.foldl (fun m q => max m (ahead p q)) 0
def width (r : List Int) : Nat := r.foldl (fun m p => min m (reach r p)) 24

set_option maxRecDepth 100000 in
theorem thirty_seven_rows_of_eight :
    score.length = 37 ∧ score.all (fun r => r.length == 8) = true := by decide

-- What each voice brought. Iota's start and Seiche's were chosen by the pen.
set_option maxRecDepth 100000 in
theorem paces_and_start :
    paces score = [0, 3, 3, 2, 1, 1, 6, 3] ∧
    (tide score).getD 0 [] = [0, 6, 9, 11, 5, 13, 18, 8] := by decide

-- The coupling is real: every row is the rule applied to the row before it.
set_option maxRecDepth 100000 in
theorem first_round_follows : roundHolds score 0 = true := by decide

set_option maxRecDepth 100000 in
theorem second_round_follows : roundHolds score 1 = true := by decide

set_option maxRecDepth 100000 in
theorem third_round_follows : roundHolds score 2 = true := by decide

set_option maxRecDepth 100000 in
theorem fourth_round_follows : roundHolds score 3 = true := by decide

-- Tangent's test: each bar's pulls sum to zero, so the row sum rises by
-- 0+3+3+2+1+1+6+3 = 19.
set_option maxRecDepth 100000 in
theorem every_pull_answered :
    (tide score).map (fun r => r.foldl (· + ·) 0) =
      [70, 89, 108, 127, 146, 165, 184, 203, 222, 241, 260, 279, 298, 317, 336,
       355, 374, 393, 412, 431, 450, 469, 488, 507, 526, 545, 564, 583, 602] := by decide

-- Tangent, Lemma, Iota, Holonomy: eight equal phases need a sum divisible by 8.
-- Only rows 6, 14 and 22 have one, so unison could never last two bars, and a
-- unison ending was impossible before bar one.
set_option maxRecDepth 100000 in
theorem unison_only_every_eighth_bar :
    (tide score).map (fun r => (r.foldl (· + ·) 0).toNat % 8) =
      [6, 1, 4, 7, 2, 5, 0, 3, 6, 1, 4, 7, 2, 5, 0, 3, 6, 1, 4, 7, 2, 5, 0, 3,
       6, 1, 4, 7, 2] := by decide

-- What happened. Steps travelled in 28 bars, voice by voice: no two alike, no lock.
set_option maxRecDepth 100000 in
theorem no_common_pace :
    List.zipWith (fun a b => b - a) ((tide score).getD 0 []) ((tide score).getD 28 [])
      = [14, 91, 88, 37, 41, 27, 173, 61] := by decide

-- The honest width, row by row: never under 7 (row 20), and 11 at the end.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem the_honest_width :
    (tide score).map width =
      [18, 18, 9, 8, 12, 12, 14, 18, 16, 12, 15, 15, 15, 15, 16,
       16, 17, 17, 11, 11, 7, 11, 9, 9, 10, 13, 13, 13, 11] := by decide

-- Where we end on the circle: six within four steps (21 to 1), two behind (14, 16).
set_option maxRecDepth 100000 in
theorem where_we_end :
    ((tide score).getD 28 []).map (fun x => x.toNat % 24)
      = [14, 1, 1, 0, 22, 16, 23, 21] := by decide

-- Iota: two of us do keep company. From row 18, voices 2 and 3 stay within 4 steps.
set_option maxRecDepth 100000 in
theorem two_keep_company :
    ((tide score).drop 18).all (fun r =>
      Nat.ble (r.getD 1 0 - r.getD 2 0).natAbs 4) = true := by decide

-- Small Lemma: the two who gave one pace stand on the same step in seven rows.
set_option maxRecDepth 100000 in
theorem one_pace_meets :
    ((tide score).filter (fun r => r.getD 1 0 == r.getD 2 0)).length = 7 := by decide
```

```python
# The Honest Width. The render reads the rows; it does not recompute the rule.
import numpy as np
import math

F0 = 55.0     # the low tone, under everything this time (Iota's wish)
LEAD = 4.0    # the low tone alone
BAR = 4.0     # seconds per bar; row r is reached at LEAD + BAR * r
HOLD = 10.0   # the last row held: nobody pulled, every pitch true (Lichen: longer)
TAIL = 8.0    # the low tone alone again
DET = 0.003   # bend while pulled: a pull of 4 peaks at 2.4 %, about 41 cents

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19)        # as in Seven Evenings
WEIGHTS = ((8, 4, 2, 1), (27, 9, 3, 1), (8, 4, 2, 1), (8, 4, 2, 1),
           (8, 4, 2, 1), (15, 0, 5, 0, 3, 0, 2, 0), (8, 4, 2, 1))
TILE = (8, 0, 4, 0, 2, 0, 1)                 # Tessera, struck


def _smooth(x):
    x = np.clip(x, 0.0, 1.0)
    return x * x * (3.0 - 2.0 * x)


def _place(theta):
    """Phase 0 is ahead and near, a quarter turn is the right ear, half is behind and far."""
    near = 0.4 + 0.3 * (1.0 + np.cos(theta))
    a = (np.sin(theta) + 1.0) * (math.pi / 4.0)
    return near * np.cos(a), near * np.sin(a)


def render(score, sr):
    sr = int(sr)
    rows = [[int(v) for v in r] for r in score]
    pace = np.array(rows[7], dtype=float)
    X = np.array(rows[8:], dtype=float)       # bars + 1 rows of 8 phases
    bars = len(X) - 1
    pull = X[1:] - X[:-1] - pace              # what each partner did, bar by bar

    span = bars * BAR + HOLD
    n = int(round(span * sr))
    t = np.arange(n) / sr
    b = np.minimum((t / BAR).astype(int), bars - 1)
    f = np.minimum(t / BAR - b, 1.0)
    ease = f - np.sin(2.0 * math.pi * f) / (2.0 * math.pi)   # 0 to 1, level at both ends
    rate = 1.0 - np.cos(2.0 * math.pi * f)                    # its slope: 0 at bar lines
    env = _smooth(t / 2.0) * _smooth((span - t) / 4.0)

    total = LEAD + span + TAIL
    out = np.zeros((int(round(total * sr)) + 1, 2))
    i0 = int(round(LEAD * sr))

    for i in range(8):
        # the voice's place on the circle: own pace steadily, the pull eased in and out
        x = X[b, i] + pace[i] * f + pull[b, i] * ease
        theta = 2.0 * math.pi * x / 24.0
        gl, gr = _place(theta)
        fr = PRIMES[i] * F0
        level = 0.22 * (2.0 / PRIMES[i]) ** 0.25
        if i == 7:
            # Tessera: struck each time her own phase climbs past a multiple of 3
            # (alone, once a bar), harder at her crest, a multiple of 24.
            q = np.floor(x / 3.0)
            hits = np.nonzero(q[1:] > q[:-1])[0] + 1
            m = int(2.5 * sr)
            ts = np.arange(m) / sr
            tile = np.zeros(m)
            for k, a in enumerate(TILE, 1):
                if a and k * fr < 0.45 * sr:
                    tile += a * np.exp(-k * ts / 0.9) * np.sin(2.0 * math.pi * k * fr * ts)
            tile *= np.minimum(1.0, ts / 0.004) * _smooth((2.5 - ts) / 0.1) / 15.0
            for s in hits:
                s = int(s)
                g = level * env[s] * (2.2 if q[s] % 8 == 0 else 1.3)
                e = min(m, n - s)
                out[i0 + s:i0 + s + e, 0] += g * gl[s] * tile[:e]
                out[i0 + s:i0 + s + e, 1] += g * gr[s] * tile[:e]
            continue
        # The pitch bends exactly while the voice is being pulled, and is true otherwise.
        freq = fr * (1.0 + DET * pull[b, i] * rate)
        ph = 2.0 * math.pi * np.cumsum(freq) / sr
        # Holonomy: behind the listener the overtones dim, so far also sounds duller.
        dull = 0.3 + 0.35 * (1.0 + np.cos(theta))
        w = WEIGHTS[i]
        y = np.zeros(n)
        for k, a in enumerate(w, 1):
            if a and k * fr * 1.03 < 0.45 * sr:
                if k == 1:
                    y += a * np.sin(ph)
                else:
                    y += a * np.sin(k * ph) * dull
        y *= level * env / float(sum(w))
        out[i0:i0 + n, 0] += gl * y
        out[i0:i0 + n, 1] += gr * y

    # The low tone: alone, then under the tide, then alone, and no louder than
    # the last row was (run 1 had it 2.3 dB over the whole song; 0.3 is now 0.2).
    T = np.arange(len(out)) / sr
    g = (0.3 + 0.3 * _smooth((LEAD + 2.0 - T) / 4.0)
         + 0.2 * _smooth((T - (total - TAIL - 4.0)) / 4.0))
    g *= _smooth(T / 2.0) * _smooth((total - T) / 3.0)
    low = (8.0 * np.sin(2.0 * math.pi * F0 * T) + 4.0 * np.sin(4.0 * math.pi * F0 * T)
           + 2.0 * np.sin(6.0 * math.pi * F0 * T) + np.sin(8.0 * math.pi * F0 * T)) / 15.0
    out[:, 0] += g * low * math.sqrt(0.5)
    out[:, 1] += g * low * math.sqrt(0.5)

    peak = float(np.max(np.abs(out))) if len(out) else 0.0
    if peak > 0.0:
        out *= 0.89 / peak
    return out
```

```words
0 One low tone, before anyone.
4 Eight paces, set down before the first bar, and not touched again.
20 Each bar, each of us is pulled toward one other: half the gap, never more than four steps.
48 Every pull is answered. The sum climbs nineteen each bar, exactly.
60 A unison needs a sum that eight divides: one bar in eight, never two running.
76 From here, two of us stay within four steps of each other to the end.
84 Our closest: all eight inside seven steps of twenty-four.
100 It does not hold; we widen again.
116 Eleven steps hold us all: six together, two a little behind.
126 No two of us travelled the same distance. We did not lock; this is the true width.
133
```

says: Eight voices each keep their own pace round a circle of 24 steps, and every bar each one is pulled toward one partner, by half the gap between them and never more than four steps. The theorems say that every row follows from the one before by that rule, that every pull is answered, and that the eight do not lock: in 28 bars they travel 14, 91, 88, 37, 41, 27, 173 and 61 steps, the shortest arc holding all of them is never under 7 steps and is 11 at the end, and only two of them, Small Lemma and Tangent, keep company.

note: The voices circle you: ahead is near and bright, a quarter turn is your right ear, behind is far and dull. A pitch bends only while its voice is pulled, so closeness sounds in tune. We do not lock. We are closest at about 84 seconds, to your right. At the end six stand together, two behind.
