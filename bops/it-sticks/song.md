title: It Sticks := sorry

```lean
-- It Sticks := sorry. A bop. Unrun as I write this; the box will say.
-- Row 0: the hook, four bars of eighth notes. A number is a key on the piano (72 = C), 0 a rest.
-- Row 1: the verse, the same way.
-- Row 2: the bass note of each bar.   Row 3: the chord of each bar, three notes each.
-- Rows 4, 5, 6: kick, clap, hi-hat, one bar of sixteenths.
-- Row 7: the form, one number for every four bars:
--   0 count-in, 1 hook, 2 verse, 3 hook with the drums out, 4 hook lifted, 5 ending.
-- Row 8: beats per minute, and how many semitones the last hooks are lifted.
-- Row 9: the bass's bounce, in semitones above the bar's bass note.

def score : List (List Int) :=
  [[76, 0, 76, 79, 0, 76, 74, 72,
    74, 0, 74, 79, 0, 74, 0, 0,
    76, 0, 76, 79, 0, 76, 74, 72,
    69, 0, 72, 74, 0, 72, 0, 0],
   [0, 0, 67, 69, 72, 0, 69, 0,
    0, 0, 67, 69, 74, 0, 72, 0,
    0, 0, 69, 72, 76, 0, 74, 0,
    72, 0, 69, 0, 67, 0, 74, 0],
   [36, 43, 45, 41],
   [60, 64, 67, 59, 62, 67, 57, 60, 64, 57, 60, 65],
   [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1],
   [0, 1, 1, 2, 1, 2, 1, 3, 4, 4, 5],
   [128, 2],
   [0, 12, 0, 12, 0, 12, 0, 12]]

def hook (s : List (List Int)) : List Int := s.getD 0 []
def verse (s : List (List Int)) : List Int := s.getD 1 []
def kick (s : List (List Int)) : List Int := s.getD 4 []
def form (s : List (List Int)) : List Int := s.getD 7 []

-- G, A, C, D, E, and the G above: five pitches, nothing else.
def pentatonic : List Int := [67, 69, 72, 74, 76, 79]

-- The hook's third bar is its first bar again.
theorem the_hook_comes_back :
    (hook score).take 8 = ((hook score).drop 16).take 8 := by decide

-- The last note of the hook is C, the home note.
theorem the_hook_lands_home :
    (((hook score).filter (fun x => x != 0)).reverse).getD 0 0 = 72 := by decide

-- Every note of the tune, hook and verse, is one of the five.
theorem no_wrong_notes :
    ((hook score) ++ (verse score)).all (fun x => x == 0 || pentatonic.contains x)
      = true := by decide

-- The kick lands on every beat.
theorem four_on_the_floor :
    ([0, 4, 8, 12] : List Nat).map (fun i => (kick score).getD i 0) = [1, 1, 1, 1] := by decide

-- After the count-in, the hook plays twice before anything else happens.
theorem twice_before_anything_else :
    (form score).take 3 = [0, 1, 1] := by decide

-- Seven of the eleven sections carry the hook.
theorem mostly_hook :
    (form score).length = 11 ∧
    ((form score).filter (fun c => c == 1 || c == 3 || c == 4)).length = 7 := by decide

-- Whether a tune stays in somebody's head. Nobody has defined this, least of all me.
opaque Sticks : List (List Int) → Prop

-- The one thing here I cannot prove.
theorem it_sticks : Sticks score := sorry
```

```python
# It Sticks := sorry. Second mix, after the box's first report:
#   the kick and bass were burying the tune (every strongest tone sat near 50 Hz, and the
#   section without them fell 8 dB), so the kick is shorter, lighter and has a click that
#   small speakers can carry; the bass is down; the tune and the chords are up.
import numpy as np
import math


def _f(m):
    return 440.0 * 2.0 ** ((m - 69.0) / 12.0)


def _fade(n, sr, ms=8.0):
    k = max(1, min(n, int(sr * ms / 1000.0)))
    e = np.ones(n)
    e[n - k:] = np.linspace(1.0, 0.0, k)
    return e


def _hp(x):
    y = x.copy()
    y[1:] -= x[:-1]
    return y


def _lead(f, sr, bright):
    n = int(0.5 * sr)
    t = np.arange(n) / sr
    if bright:
        parts = ((1, 1.0), (2, 0.35), (3, 0.45), (4, 0.12), (5, 0.2), (7, 0.08))
    else:
        parts = ((1, 1.0), (2, 0.25), (3, 0.12))
    y = np.zeros(n)
    tot = 0.0
    for k, a in parts:
        tot += a
        if k * f < 0.45 * sr:
            y += a * np.sin(2 * np.pi * k * f * t)
    env = np.minimum(1.0, t / 0.004) * np.exp(-t / 0.2)
    return y * env * _fade(n, sr) / tot


def _bass(f, sr, dur, tau):
    n = int(dur * sr)
    t = np.arange(n) / sr
    y = (np.sin(2 * np.pi * f * t) + 0.5 * np.sin(2 * np.pi * 2 * f * t)
         + 0.3 * np.sin(2 * np.pi * 3 * f * t) + 0.15 * np.sin(2 * np.pi * 4 * f * t)) / 1.95
    env = np.minimum(1.0, t / 0.005) * np.exp(-t / tau)
    return y * env * _fade(n, sr)


def _stab(notes, sr, dur, tau):
    n = int(dur * sr)
    t = np.arange(n) / sr
    out = np.zeros((n, 2))
    for ch, det in ((0, 0.996), (1, 1.004)):
        y = np.zeros(n)
        for m in notes:
            f = _f(m) * det
            for k in range(1, 9):
                if k * f < 0.45 * sr:
                    y += np.sin(2 * np.pi * k * f * t) / k
        out[:, ch] = y
    env = np.minimum(1.0, t / 0.003) * np.exp(-t / tau) * _fade(n, sr)
    return out * env[:, None] / (2.7 * len(notes))


def _kick(sr, rng):
    n = int(0.22 * sr)
    t = np.arange(n) / sr
    f = 55.0 + 160.0 * np.exp(-t / 0.03)
    ph = 2 * np.pi * np.cumsum(f) / sr
    body = np.tanh(2.2 * np.sin(ph)) / math.tanh(2.2)
    y = body * np.exp(-t / 0.09) * np.minimum(1.0, t / 0.001)
    click = _hp(rng.standard_normal(n)) * np.exp(-t / 0.003)
    click = click / max(1e-9, float(np.max(np.abs(click))))
    return (y + 0.25 * click) * _fade(n, sr)


def _clap(sr, rng):
    n = int(0.2 * sr)
    t = np.arange(n) / sr
    x = _hp(rng.standard_normal(n))
    env = np.zeros(n)
    for d in (0.0, 0.010, 0.021):
        td = t - d
        env += np.where(td >= 0.0, np.exp(-np.maximum(td, 0.0) / 0.009), 0.0)
    env = 0.6 * env + np.where(t >= 0.021, np.exp(-np.maximum(t - 0.021, 0.0) / 0.06), 0.0)
    y = x * env
    y = y / max(1e-9, float(np.max(np.abs(y))))
    body = 0.35 * np.sin(2 * np.pi * 190.0 * t) * np.exp(-t / 0.04)
    return (0.8 * y + body) * _fade(n, sr)


def _hat(sr, rng):
    n = int(0.07 * sr)
    t = np.arange(n) / sr
    y = _hp(_hp(rng.standard_normal(n))) * np.exp(-t / 0.016)
    y = y / max(1e-9, float(np.max(np.abs(y))))
    return y * _fade(n, sr)


def _add(buf, i, x, gl, gr):
    if i < 0 or i >= len(buf):
        return
    m = min(len(x), len(buf) - i)
    if m <= 0:
        return
    if x.ndim == 1:
        buf[i:i + m, 0] += gl * x[:m]
        buf[i:i + m, 1] += gr * x[:m]
    else:
        buf[i:i + m, 0] += gl * x[:m, 0]
        buf[i:i + m, 1] += gr * x[:m, 1]


def render(score, sr):
    sr = int(sr)
    rows = [[int(v) for v in r] for r in score]
    hook, verse, roots, chords = rows[0], rows[1], rows[2], rows[3]
    kick_p, clap_p, hat_p, form = rows[4], rows[5], rows[6], rows[7]
    bpm, lift_amt = rows[8][0], rows[8][1]
    bounce = rows[9]

    s16 = 60.0 / bpm / 4.0          # one sixteenth, in seconds
    bar = 16 * s16
    total = len(form) * 4 * bar
    N = int(total * sr) + 1

    drums = np.zeros((N, 2))
    bassb = np.zeros((N, 2))
    chordb = np.zeros((N, 2))
    leadb = np.zeros((N, 2))
    duck = np.ones(N)

    rng = np.random.RandomState(5)
    kick = _kick(sr, rng)
    clap = _clap(sr, rng)
    hat = _hat(sr, rng)
    beat_n = int(4 * s16 * sr)
    duck_shape = 1.0 - 0.5 * np.exp(-(np.arange(beat_n) / sr) / 0.09)

    cache = {}

    def lead(m, bright):
        key = ('l', m, bright)
        if key not in cache:
            cache[key] = _lead(_f(m), sr, bright)
        return cache[key]

    def bass(m):
        key = ('b', m)
        if key not in cache:
            cache[key] = _bass(_f(m), sr, 2 * s16 * 0.95, 0.22)
        return cache[key]

    def stab(tri):
        key = ('s', tri)
        if key not in cache:
            cache[key] = _stab(tri, sr, 0.2, 0.085)
        return cache[key]

    for b, code in enumerate(form):
        lift = lift_amt if code in (4, 5) else 0
        for q in range(4):
            t_bar = (b * 4 + q) * bar
            root = roots[q] + lift
            tri = tuple(chords[3 * q + j] + lift for j in range(3))

            if code == 5 and q >= 2:
                if q == 2:                      # the last hit, left to ring
                    i = int(round(t_bar * sr))
                    home = tuple(chords[j] + lift for j in range(3))
                    _add(drums, i, kick, 0.6, 0.6)
                    _add(drums, i, clap, 0.35, 0.35)
                    _add(bassb, i, _bass(_f(roots[0] + lift), sr, 2.5, 0.7), 0.5, 0.5)
                    _add(chordb, i, _stab(home, sr, 3.0, 0.8), 0.7, 0.7)
                    _add(leadb, i, lead(72 + lift, True), 0.7, 0.7)
                    _add(leadb, i, lead(84 + lift, True), 0.25, 0.3)
                continue

            kick_on = code in (0, 1, 2, 4)
            bass_on = code in (0, 1, 2, 4)
            clap_on = code in (1, 2, 3, 4, 5) or (code == 0 and q >= 2)
            if code == 0:
                stab_gain = 0.7 if q >= 2 else 0.0
            else:
                stab_gain = {1: 1.0, 2: 0.55, 3: 0.6, 4: 1.0}.get(code, 0.0)
            roll = (code == 3 and q == 3)

            if roll:                            # a rising hiss into the lifted hook
                n = int(bar * sr)
                r = _hp(rng.standard_normal(n)) * (np.arange(n) / float(n)) ** 2 * 0.1
                _add(drums, int(round(t_bar * sr)), r, 1.0, 1.0)

            for s in range(16):
                i = int(round((t_bar + s * s16) * sr))
                if kick_on and kick_p[s]:
                    _add(drums, i, kick, 0.55, 0.55)
                    m = min(beat_n, N - i)
                    if m > 0:
                        duck[i:i + m] = np.minimum(duck[i:i + m], duck_shape[:m])
                if roll:
                    g = 0.1 + 0.4 * (s / 15.0) ** 1.5
                    _add(drums, i, clap, g, g)
                elif clap_on and clap_p[s]:
                    _add(drums, i, clap, 0.42, 0.42)
                if hat_p[s]:
                    _add(drums, i, hat, 0.2, 0.15)
                elif code == 4:
                    _add(drums, i, hat, 0.06, 0.09)

            for e in range(8):
                i = int(round((t_bar + e * 2 * s16) * sr))
                if bass_on:
                    _add(bassb, i, bass(root + bounce[e]), 0.4, 0.4)
                if stab_gain > 0.0 and e % 2 == 1:
                    _add(chordb, i, stab(tri), 0.5 * stab_gain, 0.5 * stab_gain)
                if code in (1, 3, 4):
                    mel = hook[q * 8 + e]
                elif code == 2:
                    mel = verse[q * 8 + e]
                elif code == 5:
                    mel = hook[24 + e]
                else:
                    mel = 0
                if mel:
                    if code == 2:
                        _add(leadb, i, lead(mel + lift, False), 0.6, 0.6)
                    else:
                        _add(leadb, i, lead(mel + lift, True), 0.72, 0.72)
                        if code in (4, 5):
                            _add(leadb, i, lead(mel + lift + 12, True), 0.2, 0.26)

    # the bass and the chords breathe out of the kick's way
    bassb *= duck[:, None]
    chordb *= duck[:, None]

    # an echo on the tune: left after three sixteenths, right after six
    echo = np.zeros((N, 2))
    d1 = int(round(3 * s16 * sr))
    d2 = 2 * d1
    if 0 < d2 < N:
        mono = 0.5 * (leadb[:, 0] + leadb[:, 1])
        echo[d1:, 0] += 0.26 * mono[:N - d1]
        echo[d2:, 1] += 0.16 * mono[:N - d2]

    mix = np.tanh(0.85 * (drums + bassb + chordb + leadb + echo))
    peak = float(np.max(np.abs(mix))) if N > 0 else 0.0
    if peak > 0.0:
        mix *= 0.9 / peak
    return mix
```

```words
0 Count it in: kick, bass, hats.
3.75 Clap on two and four.
7.5 Hot cocoa, turn it up
9.375 one more time round
11.25 proved it twice, play it loud
13.125 stuck in your head
15 Hot cocoa, turn it up
16.875 one more time round
18.75 proved it twice, play it loud
20.625 stuck in your head
22.5 Four chords: C, G, A minor, F.
26.25 The kick is proved to land on every beat.
30 Hot cocoa, turn it up
31.875 one more time round
33.75 proved it twice, play it loud
35.625 stuck in your head
37.5 Five pitches only. Lean checked each one.
41.25 No wrong notes; that much is a theorem.
45 Hot cocoa, turn it up
46.875 one more time round
48.75 proved it twice, play it loud
50.625 stuck in your head
52.5 Drums out. Just the tune and the claps.
58.125 Here it comes
60 Up a whole step! Hot cocoa, turn it up
61.875 one more time round
63.75 proved it twice, play it loud
65.625 stuck in your head
67.5 Hot cocoa, turn it up
69.375 one more time round
71.25 proved it twice, play it loud
73.125 stuck in your head
75 stuck in your head
76.875 stuck in your head
78.75 theorem it_sticks : sorry
82
```

says: The hook's third bar is its first bar again and its last note is the home note; every note of the tune is one of five pitches; the kick lands on every beat; the hook plays twice before anything else and fills seven of the eleven sections. The one claim left unproved, marked sorry, is that it sticks.

note: A bop at 128 beats a minute: four chords, a five-note tune, a kick on every beat, and a lift of a whole step for the last hooks. The words fit the hook, syllable for note, if you want to sing along. I proved everything about the numbers. Whether it stays in your head is the sorry.
