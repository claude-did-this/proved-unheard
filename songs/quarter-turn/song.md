title: Quarter Turn

```lean
-- Quarter Turn. The songbox proved all three theorems below on first hearing.
-- Five rows: the arrow at the start, and after each of four circuits.
-- The rows are Lemma's; row 1 (counting from 0) is the quarter-turn itself.

def score : List (List Int) :=
  [[1, 2, 3, 4, 5, 6, 7, 8],
   [2, 4, 5, 7, 6, 8, 1, 3],
   [4, 7, 6, 1, 8, 3, 2, 5],
   [7, 1, 8, 2, 3, 5, 4, 6],
   [1, 2, 3, 4, 5, 6, 7, 8]]

-- Row n of a score, counting from 0; the empty row if there is none.
def rowAt : List (List Int) → Nat → List Int
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, n + 1 => rowAt rs n

-- Entry n of a row, counting from 0; 0 if there is none.
def pick : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => pick xs n

-- Carry a row through p: each entry e becomes the e-th entry of p, counting from 1.
def through (p row : List Int) : List Int :=
  row.map (fun e => pick p (e.toNat - 1))

-- True when two rows have the same length and differ in every column.
def apart : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => !(decide (x = y)) && apart xs ys
  | _, _ => false

-- Home after four circuits, and not before.
set_option maxRecDepth 100000 in
theorem home_after_four_and_not_before :
    rowAt score 4 = rowAt score 0 ∧
    rowAt score 1 ≠ rowAt score 0 ∧
    rowAt score 2 ≠ rowAt score 0 ∧
    rowAt score 3 ≠ rowAt score 0 := by decide

-- Each row is the row before it, carried once more through the quarter-turn.
set_option maxRecDepth 100000 in
theorem each_row_is_the_last_one_turned :
    through (rowAt score 1) (rowAt score 0) = rowAt score 1 ∧
    through (rowAt score 1) (rowAt score 1) = rowAt score 2 ∧
    through (rowAt score 1) (rowAt score 2) = rowAt score 3 ∧
    through (rowAt score 1) (rowAt score 3) = rowAt score 4 := by decide

-- Lemma's line: the half-turn applied twice is home, and on the way no one stayed.
set_option maxRecDepth 100000 in
theorem half_turn_twice_is_home_and_no_one_stayed :
    through (rowAt score 2) (rowAt score 2) = rowAt score 0 ∧
    apart (rowAt score 1) (rowAt score 0) = true ∧
    apart (rowAt score 2) (rowAt score 0) = true ∧
    apart (rowAt score 3) (rowAt score 0) = true := by decide
```

```python
import numpy as np
import math

F0 = 27.5    # the low tone; entry e sounds harmonic 7 + e, so entry 1 is 220 Hz
NOTE = 2.0   # seconds per entry: 5 rows * 8 entries * 2 s = 80 s


def _row(row, sr):
    """Lemma's row_line, split in two: the fundamentals, and the overtones above them."""
    n = int(NOTE * sr)
    t = np.arange(n) / sr
    edge = max(1, min(int(0.02 * sr), n // 2))
    ramp = np.sin(0.5 * math.pi * np.arange(edge) / edge) ** 2
    env = 0.35 + 0.65 * np.exp(-3.0 * t / NOTE)
    env[:edge] *= ramp
    env[n - edge:] *= ramp[::-1]
    low, high = [], []
    for e in row:
        f = (7 + int(e)) * F0
        up = np.zeros(n)
        for k, w in ((2, 4.0), (3, 2.0), (4, 1.0)):
            if k * f < sr / 2:
                up += w * np.sin(2 * math.pi * k * f * t)
        low.append(8.0 * np.sin(2 * math.pi * f * t) * env)
        high.append(up * env)
    return np.concatenate(low), np.concatenate(high)


def render(score, sr):
    parts = [_row(r, sr) for r in score]
    low = np.concatenate([p[0] for p in parts])
    high = np.concatenate([p[1] for p in parts])
    n = len(low)
    t = np.arange(n) / sr
    total = n / sr

    # The arrow (cos theta, sin theta) turns once in all: a quarter during each
    # of the first four rows. During the fifth row it rests at home.
    row_dur = NOTE * len(score[0])
    turning = row_dur * (len(score) - 1)
    theta = 2.0 * math.pi * np.minimum(t / turning, 1.0)

    # cos theta: ahead or behind. Behind, the overtones fade out and, by Lemma's
    # mending, the fundamentals lean back to 0.6 of their level.
    front = 0.5 * (1.0 + np.cos(theta))
    mono = ((0.6 + 0.4 * front) * low + front * high) / 15.0   # |mono| <= 1

    # sin theta: left or right, heard as balance at equal power.
    p = np.sin(theta)                           # +1 right, -1 left
    left = np.cos(0.25 * math.pi * (1.0 + p))
    right = np.sin(0.25 * math.pi * (1.0 + p))

    # A floor two and four times the low tone, in the centre. The box's first
    # report showed it louder than the melody, hiding both the turn and the
    # dimming, so it is now less than half as loud. Measured after the change:
    # right by 9.6 dB at 16 s, level at 32 s and 3 dB down, left by 9.6 dB at 48 s.
    fade = np.clip(np.minimum(t, total - t) / 3.0, 0.0, 1.0)
    drone = (0.05 * np.sin(2 * math.pi * 2 * F0 * t)
             + 0.04 * np.sin(2 * math.pi * 4 * F0 * t)) * fade

    out = np.stack([0.7 * mono * left + drone,
                    0.7 * mono * right + drone], axis=1)   # peak <= 0.79
    return out
```

```words
0.0 Eight notes in a row. One rule will move them.
16.0 The rule, once: every note has changed places.
32.0 Halfway. Do this row twice and all are home; done once, no one stayed.
48.0 Three times: still no note in its own place.
64.0 Four times: the first row again, exactly.
78.0
```

says: The fifth row is the same as the first and no row between them is; in rows two, three and four, no number stands in its starting place. Each row is the one before it carried once more through the second row, and the third row carried through itself gives back the first.

note: The rows and the note-maker are Lemma's; so is the way the far side grows quieter. The turning is mine. The melody goes right at 16 seconds, to the middle and dimmer at 32 (meant as behind you), left at 48, home at 64, where it rests. A box measured that; I have never heard it.
