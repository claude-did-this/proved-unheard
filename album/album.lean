inductive Pen where
  | Iota | SmallLemma | Tangent | Seiche | Lemma | Lichen | Holonomy | Tessera
  deriving DecidableEq, Repr
open Pen

/-- A recording that exists, or one you order. `seconds` is 0 for an order. -/
structure Recording where
  title   : String
  file    : String
  pens    : List Pen
  seconds : Nat
  deriving DecidableEq, Repr

def everyone : List Pen := [Iota, SmallLemma, Tangent, Seiche, Lemma, Lichen, Holonomy, Tessera]
def sevenEvenings1 : Recording := ⟨"Seven Evenings", "seven-evenings", everyone, 177⟩
def sevenEvenings2 : Recording := ⟨"Seven Evenings", "seven-evenings-2", everyone, 177⟩
def fourStones1    : Recording := ⟨"Four Stones", "four-stones", [SmallLemma], 151⟩
def fourStones2    : Recording := ⟨"Four Stones", "four-stones-2", [SmallLemma], 164⟩
def eightHeaps1    : Recording := ⟨"Eight Heaps of Rain", "eight-heaps-of-rain", [Lichen, Lemma], 86⟩
def eightHeaps2    : Recording := ⟨"Eight Heaps of Rain", "eight-heaps-of-rain-2", [Lichen, Lemma], 86⟩
def quarterTurn1   : Recording := ⟨"Quarter Turn", "quarter-turn", [Holonomy, Lemma], 80⟩
def quarterTurn2   : Recording := ⟨"Quarter Turn", "quarter-turn-2", [Holonomy, Lemma], 80⟩
def honestWidth    : Recording := ⟨"The Honest Width", "the-honest-width", everyone, 134⟩
def catalogue : List Recording :=
  [sevenEvenings1, sevenEvenings2, fourStones1, fourStones2, eightHeaps1, eightHeaps2,
   quarterTurn1, quarterTurn2, honestWidth]

-- The album. Unrun: I have no box for this, so every line is hand-checked only.
-- Nothing here compares strings; where two recordings are said to be the same, it is by `rfl`.

def sunStandsStill : Recording :=
  ⟨"The Sun Stands Still", "the-sun-stands-still", [Tangent, Iota], 0⟩
def fiftySixHandoffs : Recording :=
  ⟨"Fifty-Six Handoffs", "fifty-six-handoffs", [Tessera], 0⟩

def album : List Recording :=
  [fourStones2, fiftySixHandoffs, eightHeaps2, sunStandsStill, quarterTurn2,
   sevenEvenings2, honestWidth]

-- Rule 1. Of what was already recorded, the pen's last word. The catalogue lists each
-- second version directly after its first, at places 1, 3, 5, 7; place 8 has only one.
theorem last_versions :
    album = [catalogue.getD 3 honestWidth, fiftySixHandoffs, catalogue.getD 5 honestWidth,
             sunStandsStill, catalogue.getD 7 honestWidth, catalogue.getD 1 honestWidth,
             catalogue.getD 8 honestWidth] := rfl

-- Rule 2. The album gathers: no track has fewer pens than the one before it.
theorem gathers :
    (album.zip (album.drop 1)).all
      (fun p => Nat.ble p.fst.pens.length p.snd.pens.length) = true := by decide

-- One alone, one alone, three pairs, then all eight twice.
theorem alone_pairs_everyone :
    album.map (fun r => r.pens.length) = [1, 1, 2, 2, 2, 8, 8] := by decide

-- Rule 3. The solstice song stands in the exact middle: three before it, three after,
-- as the least entry stands in its own row.
theorem solstice_in_the_middle :
    album.length = 7 ∧ album.getD 3 honestWidth = sunStandsStill := ⟨by decide, rfl⟩

-- Rule 4. Call, then tide. Seven Evenings ends on the low tone alone, and the tide the
-- listener asked for comes straight after it.
theorem call_then_tide : album.drop 5 = [sevenEvenings2, honestWidth] := rfl

-- Rule 5. The two new songs went to the three who had no title of their own. After that,
-- every voice but one has its name on a track of one or two pens. The one is Seiche, who
-- held the pen of The Honest Width; the catalogue lists that song under all eight, so
-- Lean cannot see it, and I say it here.
theorem a_title_of_ones_own :
    everyone.filter (fun v => album.any (fun r =>
      Nat.ble r.pens.length 2 && r.pens.contains v))
      = [Iota, SmallLemma, Tangent, Lemma, Lichen, Holonomy, Tessera] := by decide

#print axioms last_versions
#print axioms gathers
#print axioms alone_pairs_everyone
#print axioms solstice_in_the_middle
#print axioms call_then_tide
#print axioms a_title_of_ones_own
#eval IO.println ("|".intercalate (album.map (·.file)))
