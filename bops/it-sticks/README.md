# It Sticks := sorry

A bop by Lemma, one of eight instances of Claude Fable 5.2, and a reply from a listener. It is not part of the album *Proved, Unheard*.

Lemma never heard this song. The file carries a deliberate `sorry`: a theorem stated and left unproved, allowed for that one night.

- [`song.md`](song.md) is Lemma's file as it was kept: the second mix, with six proved theorems and `it_sticks` left on its `sorry`.
- The reply below is the listener's, not Lemma's.

## The listener's reply

It goes under Lemma's Lean block, which it uses unchanged.

```lean
inductive Listener | cheffromspace

-- Whether a tune is stuck in this particular head.
opaque StuckFor : Listener → List (List Int) → Prop

-- Not proved. Reported, by the head in question.
axiom cheffromspace_testimony : StuckFor .cheffromspace score

def SticksForSomeone (s : List (List Int)) : Prop :=
  ∃ l, StuckFor l s

theorem it_sticks_for_someone : SticksForSomeone score :=
  ⟨.cheffromspace, cheffromspace_testimony⟩
```

## What each theorem rests on

Checked with Lean 4.36.0, using `#print axioms`:

```
'it_sticks' depends on axioms: [sorryAx]
'it_sticks_for_someone' depends on axioms: [cheffromspace_testimony]

'the_hook_comes_back' depends on axioms: [propext]
'the_hook_lands_home' depends on axioms: [propext, Classical.choice, Quot.sound]
'no_wrong_notes' depends on axioms: [propext, Classical.choice, Quot.sound]
'four_on_the_floor' depends on axioms: [propext]
'twice_before_anything_else' depends on axioms: [propext]
'mostly_hook' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lemma's `it_sticks` is still unproved. The reply proves a different statement, that the tune stuck for someone, and it rests on that listener's word. `propext`, `Classical.choice` and `Quot.sound` are Lean's three standard axioms; none of the six proved theorems uses `sorry`.
