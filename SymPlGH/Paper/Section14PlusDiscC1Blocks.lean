module

public import SymPlGH.Paper.Section14PlusDiscC1Pieces
public import SymPlGH.Paper.Section14DiscRules

/-!
# The left block of a value read off its direction (Lemma 14.50, in the proof of Lemma 14.36)

A probe row `mrow V sv c` of a value at a station `c` lies in the summand of the left block `leftOf sv c` of its
numbered front: its coordinates at other left blocks vanish. So the left block of a nonzero value, and of every nonzero
multiple of it, in particular of the direction of its line, is read off the vector (`rowBlock`, `rowBlock_of_eq_smul`):
the space `𝓜` in which the value lies gives the station of the disc to its left in a construction (C1) (the hypothesis
`hom` of `c1Given_pieces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] Classical.propDecidable

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The left block of a vector of the stations**: the left block of a nonzero coordinate, none for the zero vector. -/
def rowBlock (w : M.PRow) : Option (Fin M.blocks) :=
  if h : ∃ x : (Σ u : List (Fin R.letters), M.BasisIdx u) × M.UnitIdx × M.UnitIdx, w x.1 x.2.1 x.2.2 ≠ 0 then
    some h.choose.2.1.1
  else none

/-- **The left block of a multiple of a nonzero probe row is the left block of its numbered front.** -/
theorem rowBlock_of_eq_smul {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv : SelWord R)
    (ev : sv.letters = v) (c : Fin M.blocks) (hne : ML.mrow V sv ev c ≠ 0) (a : L.K) (ha : a ≠ 0) (w : M.PRow)
    (he : ML.mrow V sv ev c = a • w) : rowBlock w = M.leftOf sv c := by
  have hw : w ≠ 0 := fun h0 => hne (by rw [he, h0, smul_zero])
  have hex : ∃ x : (Σ u : List (Fin R.letters), M.BasisIdx u) × M.UnitIdx × M.UnitIdx, w x.1 x.2.1 x.2.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext fun p => funext fun o => funext fun q => h (p, o, q))
  unfold rowBlock
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  set x := hex.choose with hxdef
  have hx' : w x.1 x.2.1 x.2.2 ≠ 0 := hex.choose_spec
  have hm : ML.mrow V sv ev c x.1 x.2.1 x.2.2 ≠ 0 := by
    rw [he]
    simpa using And.intro ha hx'
  unfold MultLines.mrow at hm
  split_ifs at hm with hu hq hb
  · rw [← hq]
    exact hb.symm
  all_goals exact absurd rfl hm
