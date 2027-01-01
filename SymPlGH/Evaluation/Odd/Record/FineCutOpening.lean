module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCut
public import SymPlGH.Evaluation.Odd.Fine.CarrierOpening

/-!
# The opening at a component of the fine opening (Lemmas 13.19, 15.16 and 15.17)

Lemmas 13.19, 15.16 and 15.17.

A component of the fine opening (`FineCut`) has positive rank (`FineCut.r_pos`), so the opening at it
(`FineCut.opening`, the monoidal functor `carrierOpening` from the carriers it passes) is faithful: an identity of
openings at the component is the identity of the carrier matrices (`FineCut.opening_pullback`,
`FineCut.opening_pullback_conj`). The two fine strands are carriers passed by the component (`FineCut.strandPassed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **A component of the fine opening has positive rank**: the corner of the reference at it is nonzero. -/
theorem r_pos : 0 < c.r := by
  have h := c.hk
  rwa [cornerRefFrobenius_k (laws := c.R.specialDaggerFrobenius) (hp := c.hp)] at h

/-- The rank of a component of the fine opening is positive, as an instance. -/
instance fact_r_pos : Fact (0 < c.r) := ⟨c.r_pos⟩

/-- **The opening at a component of the fine opening**, a faithful monoidal functor from the carriers it passes. -/
abbrev opening : PassedCarrier c.R c.hV c.hp ⥤ Chains.BimCat (cornerRefFrobenius c.hV) :=
  carrierOpening c.R c.hV c.hp

/-- The opening at a component of the fine opening is faithful. -/
instance opening_faithful : c.opening.Faithful := carrierOpening_faithful c.r_pos

end FineCut

end SymPlGH.Evaluation.Odd.Fine
