module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegments
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportFold

/-!
# The segment of a visited island core ends inside the definitions of the fold, block per visit

Lemma 14.36.

The segment of the core `i` of a list of visited cores has one block of relations per visit of the walk of its
enlarged root (`coreSegLen`, `length_walkRels`). So when the segment of the core `i`, placed at its index
`placeBase`, ends inside the definitions of the fold, the relations of the blocks of the visits of the walk of the root
of the entry `y` at `i`, from any root visit, end there too (`walkRels_place_le`), at every base equal to the base of
the placement. Conversely the relations of a walk read off the definitions from an index end inside the definitions
(`walkRels_le_of_drop_take`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)

section Place

variable {n : ℕ} {S : CouponSignature n} {H : Type} (carries : Fin S.coupons → Bool) (islC : CExpr S → Bool)
  {V : Type} (armCL armCR armTL armTR : V → CExpr S → CExpr S → V) (nb nP nC : ℕ) {Z : Type}
  (nz : V → Fin nb → Z → Prop) (dr : V → Fin nb → Fin nP → Z → Prop) (oc : V → Fin nb → Fin nC → Z → Prop)

/-- **The relations of the walk of a visited core, placed at the index of the core, end inside the definitions of
the fold** when its segment does: the core `y` at the index `i`, one block per visit (`length_walkRels`), at a base
`b'` equal to the base `b` of the placement. -/
theorem walkRels_place_le (l : List (ℕ × CExpr S × ℕ × H)) {i : ℕ} (hi : i < l.length)
    {y : ℕ × CExpr S × ℕ × H} (hy : l[i] = y) {b b' m : ℕ} (hb : b' = b)
    (h : placeBase (coreSegLen carries (coreWidth nb nP nC) islC) l b i +
      coreSegLen carries (coreWidth nb nP nC) islC l[i] ≤ m) (v : V) :
    placeBase (coreSegLen carries (coreWidth nb nP nC) islC) l b' i +
      (walkRels carries islC armCL armCR armTL armTR nb nP nC nz dr oc y.2.1 v).length ≤ m := by
  rw [length_walkRels, hb]
  rw [hy] at h
  exact h

end Place

end SymPlGH.Evaluation.Odd.Record
