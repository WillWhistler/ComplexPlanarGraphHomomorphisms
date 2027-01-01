module

public import SymPlGH.Even.Direct.StringVectors
public import SymPlGH.Problem.Native.NativeHigherCarryPacketCut

/-!
# The class vectors of the carries and their matched identity

Lemmas 14.13 and 14.21. A carry
`W_(R,-r)` has the class basis `v_C`, the columns of its phased class chart; the class vector of a
colour is placed on the physical site of the carry by the phases of its class (an unnormalised field
state, the normalisation `balancedCopyScale` read outside the field, Theorem 14.1). The own passage of the
carry fixes `v_(C(i))` at the colour `i` (the matched column of Lemma 14.13), so the compression of the
placed class vector by the letter coordinates is matched in the table.

* `carryClassState`: the placed class vector of a class.
* `carryClassState_read`: its complex read is `balancedCopyScale` times the class column of the chart.
* `passageBlock_matched_of_point`: the matched column of a passage in block form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeCarryChart

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {d : R.PortCurrent}
  {J C : Type} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  (T : NativeCarryChart side R colour embed d J C)

local notation "H" => physicalPinChart (singleHostNumbering colour)

end SymPlGH.TwoSorted.NativeCarryChart

namespace SymPlGH.Record.Direct

open SymPlGH.TwoSorted
open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

/-- **The matched column in block form** (Lemma 14.13): if a passage sends `e_i ⊗ e_(f i)` to
`e_(f i) ⊗ e_i` for every colour `i`, its block at the output `j` and the input `i` fixes `e_(f i)` when
`j = i` and kills it otherwise. -/
theorem passageBlock_matched_of_point {X Q : Type} [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q]
    (op : Matrix (X × Q) (Q × X) ℂ) (f : Q → X)
    (point : ∀ i, op *ᵥ Pi.single (i, f i) 1 = Pi.single (f i, i) 1) (j i : Q) :
    passageBlock op j i *ᵥ Pi.single (f i) 1 = if j = i then Pi.single (f i) 1 else 0 := by
  funext a
  have e := congrFun (point i) (a, j)
  rw [Matrix.mulVec_single_one] at e
  rw [Matrix.mulVec_single_one]
  change op (a, j) (i, f i) = _
  rw [show op (a, j) (i, f i) = (op.col (i, f i)) (a, j) from rfl, e]
  by_cases hj : j = i
  · subst hj
    by_cases ha : a = f j <;> simp [ha]
  · simp [hj]


variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K'] {φ : K' →+* ℂ}

end SymPlGH.Record.Direct
