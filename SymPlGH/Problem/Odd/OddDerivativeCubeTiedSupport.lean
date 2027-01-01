module

public import SymPlGH.Problem.Odd.OddDerivativeCubeTiedResidue
public import SymPlGH.Problem.Odd.OddDerivativeCubeSummation

/-!
# The retained support sum through five private-corner ties

The five equality constraints identify exactly the six private
coordinates. Three positive phases and three conjugates on that one
coordinate leave its sixth power of the modulus.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube.Tied

open SymPlGH.TwoSorted.StarCube (Corner)
open scoped Classical BigOperators ComplexConjugate

/-- Equality across the five selected primal edges. -/
def TiedCorners {X : Type*} (v : Corner → X) : Prop := ∀ t : Tie, v (ends t 0) = v (ends t 1)

/-- The corners are tied exactly when all corners other than 0 and 4 have the value at corner 1. -/
theorem tiedCorners_iff_constant {X : Type*} (v : Corner → X) :
    TiedCorners v ↔ ∀ i : Corner, i ≠ 0 → i ≠ 4 → v i = v 1 := by
  constructor
  · intro ties i not0 not4
    have t0 : v 2 = v 3 := ties 0
    have t1 : v 3 = v 1 := ties 1
    have t2 : v 1 = v 5 := ties 2
    have t3 : v 5 = v 7 := ties 3
    have t4 : v 7 = v 6 := ties 4
    fin_cases i
    · exact (not0 rfl).elim
    · rfl
    · exact t0.trans t1
    · exact t1
    · exact (not4 rfl).elim
    · exact t2.symm
    · exact (t2.trans (t3.trans t4)).symm
    · exact (t2.trans t3).symm
  · intro all t
    exact (all (ends t 0) (ends_private t 0).1 (ends_private t 0).2).trans
      (all (ends t 1) (ends_private t 1).1 (ends_private t 1).2).symm

/-- A fixed pair of terminal colours leaves exactly one common
retained colour at all six private corners. -/
def pinnedTiedEquiv {X : Type*} (x y : X) : X ≃
    {v : Corner → X // v 0 = x ∧ v 4 = y ∧ TiedCorners v} where
  toFun z := ⟨fun i => if i = 0 then x else if i = 4 then y else z,by simp,by simp,
    (tiedCorners_iff_constant _).mpr (by intro i h0 h4; simp [h0,h4])⟩
  invFun v := v.val 1
  left_inv z := by simp
  right_inv v := by
    apply Subtype.ext
    funext i
    change (if i = 0 then x else if i = 4 then y else v.val 1) = v.val i
    by_cases h0 : i = 0
    · simpa only [h0,ite_true] using v.property.1.symm
    · by_cases h4 : i = 4
      · simpa [h0,h4] using v.property.2.1.symm
      · simp only [h0,h4,ite_false]
        exact ((tiedCorners_iff_constant v.val).mp v.property.2.2 i h0 h4).symm

/-- Exact retained summation on the tied chart. -/
theorem sum_tiedCornerFields {X : Type*} [Fintype X] [DecidableEq X] (f : X → ℂ) (x y : X) :
    (∑ v : Corner → X, if v 0 = x ∧ v 4 = y ∧ TiedCorners v then signedCornerField f v else 0) =
      ∑ z : X, ((‖f z‖ : ℂ) ^ 6) := by
  rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ,
    ← (pinnedTiedEquiv x y).sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  change signedCornerField f (fun i => if i = 0 then x else if i = 4 then y else z) = _
  calc
    _ = (f z * conj (f z)) ^ 3 := by simp [signedCornerField]; ring
    _ = _ := by rw [Complex.mul_conj']; ring

/-- Unit-modulus retained data on a support contributes its exact
support cardinality. This includes arbitrary phases on that support. -/
theorem sum_tiedCornerFields_eq_supportCard {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → ℂ) (support : Finset X) (x y : X)
    (unit : ∀ z ∈ support, ‖f z‖ = 1) (zero : ∀ z ∉ support, f z = 0) :
    (∑ v : Corner → X, if v 0 = x ∧ v 4 = y ∧ TiedCorners v then signedCornerField f v else 0) =
      (support.card : ℂ) := by
  rw [sum_tiedCornerFields]
  have term (z : X) : ((‖f z‖ : ℂ) ^ 6) = if z ∈ support then 1 else 0 := by
    by_cases h : z ∈ support
    · simp [h,unit _ h]
    · simp [h,zero _ h]
  simp only [term,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
    nsmul_eq_mul,mul_one]

end SymPlGH.TwoSorted.DerivativeCube.Tied
