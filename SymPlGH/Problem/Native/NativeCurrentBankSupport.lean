module

public import SymPlGH.Problem.Native.NativeCarriedCurrentCharts
public import SymPlGH.Problem.Native.NativeCurrentChannelProduct
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardReturnSquare

/-!
# Physical support of an original based current

The marked atom reads the uniform average on the selected
component rectangle. Every carried atom vanishes away
from that same rectangle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition
open SymPlGH.ChannelProjection (entries)
open scoped Matrix ComplexOrder

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "A" => C.split.codeAtom
local notation "η" => (1 : I → ℂ)
local notation "U[" V "]" => leftKrausFactor V (C.codeAtomMatrix.submatrix Prod.swap id)

omit [Nonempty I] in
/-- The native input occupies exactly the numbered carried chart
and has one independent Kraus column per common code atom. -/
theorem carriedCurrent_fullRank (root : Atom) (V : Matrix I I ℂ)
    (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) :
    (krausColumnFactor U[V]).rank = C.split.blockCount ∧
    (∀ v, v ∈ krausColumnSpan U[V] ↔ ∃ q, C.carriedAtomProbeChart V root *ᵥ q = v) := by
  let J := C.carriedAtomProbeChart V root
  have factor : krausColumnFactor U[V] = C.codeAtomLength root • J := by
    ext ⟨i,j⟩ a
    exact congrFun (C.carriedAtomProbeChart_scaled V root a) (i,j)
  have jIso : Jᴴ * J = 1 := C.carriedAtomProbeChart_isometry V iso coiso root
  have rank := Matrix.rank_mul_le_right Jᴴ J
  rw [jIso,Matrix.rank_one,Fintype.card_fin] at rank
  have cut := Matrix.rank_le_card_width J
  rw [Fintype.card_fin] at cut
  have actual : (krausColumnFactor U[V]).rank = J.rank := by
    rw [factor,Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (C.atomChartLength_live root))]
  exact ⟨actual.trans (Nat.le_antisymm cut rank),
    C.carriedAtomProbeChart_range V root _ (C.mem_carriedAtomKrausSpan V)⟩

/-- The marked chart column is nonnegative and supports the
entire saturated Kraus span. The component certificate lives
on the original physical host. -/
theorem carriedCurrent_support_of_components
    (root : Atom) (V : Matrix I I ℂ) (unit : V *ᵥ η = η)
    (finite : (ResidueBoundaryGadget.rays R (MarkedRectangularOperator.neutralChannelWord side)).Finite)
    (classes : Setoid I) (size : ℕ) (positive : 0 < size)
    (sizes : ∀ i, (matrixAverageClass classes i).card = size)
    (average : A root = (matrixClassAverage classes).map Complex.ofReal)
    (π : Equiv.Perm (Quotient classes))
    (component : ∀ i j, Quotient.mk classes i ≠ π (Quotient.mk classes j) → V i j = 0) :
    let J := C.carriedAtomProbeChart V root
    (∀ i j, 0 ≤ J (i,j) root) ∧
      (∀ v ∈ krausColumnSpan U[V], ∀ i j, J (i,j) root = 0 → v (i,j) = 0) := by
  classical
  let α := C.codeAtomLength root
  have αNonnegative : 0 ≤ α⁻¹ := by
    rw [show α⁻¹ = ((Real.sqrt (C.split.size root : ℝ))⁻¹ : ℝ) from (Complex.ofReal_inv _).symm]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have countNonnegative : 0 ≤ (size : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  have countLive : (size : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr positive.ne')
  have allRows (i : I) : ∑ k, V i k = 1 := by
    simpa only [Matrix.mulVec,dotProduct,Pi.one_apply,mul_one] using congrFun unit i
  let cs := Quotient.mk classes
  have entry (k j : I) : A root k j = if cs k = cs j then (size : ℂ)⁻¹ else 0 := by
    rw [average]
    have rel : classes.r k j ↔ cs k = cs j := ⟨Quotient.sound,Quotient.exact⟩
    simp only [Matrix.map_apply,matrixClassAverage,sizes,rel]
    split <;> simp
  have projection (i j : I) : (V * A root) i j =
      if cs i = π (cs j) then (size : ℂ)⁻¹ else 0 := by
    rw [Matrix.mul_apply]
    by_cases placed : cs i = π (cs j)
    · rw [ite_eq_left placed,← one_mul ((size : ℂ)⁻¹),← allRows i,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [entry]
      by_cases same : cs k = cs j
      · rw [ite_eq_left same]
      · have zero := component i k (fun h => same (π.injective (h.symm.trans placed)))
        rw [zero,zero_mul,zero_mul]
    · rw [ite_eq_right placed]
      apply Finset.sum_eq_zero
      intro k _
      rw [entry]
      by_cases same : cs k = cs j
      · have zero := component i k (fun h => placed (h.trans (congrArg π same)))
        rw [zero,zero_mul]
      · rw [ite_eq_right same,mul_zero]
  have marked (i j : I) : C.carriedAtomProbeChart V root (i,j) root =
      α⁻¹ * (if cs i = π (cs j) then (size : ℂ)⁻¹ else 0) := by
    rw [C.carriedAtomProbeChart_entry,projection]
  obtain ⟨_,_,part,_⟩ := C.flatCodeAtoms_of_uniformClassAverage root classes size positive sizes average finite
  constructor
  · intro i j
    rw [marked]
    split
    · exact mul_nonneg αNonnegative countNonnegative
    · rw [mul_zero]
  · intro v member i j zero
    have off : cs i ≠ π (cs j) := by
      intro h
      rw [marked,ite_eq_left h] at zero
      exact mul_ne_zero (inv_ne_zero (C.atomChartLength_live root)) countLive zero
    have carried (a : Atom) : (V * A a) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases same : classes.r k j
      · have z := component i k (fun h => off (h.trans (congrArg π (Quotient.sound same))))
        rw [z,zero_mul]
      · rw [part a k j same,mul_zero]
    let X := Matrix.of fun p q => v (p,q)
    have occupied : entries X ∈ krausColumnSpan U[V] := member
    obtain ⟨c,read⟩ := (C.mem_carriedAtomKrausSpan V X).mp occupied
    have value := congrArg (fun M : Matrix I I ℂ => M i j) read
    simpa only [X,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,carried,
      mul_zero,Finset.sum_const_zero] using value

end SymPlGH.TwoSorted.NativeUniformCodeModel
