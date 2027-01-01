module

public import SymPlGH.Problem.Native.NativeUniformAtomComponents
public import SymPlGH.Core.Checkerboard.CheckerboardCurrentComponentSupport

/-!
# The common component permutation of a positive return

The normalized characteristic vectors of the original
uniform atom give its component chart. The weighted return
forces the unitary to act between exactly those components.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder Classical

namespace SymPlGH.CopyPartition

open SymPlGH.Core

variable {I : Type*} [Fintype I]

/-- The averages on equally sized classes are orthonormal
and their Gram is the ordinary class-average matrix. -/
theorem checkerboardComponentAverages_classAverage
    (classes : Setoid I) [Fintype (Quotient classes)]
    (size : ℕ) (positive : 0 < size) (sizes : ∀ i, (matrixAverageClass classes i).card = size) :
    let J := checkerboardComponentAverages (Quotient.mk classes) (Real.sqrt (size : ℝ) : ℂ)⁻¹
    Jᴴ * J = 1 ∧ J * Jᴴ = (matrixClassAverage classes).map Complex.ofReal := by
  let c : ℂ := (Real.sqrt (size : ℝ) : ℂ)⁻¹
  let component := Quotient.mk classes
  let J := checkerboardComponentAverages component c
  have real : star c = c := by
    unfold c
    rw [star_inv₀]
    exact congrArg Inv.inv (Complex.conj_ofReal _)
  have square : c * c = (size : ℂ)⁻¹ := by
    unfold c
    rw [← mul_inv_rev, ← pow_two, ← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have read (i : I) (s : Quotient classes) : J i s = if component i = s then c else 0 := rfl
  have identify (i j : I) : component i = component j ↔ classes.r i j :=
    ⟨Quotient.exact,Quotient.sound⟩
  change Jᴴ * J = 1 ∧ J * Jᴴ = _
  constructor
  · ext s t
    by_cases same : s = t
    · subst t
      induction s using Quotient.inductionOn with
      | _ i =>
        change (Jᴴ * J) (component i) (component i) = _
        rw [Matrix.one_apply_eq,Matrix.mul_apply]
        have term (j : I) : Jᴴ (component i) j * J j (component i) =
            if j ∈ matrixAverageClass classes i then c*c else 0 := by
          rw [Matrix.conjTranspose_apply, read]
          have member : j ∈ matrixAverageClass classes i ↔ component j = component i :=
            (mem_matrixAverageClass classes).trans
              ⟨fun h => (identify j i).mpr (classes.symm h),fun h => classes.symm ((identify j i).mp h)⟩
          by_cases hit : j ∈ matrixAverageClass classes i
          · rw [ite_eq_left hit,ite_eq_left (member.mp hit),real]
          · rw [ite_eq_right hit,ite_eq_right (fun h => hit (member.mpr h)),star_zero,zero_mul]
        have select : Finset.univ.filter (· ∈ matrixAverageClass classes i) =
            matrixAverageClass classes i := by
          ext j
          simp
        simp only [term, ← Finset.sum_filter,select,Finset.sum_const,nsmul_eq_mul,sizes,square]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr positive.ne')
    · rw [Matrix.one_apply_ne same,Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro i _
      simp only [Matrix.conjTranspose_apply,read]
      by_cases first : component i = s
      · rw [ite_eq_left first,ite_eq_right (fun h => same (first.symm.trans h)),mul_zero]
      · rw [ite_eq_right first,star_zero,zero_mul]
  · ext i j
    rw [Matrix.mul_apply,Matrix.map_apply]
    have only (s : Quotient classes) (other : s ≠ component i) : J i s * Jᴴ s j = 0 := by
      rw [read,ite_eq_right (Ne.symm other),zero_mul]
    rw [Finset.sum_eq_single (component i) (fun s _ => only s)
      (fun missing => (missing (Finset.mem_univ _)).elim)]
    simp only [Matrix.conjTranspose_apply,read,ite_true,matrixClassAverage,sizes]
    by_cases same : classes.r i j
    · rw [ite_eq_left ((identify j i).mpr (classes.symm same)),real,square,ite_eq_left same,
        Complex.ofReal_inv,Complex.ofReal_natCast]
    · rw [ite_eq_right (fun h => same (classes.symm ((identify j i).mp h))),star_zero,mul_zero,
        ite_eq_right same,Complex.ofReal_zero]

end SymPlGH.CopyPartition

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

/-- A positive weighted return on the common uniform atom
forces a permutation of the original colour classes. -/
theorem exists_nativeComponentPermutation (a₀ : Fin C.split.blockCount)
    (line : ∀ a, C.split.codeAtom a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0)
    (typed : ∀ i, shoreSide (colour i) = side)
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (finite : (ResidueBoundaryGadget.rays R (neutralChannelWord side)).Finite)
    (W B : Matrix I I ℂ) (unitary : Wᴴ * W = 1)
    (preserves : Commute W (C.split.codeAtom a₀))
    (read : B * C.split.codeAtom a₀ = W * C.split.codeAtom a₀)
    (nonnegative : ∀ a b, 0 ≤ B a b) (transfer : ∀ a b, B a b = 0 → W a b = 0) :
    ∃ (classes : Setoid I) (size : ℕ) (π : Equiv.Perm (Quotient classes)),
      0 < size ∧ (∀ i, (matrixAverageClass classes i).card = size) ∧
      C.split.codeAtom a₀ = (matrixClassAverage classes).map Complex.ofReal ∧
      ∀ i j, Quotient.mk classes i ≠ π (Quotient.mk classes j) → W i j = 0 := by
  obtain ⟨classes,size,positive,sizes,_,atom⟩ :=
    C.exists_nativeUniformAtomComponents a₀ line typed complete finite
  let _ : Fintype (Quotient classes) := Fintype.ofFinite _
  let c : ℂ := (Real.sqrt (size : ℝ) : ℂ)⁻¹
  let J := checkerboardComponentAverages (Quotient.mk classes) c
  have hc : 0 < c := by
    rw [show c = ((Real.sqrt (size : ℝ))⁻¹ : ℝ) from (Complex.ofReal_inv _).symm]
    exact Complex.zero_lt_real.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr positive)))
  obtain ⟨iso,gram⟩ := checkerboardComponentAverages_classAverage classes size positive sizes
  have projection : J * Jᴴ = C.split.codeAtom a₀ := gram.trans atom.symm
  have onChart : B * J = W * J := by
    have fixes : C.split.codeAtom a₀ * J = J := by
      rw [← projection,Matrix.mul_assoc,iso,Matrix.mul_one]
    simpa only [Matrix.mul_assoc,fixes] using congrArg (· * J) read
  have commutes : Commute W (J * Jᴴ) := by rwa [projection]
  obtain ⟨π,permutes⟩ := exists_componentPermutation_of_weightedReturn
    (Quotient.mk classes) hc W B unitary nonnegative transfer iso commutes onChart
  exact ⟨classes,size,π,positive,sizes,atom,permutes⟩

end SymPlGH.TwoSorted.NativeUniformCodeModel
