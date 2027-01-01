module

public import SymPlGH.Core.SignedTropicalSkewMatrix
public import SymPlGH.Core.SkewMatchingFromSignedColumnNorms

/-!
# The matching read from a tropical Hamming block

Ternary difference vectors are realized by two sign words.
Reading a common Hamming weight on them gives both signed
column norm equalities of the same skew coefficient matrix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH.SheetSelector (bitSign)
open scoped Matrix BigOperators Classical

variable {X J : Type} [Fintype X] [Nonempty X] [Fintype J]

/-- A skew block whose tropical square is a constant times
the Hamming distance of the full sign cube is a matching. -/
theorem exists_skewMatching_of_tropicalHamming
    (bits : X → J → Bool) (covers : Function.Surjective bits)
    (α : Matrix J J ℝ) (skew : αᵀ = -α)
    (live : ∀ i, ∃ z, α z i ≠ 0)
    (scale : ℝ) (positive : 0 < scale) (A : Matrix X X ℝ)
    (read : ∀ x y, A x y = scale * ((bitSign ∘ bits x) ⬝ᵥ α *ᵥ (bitSign ∘ bits y)))
    (mass : ℝ)
    (distance : ∀ x y, tropicalSeries A A x y =
      mass * ∑ j, if bits x j = bits y j then 0 else (1 : ℝ)) :
    ∃ matching : J ≃ J,
      Function.Involutive matching ∧ (∀ j, matching j ≠ j) ∧
      ∀ i j, α i j ≠ 0 ↔ i = matching j := by
  have exactNorm (w : J → ℝ) (ternary : ∀ j, w j = 0 ∨ w j = 1 ∨ w j = -1) :
      (2 * scale) * (∑ j, |(α *ᵥ w) j|) = mass * ∑ j, if w j = 0 then 0 else 1 := by
    let left (j : J) : Bool := decide (w j = 1)
    let right (j : J) : Bool := decide (w j = -1)
    obtain ⟨x,readX⟩ := covers left
    obtain ⟨y,readY⟩ := covers right
    have vector : (bitSign (K := ℝ) ∘ bits y) - (bitSign ∘ bits x) = (2 : ℝ) • w := by
      rw [readX,readY]
      funext j
      rcases ternary j with atEntry | atEntry | atEntry <;>
        norm_num [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          left,right,bitSign,atEntry]
    have count (j : J) : (if bits x j = bits y j then 0 else (1 : ℝ)) =
        if w j = 0 then 0 else 1 := by
      rw [readX,readY]
      rcases ternary j with atEntry | atEntry | atEntry <;> norm_num [left,right,atEntry]
    have value := (tropicalSeries_apply_of_signCubeSkew bits covers α skew scale positive.le A read x y).symm.trans
      (distance x y)
    rw [vector, Matrix.mulVec_smul] at value
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      ← Finset.mul_sum, ← mul_assoc, mul_comm scale (2 : ℝ), count] at value
    exact value
  let basis (i : J) : J → ℝ := Pi.single i 1
  have mulRead (i : J) : α *ᵥ basis i = α.col i := by
    ext z
    simp [Matrix.mulVec, dotProduct, basis, Pi.single_apply]
  have basisNorm (i : J) : (2 * scale) * (∑ z, |α z i|) = mass := by
    have law := exactNorm (basis i) (fun j => by
      by_cases same : j = i <;> simp [basis,same])
    rw [mulRead] at law
    simpa [basis,Pi.single_apply] using law
  have paired (i j : J) (different : i ≠ j) :
      (2 * scale) * (∑ z, |α z i + α z j|) = 2 * mass ∧
      (2 * scale) * (∑ z, |α z i - α z j|) = 2 * mass := by
    have casesAdd (z : J) : (basis i + basis j) z = 0 ∨ (basis i + basis j) z = 1 ∨
        (basis i + basis j) z = -1 := by
      rcases eq_or_ne z i with rfl | first <;> rcases eq_or_ne z j with rfl | second <;>
        simp_all [basis]
    have casesSub (z : J) : (basis i - basis j) z = 0 ∨ (basis i - basis j) z = 1 ∨
        (basis i - basis j) z = -1 := by
      rcases eq_or_ne z i with rfl | first <;> rcases eq_or_ne z j with rfl | second <;>
        simp_all [basis]
    have masks (subtract : Bool) (z : J) :
        (if (if subtract then basis i - basis j else basis i + basis j) z = 0 then 0 else (1 : ℝ)) =
          (if z = i then 1 else 0) + (if z = j then 1 else 0) := by
      cases subtract <;> rcases eq_or_ne z i with rfl | first <;> rcases eq_or_ne z j with rfl | second <;>
        simp_all [basis]
    have add := exactNorm (basis i + basis j) casesAdd
    have sub := exactNorm (basis i - basis j) casesSub
    rw [Matrix.mulVec_add, mulRead, mulRead] at add
    rw [Matrix.mulVec_sub, mulRead, mulRead] at sub
    have masksAdd := masks false
    have masksSub := masks true
    simp only [Bool.false_eq_true, ite_false, ite_true] at masksAdd masksSub
    simp_rw [masksAdd] at add
    simp_rw [masksSub] at sub
    have sum : (∑ z : J, ((if z = i then (1 : ℝ) else 0) + (if z = j then 1 else 0))) = 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    rw [sum, mul_comm mass] at add sub
    exact ⟨add,sub⟩
  have scaleLive : (2 * scale) ≠ 0 := (mul_pos (by norm_num) positive).ne'
  apply exists_skewMatching_of_signedL1Additivity α skew live
  · intro i j diff
    apply mul_left_cancel₀ scaleLive
    rw [(paired i j diff).1, Finset.sum_add_distrib, mul_add, basisNorm, basisNorm, two_mul]
  · intro i j diff
    apply mul_left_cancel₀ scaleLive
    rw [(paired i j diff).2, Finset.sum_add_distrib, mul_add, basisNorm, basisNorm, two_mul]

end SymPlGH
