module

public import SymPlGH.Hardness.Ordinary.Chart.SepClass
public import Mathlib.Topology.Instances.Matrix

/-!
# The word sum as a function of its families

See Section 35. The looped word gadget is
an even actual binary (`loopedWord_mem_lib`) whose class matrix is
`κ · classWord S A M` (`res_loopedWord_image`). The word sum is quadratic in
the family `A` of the last wire and linear in the family `M` of the middle
edge (`classWord_smul`, `classWord_sum`), and continuous in both
(`continuous_classWord`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- With unit core diagonal, the looped word gadget on an even library binary lies in the even
    library. -/
theorem loopedWord_mem_lib (hdiag : ∀ a, L.core a a = 1) {T : Matrix (Fin q) (Fin q) P.field.K}
    (hT : T ∈ Lib P L 0 0) {Y : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hY : ∀ x y, P.field.complexEmbedding (T x y) = Y (L.rowClass x) (L.rowClass y)) (k a : ℕ) :
    loopedWord P L T k a ∈ Lib P L 0 0 := by
  obtain ⟨κ, -, hκ⟩ := loopedWord_image hdiag hY
  refine ⟨loopedWord_actual hT k a, ?_, ?_⟩
  · intro x x' z hx
    simp only [pow_zero, mul_one]
    rw [hκ, hκ, hx]
  · intro z y y' hy
    simp only [pow_zero, mul_one]
    rw [hκ, hκ, hy]

/-- With unit core diagonal, the class matrix of the looped word gadget is a fixed nonzero multiple
    of the class word of the powers of the class image. -/
theorem res_loopedWord_image (hdiag : ∀ a, L.core a a = 1) {T : Matrix (Fin q) (Fin q) P.field.K}
    {Y : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hY : ∀ x y, P.field.complexEmbedding (T x y) = Y (L.rowClass x) (L.rowClass y)) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (k a : ℕ) (c c' : Fin L.order),
      P.field.complexEmbedding (res P L (loopedWord P L T k a) c c') =
        κ * classWord L.core (Matrix.of fun c d => Y c d ^ (k + 1))
          (Matrix.of fun c d => Y c d ^ (a + 1)) c c' := by
  obtain ⟨κ, hκ0, hκ⟩ := loopedWord_image hdiag hY
  refine ⟨κ, hκ0, fun k a c c' => ?_⟩
  change P.field.complexEmbedding (loopedWord P L T k a (classRep P L c) (classRep P L c')) = _
  rw [hκ, classRep_spec, classRep_spec]

section Algebra

variable {n : Type} [Fintype n]

/-- The class word scales by `t ^ 2 t'` when its two families are scaled by `t` and `t'`. -/
theorem classWord_smul (S A M : Matrix n n ℂ) (t t' : ℂ) (c c' : n) :
    classWord S (Matrix.of fun u v => t * A u v) (Matrix.of fun u v => t' * M u v) c c' =
      t ^ 2 * t' * classWord S A M c c' := by
  simp only [classWord, classTerm, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun lc _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun lb _ =>
      Finset.sum_congr rfl fun la _ => ?_
  ring

/-- The class word is additive in its last family. -/
theorem classWord_add (S A M M' : Matrix n n ℂ) (c c' : n) :
    classWord S A (M + M') c c' = classWord S A M c c' + classWord S A M' c c' := by
  have e : ∀ b lc m lb la, classTerm S A (M + M') c c' b lc m lb la =
      classTerm S A M c c' b lc m lb la + classTerm S A M' c c' b lc m lb la := by
    intro b lc m lb la
    simp only [classTerm, Matrix.add_apply]
    ring
  simp only [classWord, e, Finset.sum_add_distrib]

/-- The class word is homogeneous in its last family. -/
theorem classWord_smulM (S A M : Matrix n n ℂ) (t : ℂ) (c c' : n) :
    classWord S A (t • M) c c' = t * classWord S A M c c' := by
  have e : ∀ b lc m lb la, classTerm S A (t • M) c c' b lc m lb la =
      t * classTerm S A M c c' b lc m lb la := by
    intro b lc m lb la
    simp only [classTerm, Matrix.smul_apply, smul_eq_mul]
    ring
  simp only [classWord, e, Finset.mul_sum]

/-- The class word is linear in its last family. -/
theorem classWord_sum {ι : Type} (S A : Matrix n n ℂ) (s : Finset ι) (f : ι → ℂ)
    (B : ι → Matrix n n ℂ) (c c' : n) :
    classWord S A (∑ x ∈ s, f x • B x) c c' = ∑ x ∈ s, f x * classWord S A (B x) c c' := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := classWord_smulM S A 0 0 c c'
    rw [zero_smul, zero_mul] at this
    exact this
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, classWord_add, classWord_smulM, ih]

/-- Each entry of the class word is continuous in the two families. -/
theorem continuous_classWord (S : Matrix n n ℂ) (c c' : n) :
    Continuous fun p : Matrix n n ℂ × Matrix n n ℂ => classWord S p.1 p.2 c c' := by
  have hA : ∀ i j, Continuous fun p : Matrix n n ℂ × Matrix n n ℂ => p.1 i j := fun i j =>
    continuous_fst.matrix_elem i j
  have hM : ∀ i j, Continuous fun p : Matrix n n ℂ × Matrix n n ℂ => p.2 i j := fun i j =>
    continuous_snd.matrix_elem i j
  delta classWord
  refine continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun lc _ => continuous_finsetSum _ fun m _ =>
    continuous_finsetSum _ fun lb _ => continuous_finsetSum _ fun la _ => ?_
  delta classTerm
  exact ((((((((((continuous_const.mul ((hA c la).mul continuous_const)).mul continuous_const).mul continuous_const).mul continuous_const).mul continuous_const).mul (hM m b)).mul continuous_const).mul continuous_const).mul ((hA lc c').mul continuous_const)).mul continuous_const)

end Algebra

end SymPlGH.Hardness.Ordinary.Chart
