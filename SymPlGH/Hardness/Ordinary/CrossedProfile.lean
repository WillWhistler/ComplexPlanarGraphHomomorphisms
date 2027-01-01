module

public import SymPlGH.Hardness.Ordinary.CrossedBlocks
public import SymPlGH.Hardness.Ordinary.ResidualOCodeTest
public import SymPlGH.Hardness.Ordinary.OddUnary
public import SymPlGH.Hardness.Ordinary.OuterLabelKit

@[expose] public section

attribute [local simp] Function.swap

/-!
# The profile test is an instance of the test on the outer code

Lemma 32.7: the rank-one equation on the outer Gram of the profiles
(`Channel.nestedProfile`) follows from the crossed test on the outer code
(`OCodeTestStatement`) applied to the profile Gram itself
(`nestedProfile_localRankOne_of_oCode`).

The profile Gram is `Dᵀ D` with `D = 1_X Sᵀ` and `S` the pendant square of
`T` (`nestedProfile_eq`), so it is available whenever the available binaries
are closed under products, transposes and pendant squares; it is symmetric,
positive semidefinite and nonnegative. It is constant on the classes of
`E = D(X)` (`nestedProfile_dual_left`, `_right`), so its class sums are
`e² ·` itself (`outerSumR_of_invariant`), and the rank-one equation of the
class sums is the rank-one equation of the Gram.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Crossed

open Matrix SymPlGH.Hardness.Ordinary.Channel SymPlGH.Hardness.Ordinary.Outer SymPlGH.TwoSorted
open SymPlGH.Core SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The class sums of a matrix constant on the classes. -/
theorem outerSumR_of_invariant (E : Setoid ι) {e : ℕ} (wE : ClassAverageWidth E e)
    (Y : Matrix ι ι ℝ) (inv : ∀ z z' w, E.r z z' → Y z' w = Y z w ∧ Y w z' = Y w z) (z z' : ι) :
    outerSumR E Y z z' = (e : ℝ) * e * Y z z' := by
  unfold outerSumR
  have hrow : ∀ u, (∑ v, (if E.r z u then (1 : ℝ) else 0) * (if E.r z' v then (1 : ℝ) else 0) * Y u v) =
      (if E.r z u then (1 : ℝ) else 0) * (e * Y u z') := by
    intro u
    have hc : ∀ v, (if E.r z u then (1 : ℝ) else 0) * (if E.r z' v then (1 : ℝ) else 0) * Y u v =
        (if E.r z u then (1 : ℝ) else 0) * ((if E.r z' v then (1 : ℝ) else 0) * Y u z') := by
      intro v
      by_cases h : E.r z' v
      · rw [(inv z' v u h).2]; ring
      · simp [h]
    rw [Finset.sum_congr rfl fun v _ => hc v, ← Finset.mul_sum, ← Finset.sum_mul]
    congr 2
    rw [Finset.sum_boole, ← wE z']
    unfold matrixAverageClass
    congr 1
  rw [Finset.sum_congr rfl fun u _ => hrow u]
  have hc : ∀ u, (if E.r z u then (1 : ℝ) else 0) * (e * Y u z') =
      (if E.r z u then (1 : ℝ) else 0) * (e * Y z z') := by
    intro u
    by_cases h : E.r z u
    · rw [(inv z u z' h).1]
    · simp [h]
  rw [Finset.sum_congr rfl fun u _ => hc u, ← Finset.sum_mul, Finset.sum_boole, ← wE z]
  unfold matrixAverageClass
  ring_nf

omit [DecidableEq ι] in
/-- **The profile Gram as a product**: `Dᵀ D` with `D = 1_X Sᵀ`. -/
theorem nestedProfile_eq (H : Matrix ι ι ℂ) (X : Setoid ι) (T : Matrix ι ι ℝ) :
    nestedProfile H X T =
      ((Matrix.of fun a b => if X.r a b then (1 : ℝ) else 0) * (nestedSquare H T)ᵀ)ᵀ *
        ((Matrix.of fun a b => if X.r a b then (1 : ℝ) else 0) * (nestedSquare H T)ᵀ) := by
  ext z z'
  simp only [nestedProfile, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun y₀ _ => ?_
  have hD : ∀ w, (nestedEntry H X T y₀ w w).re =
      ∑ y, (if X.r y₀ y then (1 : ℝ) else 0) * nestedSquare H T w y := by
    intro w
    simp only [nestedEntry, Complex.re_sum, nestedSquare]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, one_mul]
    · simp
  rw [hD, hD]
  simp only [Matrix.of_apply]

variable {h : ℕ}

/-- **The profile test from the test on the outer code.** -/
theorem nestedProfile_localRankOne_of_oCode (ocode : OCodeTestStatement)
    (host : SymPlGH.GHStatement.Presentation h) (nonhard : ¬ SymPlGH.GHStatement.IsTuringHard host)
    {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i)
    (Av : Matrix ι ι ℝ → Prop) (access : LevelAccess host H Av)
    (smul : ∀ (A : Matrix ι ι ℝ) (c : ℕ), Av A → Av ((c : ℝ) • A))
    (mul : ∀ A B : Matrix ι ι ℝ, Av A → Av B → Av (A * B))
    (transpose : ∀ A : Matrix ι ι ℝ, Av A → Av Aᵀ)
    (square : ∀ A : Matrix ι ι ℝ, Av A → Av (nestedSquare H A))
    (X : Setoid ι) (a e : ℕ) {T : Matrix ι ι ℝ} (avX : Av (matrixClassAverage X))
    (avE : Av (matrixClassAverage (hadamardColumnDual H hH X)))
    (wX : ClassAverageWidth X a) (wE : ClassAverageWidth (hadamardColumnDual H hH X) e)
    (sat : a * e = Fintype.card ι) (incl : X ≤ hadamardColumnDual H hH X) (avT : Av T)
    (hT : T.IsSymm) (off : ∀ y y', ¬ X.r y y' → T y y' = 0) :
    LocalRankOne (nestedProfile H X T) := by
  set E := hadamardColumnDual H hH X with hE
  intro z z' hne
  have ha : a ≠ 0 := width_ne_zero X a wX z
  have he : (e : ℝ) ≠ 0 := by exact_mod_cast width_ne_zero E e wE z
  let J : Matrix ι ι ℝ := Matrix.of fun u v => if X.r u v then (1 : ℝ) else 0
  have avJ : Av J := by
    have h := smul _ a avX
    have e' : ((a : ℝ) • matrixClassAverage X) = J := by
      funext u v
      exact smul_classAverage_apply X a wX ha u v
    rwa [e'] at h
  let D : Matrix ι ι ℝ := J * (nestedSquare H T)ᵀ
  have avD : Av D := mul _ _ avJ (transpose _ (square _ avT))
  have hY : nestedProfile H X T = Dᵀ * D := nestedProfile_eq H X T
  have avY : Av (Dᵀ * D) := mul _ _ (transpose _ avD) avD
  have symmY : (Dᵀ * D).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have psdY : (Dᵀ * D).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self D
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have nnY : ∀ u v, 0 ≤ (Dᵀ * D) u v := fun u v => by
    rw [← hY]; exact nestedProfile_nonneg u v
  have inv : ∀ u u' w, E.r u u' → (Dᵀ * D) u' w = (Dᵀ * D) u w ∧ (Dᵀ * D) w u' = (Dᵀ * D) w u := by
    intro u u' w hu
    rw [← hY]
    exact ⟨nestedProfile_dual_left hH hsym incl hT off w hu,
      nestedProfile_dual_right hH hsym incl hT off w hu⟩
  have hsum := outerSumR_of_invariant E wE (Dᵀ * D) inv
  rw [hY] at hne ⊢
  have hne' : outerSumR E (Dᵀ * D) z z' ≠ 0 := by
    rw [hsum]
    exact mul_ne_zero (mul_ne_zero he he) hne
  have key := ocode host nonhard H hH hsym Av access X a e (Dᵀ * D) avX avE (smul _ a avX)
    (smul _ e avE) wX wE sat incl avY symmY psdY nnY z z' hne'
  rw [hsum, hsum, hsum, hsum] at key
  have hs : (Dᵀ * D) z' z = (Dᵀ * D) z z' := by rw [← hY]; exact nestedProfile_symm z' z
  rw [hs] at key
  have hee : (e : ℝ) * e * ((e : ℝ) * e) ≠ 0 := by positivity
  have : ((e : ℝ) * e * ((e : ℝ) * e)) * ((Dᵀ * D) z z' ^ 2) =
      ((e : ℝ) * e * ((e : ℝ) * e)) * ((Dᵀ * D) z z * (Dᵀ * D) z' z') := by
    linear_combination key
  exact mul_left_cancel₀ hee this

end SymPlGH.Hardness.Ordinary.Crossed
