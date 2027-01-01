module

public import SymPlGH.Algebra.SuperStar.BlockRep
public import SymPlGH.Algebra.SuperStar.Rescale
public import SymPlGH.Algebra.SuperStar.MatrixChartTrivial

/-!
# Lemma 15.14 (SA1), the structure: a finite `*`-algebra with trivial parity whose trace is the trace of its left
# multiplications is a direct sum of full matrix algebras in orthonormal matrix charts

Let `A` be a finite `*`-algebra with the trivial parity and `τ(x) = Tr L_x`. Then there are blocks `l` of sizes
`s_l > 0`, isometries `W_l : ℂ^{s_l} ⊗ ℂ^{s_l} → A` with orthogonal ranges summing to `A`, and nonzero real scales
`σ_l` with `σ_l² s_l = 1`, such that `x ↦ (σ_l W_l^* x)_l`, read as matrices, is multiplicative and unital
(`exists_blockCharts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
open scoped BigOperators Kronecker

/-- The matrix with coordinates `w`. -/
def toMat {s : ℕ} (w : Fin s × Fin s → ℂ) : Matrix (Fin s) (Fin s) ℂ := Matrix.of fun a b => w (a, b)

theorem matCoords_toMat {s : ℕ} (w : Fin s × Fin s → ℂ) : matCoords (toMat w) = w := by
  funext ⟨a, b⟩; rfl

theorem toMat_matCoords {s : ℕ} (M : Matrix (Fin s) (Fin s) ℂ) : toMat (matCoords M) = M := by
  ext a b; rfl

variable {A : FinSuperStarAlgebra}

/-- **The blocks are minimal** among the even central projections. -/
theorem evenBlocks_minimal (Z : A.EvenBlocks) (l : Fin Z.r) :
    ∀ e, A.EvenCentral e → A.mul e e = e → A.mul e (Z.z l) = e → e = 0 ∨ e = Z.z l := by
  intro e he hee hel
  obtain ⟨c, rfl⟩ := Z.span e he
  have hzl : Z.z l = ∑ k, (if k = l then (1 : ℂ) else 0) • Z.z k := by simp
  have h1 : A.mul (∑ k, c k • Z.z k) (Z.z l) = c l • Z.z l := by
    conv_lhs => rw [hzl]
    rw [Z.mul_sum_sum]
    simp
  have h2 : A.mul (∑ k, c k • Z.z k) (∑ k, c k • Z.z k) = ∑ k, (c k * c k) • Z.z k := Z.mul_sum_sum c c
  rw [hel] at h1
  rw [h1] at hee ⊢
  have h3 : A.mul (c l • Z.z l) (c l • Z.z l) = (c l * c l) • Z.z l := by
    rw [smul_mul, mul_smul, Z.orth, if_pos rfl, smul_smul]
  rw [h3] at hee
  have hcl : (c l * c l - c l) • Z.z l = 0 := by rw [sub_smul, hee, sub_self]
  rcases smul_eq_zero.mp hcl with h | h
  · rcases mul_eq_zero.mp (show c l * (c l - 1) = 0 by linear_combination h) with h0 | h0
    · left; rw [h0, zero_smul]
    · right; rw [sub_eq_zero.mp h0, one_smul]
  · exact absurd h (Z.ne l)

theorem evenBlocks_idem (Z : A.EvenBlocks) (l : Fin Z.r) : A.mul (Z.z l) (Z.z l) = Z.z l := by
  rw [Z.orth, if_pos rfl]

/-- The product of two elements cut by a central idempotent. -/
theorem mul_cut_cut {z : Fin A.N → ℂ} (hz : A.EvenCentral z) (hzz : A.mul z z = z) (x y : Fin A.N → ℂ) :
    A.mul (A.mul z x) (A.mul z y) = A.mul z (A.mul x y) := by
  rw [mul_assoc', ← mul_assoc' x, hz.2 x, mul_assoc', ← mul_assoc' z, hzz]

/-- **A block of a finite `*`-algebra in a standard matrix chart.** -/
theorem exists_blockChart (hγ : A.γ = 1) (Z : A.EvenBlocks) (l : Fin Z.r) :
    ∃ (s : ℕ) (c : Matrix (Fin (Z.k l)) (Fin s × Fin s) ℂ), 0 < s ∧ Z.k l = s ^ 2 ∧ cᴴ * c = 1 ∧ c * cᴴ = 1 ∧
      (∀ X Y : Matrix (Fin s) (Fin s) ℂ,
        (corner (Z.central l) (evenBlocks_idem Z l) (Z.sa l) (Z.iso l) (Z.range l)).standardize.mul
          (c *ᵥ matCoords X) (c *ᵥ matCoords Y) = c *ᵥ matCoords (X * Y)) ∧
      c *ᵥ matCoords (1 : Matrix (Fin s) (Fin s) ℂ) =
        (corner (Z.central l) (evenBlocks_idem Z l) (Z.sa l) (Z.iso l) (Z.range l)).standardize.u := by
  set C := corner (Z.central l) (evenBlocks_idem Z l) (Z.sa l) (Z.iso l) (Z.range l) with hC
  have hγC : C.standardize.γ = 1 := by
    rw [standardize_γ]
    show (Z.V l)ᴴ * A.γ * Z.V l = 1
    rw [hγ, Matrix.mul_one, Z.iso]
  have hsimple : C.standardize.GradedSimple :=
    gradedSimple_rescale _ _ (corner_gradedSimple _ _ _ _ _ (evenBlocks_minimal Z l))
  have hN : 0 < C.standardize.N := by
    show 0 < Z.k l
    rcases Nat.eq_zero_or_pos (Z.k l) with h0 | h0
    · exfalso
      apply Z.ne l
      have hV : Z.V l * (Z.V l)ᴴ = 0 := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun a _ => absurd a.isLt (by omega)
      have := congrArg (· *ᵥ A.u) (Z.range l)
      simp only [hV, Matrix.zero_mulVec, leftMat_mulVec, mul_one'] at this
      exact this.symm
    · exact h0
  obtain ⟨s, hs, hNs, par, ⟨ch⟩⟩ := exists_matrixChart_of_trivialParity hγC hsimple standard_standardize hN
  exact ⟨s, ch.c, hs, hNs, ch.iso, ch.coiso, ch.mul, ch.unit⟩

/-- **A finite `*`-algebra with trivial parity and `τ = Tr L` is a direct sum of full matrix algebras**, in
orthonormal matrix charts: isometries `W_l` with orthogonal ranges summing to `A`, scales `σ_l` with
`σ_l² s_l = 1`, and `x ↦ σ_l W_l^* x`, read as an `s_l × s_l` matrix, multiplicative and unital. -/
theorem exists_blockCharts (hγ : A.γ = 1) (hτ : ∀ x, A.τ x = (A.leftMat x).trace) :
    ∃ (r : ℕ) (s : Fin r → ℕ) (W : ∀ l, Matrix (Fin A.N) (Fin (s l) × Fin (s l)) ℂ) (σ : Fin r → ℝ),
      (∀ l, 0 < s l) ∧ (∀ l, (W l)ᴴ * W l = 1) ∧ (∀ l l', l ≠ l' → (W l)ᴴ * W l' = 0) ∧
      (∑ l, W l * (W l)ᴴ = 1) ∧ (∀ l, σ l ≠ 0 ∧ ((σ l : ℂ)) ^ 2 * (s l : ℂ) = 1) ∧
      (∀ l x y, toMat ((σ l : ℂ) • ((W l)ᴴ *ᵥ A.mul x y)) =
        toMat ((σ l : ℂ) • ((W l)ᴴ *ᵥ x)) * toMat ((σ l : ℂ) • ((W l)ᴴ *ᵥ y))) ∧
      (∀ l, toMat ((σ l : ℂ) • ((W l)ᴴ *ᵥ A.u)) = 1) := by
  obtain ⟨Z⟩ := nonempty_evenBlocks A
  choose s c hs hk hiso hcoiso hmul hunit using fun l => exists_blockChart hγ Z l
  let C := fun l => corner (Z.central l) (evenBlocks_idem Z l) (Z.sa l) (Z.iso l) (Z.range l)
  refine ⟨Z.r, s, fun l => Z.V l * c l, fun l => (C l).standardScale, hs, fun l => ?_, fun l l' hl => ?_, ?_,
    fun l => ⟨standardScale_ne_zero, ?_⟩, fun l x y => ?_, fun l => ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Z.V l)ᴴ, Z.iso, Matrix.one_mul, hiso]
  · have h_vv : (Z.V l)ᴴ * Z.V l' = 0 := by
      calc (Z.V l)ᴴ * Z.V l' = (Z.V l)ᴴ * (Z.V l * (Z.V l)ᴴ) * (Z.V l' * (Z.V l')ᴴ) * Z.V l' := by
            simp only [Matrix.mul_assoc]
            rw [Z.iso l', Matrix.mul_one, ← Matrix.mul_assoc (Z.V l)ᴴ, Z.iso, Matrix.one_mul]
        _ = 0 := by
            rw [Z.range, Z.range, Matrix.mul_assoc ((Z.V l)ᴴ), ← leftMat_mul, Z.orth, if_neg hl, map_zero,
              Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Z.V l)ᴴ, h_vv, Matrix.zero_mul,
      Matrix.mul_zero]
  · have e : ∀ l, Z.V l * c l * (Z.V l * c l)ᴴ = A.leftMat (Z.z l) := fun l => by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (c l), hcoiso, Matrix.one_mul, Z.range]
    simp only [e]
    rw [← map_sum, Z.sum, leftMat_u]
  · -- `σ² s = 1`
    have h1 := τ_u_of_standard (A := (C l).standardize) standard_standardize (hk l)
    have h2 : (C l).standardize.τ (C l).standardize.u = ((C l).standardScale : ℂ) ^ 2 * (C l).τ (C l).u :=
      rescale_τ_u _ _
    have h3 : (C l).τ (C l).u = A.τ (Z.z l) := by
      show star ((Z.V l)ᴴ *ᵥ Z.z l) ⬝ᵥ ((Z.V l)ᴴ *ᵥ Z.z l) = _
      rw [corner_τ_eq (Z.central l) (evenBlocks_idem Z l) (Z.sa l) (Z.iso l) (Z.range l), Matrix.mulVec_mulVec,
        Z.range, leftMat_mulVec, evenBlocks_idem]
    have h4 : A.τ (Z.z l) = ((s l : ℂ)) ^ 2 := by
      rw [hτ, ← Z.range, Matrix.trace_mul_comm, Z.iso, Matrix.trace_one, Fintype.card_fin, hk]
      push_cast; ring
    rw [h1, h3, h4] at h2
    have hs0 : (s l : ℂ) ≠ 0 := by exact_mod_cast (hs l).ne'
    have : ((s l : ℂ)) * (((C l).standardScale : ℂ) ^ 2 * (s l : ℂ) - 1) = 0 := by linear_combination -h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hs0
    · exact sub_eq_zero.mp h
  · have hcorner : (Z.V l)ᴴ *ᵥ A.mul x y = (C l).mul ((Z.V l)ᴴ *ᵥ x) ((Z.V l)ᴴ *ᵥ y) := by
      apply corner_inj (Z.central l) (evenBlocks_idem Z l) (Z.sa l) (Z.iso l) (Z.range l)
      rw [corner_mul (Z.central l) (evenBlocks_idem Z l) (Z.sa l) (Z.iso l) (Z.range l), Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Z.range, leftMat_mulVec, leftMat_mulVec, leftMat_mulVec,
        mul_cut_cut (Z.central l) (evenBlocks_idem Z l)]
    have hW : ∀ w, (Z.V l * c l)ᴴ *ᵥ w = (c l)ᴴ *ᵥ ((Z.V l)ᴴ *ᵥ w) := fun w => by
      rw [Matrix.conjTranspose_mul, Matrix.mulVec_mulVec]
    set σc : ℂ := ((C l).standardScale : ℂ) with hσc
    have hσ0 : σc ≠ 0 := Complex.ofReal_ne_zero.mpr standardScale_ne_zero
    set a := (Z.V l)ᴴ *ᵥ x
    set b := (Z.V l)ᴴ *ᵥ y
    have key : (C l).standardize.mul (σc • a) (σc • b) = σc • (C l).mul a b := by
      rw [standardize_mul, smul_mul, mul_smul, smul_smul, smul_smul]
      congr 1
      field_simp
      exact div_self hσ0
    have hX : c l *ᵥ matCoords (toMat ((c l)ᴴ *ᵥ (σc • a))) = σc • a := by
      rw [matCoords_toMat, Matrix.mulVec_mulVec, hcoiso, Matrix.one_mulVec]
    have hY : c l *ᵥ matCoords (toMat ((c l)ᴴ *ᵥ (σc • b))) = σc • b := by
      rw [matCoords_toMat, Matrix.mulVec_mulVec, hcoiso, Matrix.one_mulVec]
    have hm : σc • (C l).mul a b =
        c l *ᵥ matCoords (toMat ((c l)ᴴ *ᵥ (σc • a)) * toMat ((c l)ᴴ *ᵥ (σc • b))) := by
      rw [← key]
      conv_lhs => rw [← hX, ← hY]
      exact hmul l _ _
    have hn : ∀ w, σc • ((Z.V l * c l)ᴴ *ᵥ w) = (c l)ᴴ *ᵥ (σc • ((Z.V l)ᴴ *ᵥ w)) := fun w => by
      rw [hW, Matrix.mulVec_smul]
    show toMat (σc • ((Z.V l * c l)ᴴ *ᵥ A.mul x y)) =
      toMat (σc • ((Z.V l * c l)ᴴ *ᵥ x)) * toMat (σc • ((Z.V l * c l)ᴴ *ᵥ y))
    rw [hn, hn, hn, hcorner, hm, Matrix.mulVec_mulVec, hiso, Matrix.one_mulVec, toMat_matCoords]
  · have hu : (Z.V l)ᴴ *ᵥ A.u = (C l).u := by
      apply corner_inj (Z.central l) (evenBlocks_idem Z l) (Z.sa l) (Z.iso l) (Z.range l)
      show Z.V l *ᵥ ((Z.V l)ᴴ *ᵥ A.u) = Z.V l *ᵥ ((Z.V l)ᴴ *ᵥ Z.z l)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Z.range, leftMat_mulVec, leftMat_mulVec, mul_one',
        evenBlocks_idem]
    rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, hu]
    show toMat ((c l)ᴴ *ᵥ (C l).standardize.u) = 1
    rw [← hunit, Matrix.mulVec_mulVec, hiso, Matrix.one_mulVec, toMat_matCoords]

end SymPlGH.Paper.Section15Steps
