module

public import SymPlGH.Core.DoubleHadamardBalancedStar

/-!
# The paired-star charged block

The two stars share a column in the distinguished class.
Summing over that column removes its Hadamard factor.
The phases at the two fixed ends cancel in the resulting
Gram matrix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {D L : Type*} [Fintype D] [Fintype L] [DecidableEq D] [DecidableEq L]

/-- Insert one overlap column into each fine-class summand. -/
private def classOverlapEmbedding (v : L → Matrix D Unit ℂ) : Matrix (D × L) L ℂ :=
  Matrix.of fun x l => if x.2 = l then v l x.1 () else 0

omit [Fintype D] [DecidableEq D] in
private theorem classOverlapEmbedding_gram (v : L → Matrix D Unit ℂ) :
    classOverlapEmbedding v * (classOverlapEmbedding v)ᴴ =
      Matrix.blockDiagonal fun l => v l * (v l)ᴴ := by
  ext ⟨x, l⟩ ⟨y, k⟩
  rw [Matrix.mul_apply, Matrix.blockDiagonal_apply']
  by_cases same : l = k
  · subst k
    rw [ite_eq_left rfl, Matrix.mul_apply (M := v l)]
    simp [classOverlapEmbedding, Matrix.conjTranspose_apply, ite_mul]
  · rw [ite_eq_right same]
    apply Finset.sum_eq_zero
    intro b _
    by_cases sameL : l = b
    · subst b
      simp [classOverlapEmbedding, Matrix.conjTranspose_apply, Ne.symm same]
    · simp [classOverlapEmbedding, Matrix.conjTranspose_apply, sameL]

/-- The normalized value of the pair of signed stars is the
right-carrier charged block. It is independent of the two
representatives in the fixed outer classes. -/
theorem balancedStarClassMatrix_gram_eq_chargedBlock
    (K : L → Matrix D D ℂ) (A : D → Matrix L L ℂ)
    (hadamard : ∀ j, (A j).IsHadamard) (o : D) (dephase : ∀ l x, K l x o = 1)
    (i j : D × L) :
    let B := balancedStarClassMatrix (doubleHadamardTable K A) o i j
    B * Bᴴ = doubleHadamardChargedBlock K A i.1 j.1 := by
  let t := (Fintype.card L : ℂ)
  let s := hadamardClassScale L
  let V := balancedStarClassFeature K A i j
  let F := doubleHadamardColumnChart A
  let w := fun l => hadamardCodeOverlap (K l) i.1 j.1
  let W := classOverlapEmbedding w
  let phase := balancedStarClassPhase A i j
  let T := Matrix.diagonal phase
  have live : t ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i.2⟩).ne'
  have phaseUnit (l : L) : phase l * star (phase l) = 1 := by
    apply Unitary.mul_star_self_of_mem
    exact mul_mem ((hadamard i.1).apply_mem l i.2)
      (Unitary.star_mem ((hadamard j.1).apply_mem l j.2))
  have unit : T * Tᴴ = 1 := by
    change Matrix.diagonal phase * (Matrix.diagonal phase)ᴴ = _
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    change Matrix.diagonal (fun l => phase l * star (phase l)) = _
    rw [show (fun l => phase l * star (phase l)) = (1 : L → ℂ) from funext phaseUnit,
      Matrix.diagonal_one']
  have chartRead : Fᴴ * W * T = s • V := by
    ext ⟨x, z⟩ l
    change ((Fᴴ * W) * Matrix.diagonal phase) (x, z) l = _
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Fintype.sum_prod_type]
    have read (a : D) (b : L) :
        Fᴴ (x, z) (a, b) * W (a, b) l =
          if a = x ∧ b = l then s * star (A x l z) * w l x () else 0 := by
      rw [Matrix.conjTranspose_apply]
      by_cases ax : a = x <;> by_cases bl : b = l
      · subst a
        subst b
        simp [F, doubleHadamardColumnChart, W, classOverlapEmbedding, s, hadamardClassScale_adjoint,
          star_mul, mul_comm]
      · simp [W, classOverlapEmbedding, bl]
      · simp [F, doubleHadamardColumnChart, ax]
      · simp [W, classOverlapEmbedding, bl]
    have onlyB (a : D) :
        (∑ b : L, if a = x ∧ b = l then s * star (A x l z) * w l x () else 0) =
          if a = x then s * star (A x l z) * w l x () else 0 := by
      by_cases ax : a = x <;> simp [ax]
    simp_rw [read, onlyB]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change (s * star (A x l z) * w l x ()) * phase l = s * (w l x () * phase l * star (A x l z))
    ring
  have chartGram : (s • V) * (s • V)ᴴ = doubleHadamardChargedBlock K A i.1 j.1 := by
    rw [← chartRead]
    change (Fᴴ * W * T) * (Fᴴ * W * T)ᴴ =
      Fᴴ * (Matrix.blockDiagonal fun l => w l * (w l)ᴴ) * F
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← classOverlapEmbedding_gram]
    calc
      _ = Fᴴ * W * (T * Tᴴ) * Wᴴ * F := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [unit, Matrix.mul_one]; simp only [W, Matrix.mul_assoc]
  dsimp only
  rw [balancedStarClassMatrix_doubleHadamard K A o dephase]
  change (t⁻¹ • (V * A o)) * (t⁻¹ • (V * A o))ᴴ = _
  rw [← chartGram, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, star_inv₀, star_natCast,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    hadamardClassScale_adjoint, smul_smul, smul_smul, hadamardClassScale_mul_self]
  have product : (V * A o) * (V * A o)ᴴ = t • (V * Vᴴ) := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = V * (A o * (A o)ᴴ) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [(hadamard o).mul_conjTranspose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [product]
  change (t⁻¹ * t⁻¹) • (t • (V * Vᴴ)) = t⁻¹ • (V * Vᴴ)
  rw [smul_smul, mul_assoc, inv_mul_cancel₀ live, mul_one]

end SymPlGH.CopyPartition
