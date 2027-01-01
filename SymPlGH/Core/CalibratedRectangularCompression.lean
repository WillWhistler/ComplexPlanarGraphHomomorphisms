module

public import SymPlGH.Core.UniformKrausColumnNorms
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Square-source compression on two occupied charts

Both Gram projections are read in their original charts. The
compressed source is unitary after calibration by the common
nonzero Gram value.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open scoped Matrix Classical ComplexOrder

variable {L R A B : Type*} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
private theorem factor_fixed_of_leftGram (E : Matrix L R ℂ) (P : Matrix L L ℂ)
    (projection : P*P=P) (value : ℂ) (gram : E*Eᴴ=value • P) : P*E=E := by
  have zero : (1-P)*(E*Eᴴ)=0 := by
    rw [gram,Matrix.mul_smul,Matrix.sub_mul,Matrix.one_mul,projection,sub_self,smul_zero]
  have fixed := (Matrix.mul_self_mul_conjTranspose_eq_zero E (1-P)).mp zero
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at fixed
  exact fixed.symm

/-- Calibrated left and right Grams give a unitary between the
original occupied coordinates with their common scale. -/
theorem calibrated_rectangular_compression [Nonempty B]
    (E : Matrix L R ℂ) (J : Matrix L A ℂ) (K : Matrix R B ℂ)
    (jIso : Jᴴ*J=1) (kIso : Kᴴ*K=1) (a b : ℕ) (bPos : 0 < b)
    (row : E*Eᴴ = (a : ℂ) • (J*Jᴴ)) (col : Eᴴ*E = (b : ℂ) • (K*Kᴴ)) :
    a = b ∧
    let root : ℂ := (Real.sqrt (b : ℝ) : ℂ)
    let T := root⁻¹ • (Jᴴ*E*K)
    Tᴴ*T=1 ∧ T*Tᴴ=1 ∧ E = root • (J*T*Kᴴ) := by
  have jProj : (J*Jᴴ)*(J*Jᴴ) = J*Jᴴ := by
    rw [Matrix.mul_assoc J Jᴴ,← Matrix.mul_assoc Jᴴ J,jIso,Matrix.one_mul]
  have kProj : (K*Kᴴ)*(K*Kᴴ) = K*Kᴴ := by
    rw [Matrix.mul_assoc K Kᴴ,← Matrix.mul_assoc Kᴴ K,kIso,Matrix.one_mul]
  have left : (J*Jᴴ)*E=E := factor_fixed_of_leftGram E _ jProj a row
  have right : E*(K*Kᴴ)=E := by
    have reflected : Eᴴ*(Eᴴ)ᴴ = (b : ℂ) • (K*Kᴴ) := by
      rw [Matrix.conjTranspose_conjTranspose,col]
    have h := congrArg Matrix.conjTranspose (factor_fixed_of_leftGram Eᴴ _ kProj b reflected)
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using h
  let M := Jᴴ*E*K
  have mCol : Mᴴ*M = (b : ℂ) • (1 : Matrix B B ℂ) := by
    calc
      _ = Kᴴ * (Eᴴ * ((J*Jᴴ)*E)) * K := by
        simp only [M,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      _ = _ := by
        rw [left,col,Matrix.mul_smul,Matrix.smul_mul]
        simp only [← Matrix.mul_assoc,kIso,Matrix.one_mul]
  have mRow : M*Mᴴ = (a : ℂ) • (1 : Matrix A A ℂ) := by
    calc
      _ = Jᴴ * ((E*(K*Kᴴ))*Eᴴ) * J := by
        simp only [M,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      _ = _ := by
        rw [right,row,Matrix.mul_smul,Matrix.smul_mul]
        simp only [← Matrix.mul_assoc,jIso,Matrix.one_mul]
  have live : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr bPos.ne'
  have levels : (b : ℂ) = (a : ℂ) := by
    have diag : Mᴴ*M = Matrix.diagonal (fun _ : B => (b : ℂ)) := by
      rw [mCol]
      ext x y
      by_cases same : x = y <;> simp [Matrix.smul_apply,same]
    have projection : IsIdempotentElem (1 : Matrix A A ℂ) := by simp [IsIdempotentElem]
    exact SymPlGH.diagonalColumnGram_eq_of_rangeProjection M _ diag 1 projection _ mRow
      (Classical.choice ‹Nonempty B›) live
  have width : a=b := Nat.cast_injective (R := ℂ) levels.symm
  let root : ℂ := (Real.sqrt (b : ℝ) : ℂ)
  have real : star root = root := Complex.conj_ofReal _
  have square : root^2 = (b : ℂ) := by
    change ((Real.sqrt (b : ℝ) : ℂ)^2) = _
    rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  have rootLive : root ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast bPos)).ne'
  have calibration : root⁻¹ * root⁻¹ * (b : ℂ) = 1 := by
    rw [← pow_two,inv_pow,square,inv_mul_cancel₀ live]
  refine ⟨width,?_,?_,?_⟩
  · change (root⁻¹ • M)ᴴ * (root⁻¹ • M) = 1
    rw [Matrix.conjTranspose_smul,star_inv₀,real,Matrix.smul_mul,Matrix.mul_smul,mCol,smul_smul,smul_smul,
      calibration,one_smul]
  · change (root⁻¹ • M) * (root⁻¹ • M)ᴴ = 1
    rw [Matrix.conjTranspose_smul,star_inv₀,real,Matrix.smul_mul,Matrix.mul_smul,mRow,width,smul_smul,smul_smul,
      calibration,one_smul]
  · change E = root • (J*(root⁻¹ • M)*Kᴴ)
    rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_inv_cancel₀ rootLive,one_smul]
    calc
      E = (J*Jᴴ)*E*(K*Kᴴ) := by rw [left,right]
      _ = _ := by simp only [M,Matrix.mul_assoc]

end SymPlGH.Core
