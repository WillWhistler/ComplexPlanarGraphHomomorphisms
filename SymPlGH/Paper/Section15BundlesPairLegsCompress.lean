module

public import SymPlGH.Paper.Section15StepsBundlesCrossCompress

/-!
# Section 15.11, Lemma 15.57: the passage of a lift through `𝒩 ⊗ T`, compressed by the free insertions

Let `R` be a passage of a bimodule `X` (actions `l`, `r`) through `𝒩 ⊗ T` with initial projection the balance of `r`
with the left action on `𝒩 ⊗ T` and final projection the balance of the right action with `l`, read on the free module
as `R̲` (`R (ι ⊗ 𝟙) = freeLA (1 ⊗ ι) R̲`). For a map `D` into `𝒩 ⊗ T` written in the free right module,
`D = ∑_b r_{𝒩⊗T}(d_b) (𝟙 ⊗ G_b)`, the passage compressed by `ι ⊗ D` and `D ⊗ ι` is

  `(D ⊗ ι)^* R (ι ⊗ D) = (∑_b G_b ⊗ l(d_b) ι)^* (∑_b (1 ⊗ r(d_b) ι) R̲ (1 ⊗ G_b))`

(`passage_compress_free`): the two sides of `R (ι ⊗ D)` and `(R R^*)(D ⊗ ι)` in the free module (proof of
Lemma 15.57, as in `cross_compress_free`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]
  {U Lx Lz : Type} [Fintype U] [DecidableEq U] [Fintype Lx] [DecidableEq Lx] [Fintype Lz] [DecidableEq Lz]

/-- **The passage of a lift through `𝒩 ⊗ T`, compressed by the free insertions** (Lemma 15.57). -/
theorem passage_compress_free (P : F.Carrier Y)
    {l r : (F.Tup sort → ℂ) → Matrix U U ℂ} (hr : IsRightActionOf sort r) (hl : IsLeftActionOf sort l)
    (hcomm : ∀ η η', l η * r η' = r η' * l η)
    (Rm : Matrix ((F.Tup sort × Y) × U) (U × (F.Tup sort × Y)) ℂ)
    (hRR : Rmᴴ * Rm = balanceWith sort r (adjLeft (Y := Y) F sort))
    (hRR' : Rm * Rmᴴ = balanceWith sort (adjRight F sort P) l)
    (hRr : ∀ η, Rm * ((1 : Matrix U U ℂ) ⊗ₖ adjRight F sort P η) =
      ((1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) ⊗ₖ r η) * Rm)
    (ins : Matrix U Lx ℂ) (Rb : Matrix (Y × Lx) (Lx × Y) ℂ)
    (hkey : Rm * (ins ⊗ₖ unitIns (F := F) sort Y) =
      freeLA sort Y P l * ((1 : Matrix Y Y ℂ) ⊗ₖ ins) * Rb)
    {ι : Type} [Fintype ι] (dd : ι → F.Tup sort → ℂ) (G : ι → Matrix Y Lz ℂ)
    (Dm : Matrix (F.Tup sort × Y) Lz ℂ)
    (hw : Dm = ∑ b, adjRight F sort P (dd b) * unitIns (F := F) sort Y * G b) :
    (Dm ⊗ₖ ins)ᴴ * Rm * (ins ⊗ₖ Dm) =
      (∑ b, (G b ⊗ₖ (l (dd b) * ins)))ᴴ *
        ∑ b, ((1 : Matrix Y Y ℂ) ⊗ₖ (r (dd b) * ins)) * Rb * ((1 : Matrix Lx Lx ℂ) ⊗ₖ G b) := by
  have hlA : IsLeftActionOf sort (adjLeft (Y := Y) F sort) := isLeftActionOf_adjLeft
  have hrA : IsRightActionOf sort (adjRight F sort P) := isRightActionOf_adjRight (sort := sort) P
  have hBh : (balanceWith sort (adjRight F sort P) l)ᴴ = balanceWith sort (adjRight F sort P) l := by
    rw [← hRR', conjTranspose_mul, conjTranspose_conjTranspose]
  have h3 : Rm * (ins ⊗ₖ Dm) = freeLA sort Y P l *
      ∑ b, ((1 : Matrix Y Y ℂ) ⊗ₖ (r (dd b) * ins)) * Rb * ((1 : Matrix Lx Lx ℂ) ⊗ₖ G b) := by
    rw [hw, ← const_kron_sum, Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : ins ⊗ₖ (adjRight F sort P (dd b) * unitIns (F := F) sort Y * G b) =
        ((1 : Matrix U U ℂ) ⊗ₖ adjRight F sort P (dd b)) * (ins ⊗ₖ unitIns (F := F) sort Y) *
          ((1 : Matrix Lx Lx ℂ) ⊗ₖ G b) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have eF : ((1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) ⊗ₖ r (dd b)) * freeLA sort Y P l =
        freeLA sort Y P l * ((1 : Matrix Y Y ℂ) ⊗ₖ r (dd b)) := by
      unfold freeLA
      rw [← Matrix.mul_assoc, balanceWith_commute_right (fun η => (hcomm η (dd b)).symm), Matrix.mul_assoc,
        Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_one]
    rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRr, Matrix.mul_assoc _ Rm, hkey, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, eF]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((1 : Matrix Y Y ℂ) ⊗ₖ r (dd b)), ← mul_kronecker_mul, Matrix.one_mul]
  have h4 : (Rm * Rmᴴ) * (Dm ⊗ₖ ins) = freeLA sort Y P l * ∑ b, (G b ⊗ₖ (l (dd b) * ins)) := by
    rw [hRR', hw, ← sum_kron_const, Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : (adjRight F sort P (dd b) * unitIns (F := F) sort Y * G b) ⊗ₖ ins =
        (adjRight F sort P (dd b) ⊗ₖ (1 : Matrix U U ℂ)) * (unitIns (F := F) sort Y ⊗ₖ (1 : Matrix U U ℂ)) *
          (G b ⊗ₖ ins) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, balanceWith_balance hrA hl (dd b),
      Matrix.mul_assoc _ (_ ⊗ₖ l (dd b)),
      show ((1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) ⊗ₖ l (dd b)) *
          (unitIns (F := F) sort Y ⊗ₖ (1 : Matrix U U ℂ)) =
        (unitIns (F := F) sort Y ⊗ₖ (1 : Matrix U U ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ l (dd b)) by
          rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_one]]
    unfold freeLA
    simp only [Matrix.mul_assoc]
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have hsrc : Rm * (Rmᴴ * Rm) = Rm := by
    rw [hRR]
    refine mul_gram_eq_self Rm _ hRR (balanceWith_idem hr hlA) ?_
    rw [← hRR, conjTranspose_mul, conjTranspose_conjTranspose]
  have hF := freeLA_iso sort Y P hl hBh
  have hH : (Rm * Rmᴴ)ᴴ = Rm * Rmᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  calc (Dm ⊗ₖ ins)ᴴ * Rm * (ins ⊗ₖ Dm) = (Dm ⊗ₖ ins)ᴴ * (Rm * (Rmᴴ * Rm)) * (ins ⊗ₖ Dm) := by rw [hsrc]
    _ = ((Rm * Rmᴴ) * (Dm ⊗ₖ ins))ᴴ * (Rm * (ins ⊗ₖ Dm)) := by
        rw [conjTranspose_mul, hH]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h4, h3, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (freeLA sort Y P l)ᴴ, hF, Matrix.one_mul]

end SymPlGH.Paper.Section15Steps
