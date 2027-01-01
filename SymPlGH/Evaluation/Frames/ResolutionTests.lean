module

public import SymPlGH.Evaluation.Frames.SlotResolutionExists

/-!
# The resolution of a slot resolution as a compressed product of pair tests (Lemma 13.27)

See Lemma 13.27: in the code coordinates `π_g(δ_u ⊗ δ_v) = [v = u ∘ g]δ_u`, and the product over
all slots is zero for an impossible list and the single projection for the specified permutation otherwise.

For a slot resolution `R` of a full code family, with `ιV = J ι` the coordinates of the regular range in the fused
frame (`J` the sector), the resolution `π_g^* π_g` is the compression by `ιV ⊗ ιV` of the product over the slots `i`
of the physical pair tests between slot `g i` of the first frame and slot `i` of the second
(`SlotResolution.pi_gram_tests`), by `fused_resolution_tests`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition Equiv Finset
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k)

/-- **The resolution of a slot resolution is the compressed product of the pair tests.** -/
theorem SlotResolution.pi_gram_tests (g : SlotPerm (F.slotCount sort)) :
    (F.compPi sort R.ι R.α g)ᴴ * F.compPi sort R.ι R.α g =
      ((F.sectorMat sort * R.ι)ᴴ ⊗ₖ (F.sectorMat sort * R.ι)ᴴ) *
        (letI := F.eqRing ((n + 2) + n)
        ((∏ i, F.eqE ((n + 2) + n) (Fin.castAdd (n + 2) (slotPerm sort g i)) (Fin.natAdd (n + 2) i) :
          F.eqAlg ((n + 2) + n)) : Matrix (Fin (((n + 2) + n) + 2) → F.Pt) (Fin (((n + 2) + n) + 2) → F.Pt) ℂ).submatrix
            (F.dbl n) (F.dbl n)) *
        ((F.sectorMat sort * R.ι) ⊗ₖ (F.sectorMat sort * R.ι)) := by
  set Λ := F.sortProjection sort with hΛ
  set Q := F.fQ n with hQ
  set E := Λ * Q with hE
  set J := F.sectorMat sort with hJ
  set m := F.fusedMul (n + 2) with hm
  set D := F.fD n with hD
  set ρ := F.fρ n (slotPerm sort g) with hρ
  set ιV := J * R.ι with hιV
  have hΛQ : Q * Λ = Λ * Q := F.fusedRegular_sortProjection n sort
  have Qidem : Q * Q = Q := F.fused.regularProjection_idem () n
  have Λidem : Λ * Λ = Λ := F.sortProjection_idem sort
  have hJJ : J * Jᴴ = Λ := F.sectorMat_range sort
  have hJiso : Jᴴ * J = 1 := F.sectorMat_iso sort
  have hrangeR : R.ι * R.ιᴴ = Jᴴ * Q * J := R.range
  have hιiso : ιVᴴ * ιV = 1 := by
    rw [hιV, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJiso, Matrix.one_mul, R.iso]
  have hEι : ιV * ιVᴴ = E := by
    rw [hιV, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R.ι, hrangeR]
    simp only [← Matrix.mul_assoc]
    rw [hJJ, Matrix.mul_assoc, hJJ, Matrix.mul_assoc, hΛQ, ← Matrix.mul_assoc, Λidem]
  have hEιV : E * ιV = ιV := by rw [← hEι, Matrix.mul_assoc, hιiso, Matrix.mul_one]
  have hΛJ : Λ * J = J := by rw [← hJJ, Matrix.mul_assoc, hJiso, Matrix.mul_one]
  have hJι : J * (Jᴴ * ιV) = ιV := by rw [← Matrix.mul_assoc, hJJ, hιV, ← Matrix.mul_assoc, hΛJ]
  have hιeq : R.ι = Jᴴ * ιV := by rw [hιV, ← Matrix.mul_assoc, hJiso, Matrix.one_mul]
  clear_value ιV
  -- the exchange commutes with the regular sector projection
  have comm : ρ * E = E * ρ := by
    have hl : ρ * Λ = Λ * ρ := by
      rw [hΛ, hρ, F.fusedExchange_sortProjection n (slotPerm sort g) sort]
      congr 2
      funext i
      rw [← map_inv, sort_slotPerm sort]
    have hq : ρ * Q = Q * ρ :=
      physicalDistinctTupleProjection_commute F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
        F.fR_natural (slotPerm sort g)
    rw [hE, ← Matrix.mul_assoc, hl, Matrix.mul_assoc, hq, ← Matrix.mul_assoc]
  -- π_g in the fused frame
  have hα : R.α g = ιVᴴ * ρ * ιV := by
    rw [R.α_def, slotExchange, hιeq]
    change (Jᴴ * ιV)ᴴ * (Jᴴ * F.fρ n (slotPerm sort g) * J) * (Jᴴ * ιV) = _
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have hΛι' : ιVᴴ * Λ = ιVᴴ := by
      rw [← conjTranspose_conjTranspose Λ, ← conjTranspose_mul, F.sortProjection_adjoint sort,
        hιV, ← Matrix.mul_assoc, hΛJ]
    have e1 : ιVᴴ * J * Jᴴ = ιVᴴ := by rw [Matrix.mul_assoc, hJJ, hΛι']
    have e2 : ιVᴴ * J * Jᴴ * ρ * J * Jᴴ * ιV = (ιVᴴ * J * Jᴴ) * ρ * (J * (Jᴴ * ιV)) := by
      simp only [Matrix.mul_assoc]
    rw [← hρ]
    simp only [← Matrix.mul_assoc]
    rw [e2, e1, hJι]
  -- the remaining laws of the fused frame
  have Qadj : Qᴴ = Q := F.fused.regularProjection_adjoint () n
  have Λadj : Λᴴ = Λ := F.sortProjection_adjoint sort
  have Eadj : Eᴴ = E := by rw [hE, conjTranspose_mul, Qadj, Λadj, hΛQ]
  have Eidem : E * E = E := by
    rw [hE, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hΛQ, Matrix.mul_assoc, Qidem, ← Matrix.mul_assoc, Λidem]
  have hmD : m = Dᴴ := F.fusedMul_eq_fD n
  have DE : (E ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) * D = D * E := by
    rw [hE, show (Λ * Q) ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) =
      (Λ ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) *
        (Q ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) by
      rw [← mul_kronecker_mul, Matrix.one_mul], Matrix.mul_assoc, F.fD_regular n,
      ← Matrix.mul_assoc, F.fD_sector n sort, Matrix.mul_assoc]
  -- π_g = ιVᴴ m (1 ⊗ ρ) (ιV ⊗ ιV)
  set X := ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ ρ) * (ιV ⊗ₖ ιV) with hX
  have hX' : X = ιV ⊗ₖ (ρ * ιV) := by rw [hX, ← mul_kronecker_mul, Matrix.one_mul]
  clear_value X
  have hpi : F.compPi sort R.ι R.α g = F.compMul sort R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g) := by
    ext i ⟨a, b⟩
    simp only [compPi, of_apply, Matrix.mul_apply, kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
      one_mul, zero_mul, mul_ite, mul_zero]
    symm
    rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
    simp
  have hcomp : F.compPi sort R.ι R.α g = ιVᴴ * m * X := by
    rw [hpi, hιeq, F.compMul_sectorMat sort ιV hJι, hα, cMul, Matrix.mul_assoc (ιVᴴ * F.fusedMul (n + 2)),
      ← mul_kronecker_mul, Matrix.mul_one, hX']
    congr 2
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hEι, ← comm, Matrix.mul_assoc, hEιV]
  have hEX : (E ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) * X = X := by
    rw [hX', ← mul_kronecker_mul, Matrix.one_mul, hEιV]
  have hDED : D * E * Dᴴ = (E ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) * (D * Dᴴ) *
      (E ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) := by
    have h1 : D * E * Dᴴ = (D * E) * (D * E)ᴴ := by
      rw [conjTranspose_mul, Eadj, ← Matrix.mul_assoc (D * E) E, Matrix.mul_assoc D E E, Eidem]
    rw [h1, ← DE, conjTranspose_mul, conjTranspose_kronecker, Eadj, conjTranspose_one]
    simp only [Matrix.mul_assoc]
  have hXE : Xᴴ * (E ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) = Xᴴ := by
    have h := congrArg conjTranspose hEX
    rwa [conjTranspose_mul, conjTranspose_kronecker, Eadj, conjTranspose_one] at h
  have e3 : (ιVᴴ * m * X)ᴴ * (ιVᴴ * m * X) = Xᴴ * (D * E * Dᴴ) * X := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hmD, conjTranspose_conjTranspose,
      ← hEι]
    simp only [Matrix.mul_assoc]
  rw [hcomp]
  rw [e3, hDED]
  have e4 : Xᴴ * ((E ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) * (D * Dᴴ) *
      (E ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ))) * X = Xᴴ * (D * Dᴴ) * X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hXE, Matrix.mul_assoc _ _ X, hEX]
  rw [e4, hX, conjTranspose_mul]
  simp only [conjTranspose_kronecker, conjTranspose_one]
  rw [hρ, F.fusedExchange_adjoint, ← F.fused_resolution_tests (slotPerm sort g)]
  simp only [Matrix.mul_assoc]
  rfl

end SymPlGH.Evaluation.Frames.CodeFamily
