module

public import SymPlGH.Evaluation.Odd.Record.FineCutCentreColumnFlat
public import SymPlGH.Evaluation.Odd.Structure.RangeCentreClosed
public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsCentreFacts
public import SymPlGH.Evaluation.Odd.Fine.FrobeniusCompress
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutCentre

/-!
# The centre projection of a vacuum on the grade `0` of a host, read flat (Lemma 15.17)

See Lemma 15.17.

For a range vacuum `B` on the grade `0` of a host `Hs` of the balanced word category, with the product
`k (Π_0 ⊗ Π_0) m Π_0` and the unit `k′ η`, the flat centre projection `Z_f = mat Z` is self-adjoint
(`flatZ_herm`), idempotent (`flatZ_idem`), supported on the grade `0` (`flatZ_proj`, `proj_flatZ`), fixes the unit
(`flatZ_unit`) and its fixed vectors are closed under the product (`flatZ_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Symmetric
  SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (Hs : GradedHost (BalObj.monoidalDagger A) Γ) (B : RangeCentre (BalObj.monoidalDagger A) Hs.H)

/-- The flat centre projection of a range vacuum on a host. -/
abbrev flatZ : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ :=
  mat (BalObj.hom (sepMorW (BalObj.monoidalDagger A) B.mul B.unit B.self))

theorem flatZ_herm : (flatZ Hs B)ᴴ = flatZ Hs B :=
  congrArg (fun f => mat (BalObj.hom f)) B.centre_adjoint

theorem flatZ_idem : flatZ Hs B * flatZ Hs B = flatZ Hs B :=
  congrArg (fun f => mat (BalObj.hom f)) (RangePassage.sepMorW_idem B.toRangePassage)

variable {Hs B}

theorem flatZ_proj (he : B.e = Hs.proj 0) : flatZ Hs B * hostFlatProj Hs 0 = flatZ Hs B := by
  have h := congrArg (fun f => mat (BalObj.hom f)) B.toRangePassage.proj_sepMorW
  rw [he] at h
  exact h

theorem proj_flatZ (he : B.e = Hs.proj 0) : hostFlatProj Hs 0 * flatZ Hs B = flatZ Hs B := by
  have e := congrArg conjTranspose (flatZ_proj he)
  rwa [conjTranspose_mul, flatZ_herm, hostFlatProj_herm] at e

theorem flatZ_unit {k' : ℂ} (hk' : k' ≠ 0) (hu : B.unit = k' • Hs.unit) :
    flatZ Hs B * hostFlatUnit Hs = hostFlatUnit Hs := by
  have h : mat (BalObj.hom (sepMorW (BalObj.monoidalDagger A) B.mul B.unit B.self)) * mat (BalObj.hom B.unit) =
      mat (BalObj.hom B.unit) := congrArg (fun f => mat (BalObj.hom f)) B.unit_sepMorW
  have hu' : mat (BalObj.hom B.unit) = k' • mat (BalObj.hom Hs.unit) := by
    rw [hu]; rfl
  rw [hu', Matrix.mul_smul] at h
  have h2 := congrArg (fun M => k'⁻¹ • (M * refOne F)) h
  simp only [Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hk', one_smul] at h2
  unfold hostFlatUnit
  rw [← Matrix.mul_assoc]
  exact h2

/-- **The fixed vectors of the flat centre projection are closed under the product** (Lemma 15.17). -/
theorem flatZ_mul (he : B.e = Hs.proj 0) {k : ℂ} (hk : k ≠ 0) (hm : B.mul = k • ((B.e ⊗ₘ B.e) ≫ Hs.mul ≫ B.e))
    (a b : Matrix Hs.H.bo.bim.ι Unit ℂ) (ha : flatZ Hs B * a = a) (hb : flatZ Hs B * b = b) :
    flatZ Hs B * (frobeniusLeftAction (hostFlatMul Hs) a * b) = frobeniusLeftAction (hostFlatMul Hs) a * b := by
  have hfix0 : ∀ x : Matrix Hs.H.bo.bim.ι Unit ℂ, flatZ Hs B * x = x → hostFlatProj Hs 0 * x = x := fun x hx => by
    rw [← hx, ← Matrix.mul_assoc, proj_flatZ he]
  have e : flatZ Hs B * mat (BalObj.hom B.mul) * mat (BalObj.hom
      (sepMorW (BalObj.monoidalDagger A) B.mul B.unit B.self ⊗ₘ
          sepMorW (BalObj.monoidalDagger A) B.mul B.unit B.self)) =
      mat (BalObj.hom B.mul) * mat (BalObj.hom
        (sepMorW (BalObj.monoidalDagger A) B.mul B.unit B.self ⊗ₘ
          sepMorW (BalObj.monoidalDagger A) B.mul B.unit B.self)) :=
    congrArg (fun f => mat (BalObj.hom f)) B.toRangePassage.tensor_sepMorW_mul
  have hkZ : (Eb Hs.H.bo Hs.H.bo)ᴴ * (flatZ Hs B ⊗ₖ flatZ Hs B) = mat (BalObj.hom
      (sepMorW (BalObj.monoidalDagger A) B.mul B.unit B.self ⊗ₘ
          sepMorW (BalObj.monoidalDagger A) B.mul B.unit B.self)) *
      (Eb Hs.H.bo Hs.H.bo)ᴴ :=
    Eb_adj_kron (BalObj.hom (sepMorW (BalObj.monoidalDagger A) B.mul B.unit B.self))
      (BalObj.hom (sepMorW (BalObj.monoidalDagger A) B.mul B.unit B.self))
  have hBm : mat (BalObj.hom B.mul) = mat (BalObj.hom (k • ((Hs.proj 0 ⊗ₘ Hs.proj 0) ≫ Hs.mul ≫ Hs.proj 0))) := by
    rw [hm, he]
  have hmul : mat (BalObj.hom B.mul) * (Eb Hs.H.bo Hs.H.bo)ᴴ =
      k • (hostFlatProj Hs 0 * hostFlatMul Hs * (hostFlatProj Hs 0 ⊗ₖ hostFlatProj Hs 0)) := by
    have h1 : mat (BalObj.hom (k • ((Hs.proj 0 ⊗ₘ Hs.proj 0) ≫ Hs.mul ≫ Hs.proj 0))) =
        k • (hostFlatProj Hs 0 * mat (BalObj.hom Hs.mul) * mat (BalObj.hom (Hs.proj 0) ⊗ₘ BalObj.hom (Hs.proj 0))) :=
      rfl
    have h2 := Eb_adj_kron (BalObj.hom (Hs.proj 0)) (BalObj.hom (Hs.proj 0))
    rw [hBm, h1, Matrix.smul_mul, Matrix.mul_assoc _ _ (Eb Hs.H.bo Hs.H.bo)ᴴ, ← h2]
    unfold hostFlatMul hostFlatProj
    simp only [Matrix.mul_assoc]
  -- Z μ (Z ⊗ Z) = μ (Z ⊗ Z)
  have h3 : flatZ Hs B * (mat (BalObj.hom B.mul) * (Eb Hs.H.bo Hs.H.bo)ᴴ) * (flatZ Hs B ⊗ₖ flatZ Hs B) =
      mat (BalObj.hom B.mul) * (Eb Hs.H.bo Hs.H.bo)ᴴ * (flatZ Hs B ⊗ₖ flatZ Hs B) := by
    simp only [Matrix.mul_assoc]
    rw [hkZ, ← Matrix.mul_assoc (mat (BalObj.hom B.mul)), ← Matrix.mul_assoc (flatZ Hs B),
      ← Matrix.mul_assoc (flatZ Hs B), e]
  rw [hmul] at h3
  have hins : ∀ (Q : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ), Q * a = a → ∀ x : Matrix Hs.H.bo.bim.ι Unit ℂ,
      (Q ⊗ₖ Q) * (insertLeftUnit a * x) = insertLeftUnit a * (Q * x) := fun Q hQ x => by
    rw [← Matrix.mul_assoc, kron_insertLeftUnit, hQ, Matrix.mul_assoc]
  have h4 := congrArg (fun M => M * (insertLeftUnit a * b)) h3
  simp only [Matrix.mul_assoc] at h4
  rw [hins _ ha, hb] at h4
  -- μ (insertLeftUnit a b) = k L_a b
  have hμ : k • (hostFlatProj Hs 0 * (hostFlatMul Hs * ((hostFlatProj Hs 0 ⊗ₖ hostFlatProj Hs 0) *
      (insertLeftUnit a * b)))) = k • (frobeniusLeftAction (hostFlatMul Hs) a * b) := by
    have hfus := hostFlat_fusion Hs 0 0
    rw [add_zero] at hfus
    have e2 : hostFlatProj Hs 0 * (hostFlatMul Hs * ((hostFlatProj Hs 0 ⊗ₖ hostFlatProj Hs 0) *
        (insertLeftUnit a * b))) = hostFlatMul Hs * ((hostFlatProj Hs 0 ⊗ₖ hostFlatProj Hs 0) *
        (insertLeftUnit a * b)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hfus, Matrix.mul_assoc]
    rw [e2, hins _ (hfix0 a ha), hfix0 b hb]
    unfold frobeniusLeftAction
    rw [Matrix.mul_assoc]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc] at h4 hμ
  rw [hμ] at h4
  have h5 : k • (flatZ Hs B * (frobeniusLeftAction (hostFlatMul Hs) a * b)) =
      k • (frobeniusLeftAction (hostFlatMul Hs) a * b) := by
    rw [← h4, ← Matrix.mul_smul, ← hμ]
    simp only [Matrix.mul_smul]
  exact smul_right_injective _ hk h5

end SymPlGH.Evaluation.Odd.Fine
