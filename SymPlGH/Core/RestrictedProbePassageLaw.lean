module

public import SymPlGH.Core.ProbeHalfBraidRangeChart

/-!
# Naturality and units on a restricted host

A probe map has the same coefficient identities after
compression. Successive passages compress to successive
restrictions when the intermediate blocks preserve the host.
The uniform probe unit and a supported transparent host point
also survive.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical Kronecker

variable {P Q X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- Naturality of a rectangular map on the probe transports
through the same host chart at both ends. -/
theorem MatrixPassNatural.restrictProbe [Fintype P] [Fintype Q] [DecidableEq X]
    {R : Matrix (X×P) (P×X) ℂ} {S : Matrix (X×Q) (Q×X) ℂ}
    {M : Matrix Q P ℂ} (h : MatrixPassNatural R S M) (J : Matrix X Y ℂ) :
    MatrixPassNatural (restrictProbePassage J R) (restrictProbePassage J S) M := by
  rw [matrixPassNatural_iff_block] at h ⊢
  intro a b
  have read := congrArg (fun K => Jᴴ*K*J) (h a b)
  simpa only [restrictProbePassage_block,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul] using read

omit [DecidableEq Y] in
/-- Compression of a product passage equals the successive
compression when the first passage in time preserves the host. -/
theorem restrictProbePassage_successive
    (J : Matrix X Y ℂ) (R : Matrix (X×P) (P×X) ℂ) (S : Matrix (X×Q) (Q×X) ℂ)
    (s : ∀ a b, passageBlock S a b * J = J * passageBlock (restrictProbePassage J S) a b) :
    restrictProbePassage J (successiveCablePassage R S) =
      successiveCablePassage (restrictProbePassage J R) (restrictProbePassage J S) := by
  ext ⟨y,a,b⟩ ⟨⟨c,d⟩,z⟩
  change (Jᴴ * (passageBlock R a c * passageBlock S b d) * J) y z =
    ((Jᴴ * passageBlock R a c * J) * passageBlock (restrictProbePassage J S) b d) y z
  rw [Matrix.mul_assoc Jᴴ,Matrix.mul_assoc Jᴴ,Matrix.mul_assoc (passageBlock R a c),s,
    ← Matrix.mul_assoc (passageBlock R a c),← Matrix.mul_assoc Jᴴ]

/-- The COPY product of a probe stays natural after passage to the
common host. The probe multiplication itself is unchanged. -/
theorem MatrixPassNatural.restrict_probe_product [Fintype P] [DecidableEq X]
    {R : Matrix (X×P) (P×X) ℂ} {μ : Matrix P (P×P) ℂ}
    (natural : MatrixPassNatural (successiveCablePassage R R) R μ)
    (J : Matrix X Y ℂ) (iso : Jᴴ*J = 1)
    (keeps : ∀ a b (v : Y → ℂ), ∃ w : Y → ℂ, passageBlock R a b *ᵥ (J *ᵥ v) = J *ᵥ w) :
    MatrixPassNatural (successiveCablePassage (restrictProbePassage J R) (restrictProbePassage J R))
      (restrictProbePassage J R) μ := by
  have read := natural.restrictProbe J
  rwa [restrictProbePassage_successive J R R (restrictProbePassage_block_slide J iso R keeps)] at read

omit [Fintype Y] in
/-- The probe unit is fixed on the whole restricted host. -/
theorem restrictProbePassage_probeUnit [Fintype P] [DecidableEq X]
    (J : Matrix X Y ℂ) (iso : Jᴴ*J = 1)
    (R : Matrix (X×P) (P×X) ℂ) (unit : ∀ a, ∑ b, passageBlock R a b = 1) (a : P) :
    (∑ b, passageBlock (restrictProbePassage J R) a b) = 1 := by
  simp only [restrictProbePassage_block,← Matrix.sum_mul,← Matrix.mul_sum,unit,Matrix.mul_one,iso]

/-- A transparent host point passes on the restricted space
when the original point belongs to the chart. -/
theorem restrictProbePassage_transparent [DecidableEq P]
    (J : Matrix X Y ℂ) (iso : Jᴴ*J = 1)
    (R : Matrix (X×P) (P×X) ℂ) (v : Y → ℂ)
    (transparent : ∀ a b, passageBlock R a b *ᵥ (J *ᵥ v) = if a = b then J *ᵥ v else 0) (a b : P) :
    passageBlock (restrictProbePassage J R) a b *ᵥ v = if a = b then v else 0 := by
  rw [restrictProbePassage_block,Matrix.mul_assoc,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,transparent]
  by_cases h : a = b
  · rw [ite_eq_left h,ite_eq_left h,Matrix.mulVec_mulVec,iso,Matrix.one_mulVec]
  · rw [ite_eq_right h,ite_eq_right h,Matrix.mulVec_zero]

end SymPlGH.CopyPartition
