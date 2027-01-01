module

public import SymPlGH.Paper.Section15Lemma1572AdjoinedProjectionRealisable
public import SymPlGH.Paper.Section15Lemma1570Printed
public import SymPlGH.Paper.Section15StepsLiftsShores
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBank
public import SymPlGH.Evaluation.Odd.TypedRules
public import SymPlGH.Evaluation.Ordinary.ProbeOddRange
public import SymPlGH.Evaluation.Frames.Projections

/-!
# The principle (PF) at the algebra of numberings of the family of (5c)

A map `A` of `𝒩` to itself is realisable when it is zero or a realisable map of `𝒩` (`NumberingRealisable`,
Lemma 13.restriction): `ι A ιᴴ = p F` for a realisable map `F` of the full lists commuting with `p = ι ιᴴ` and with
the two actions of the list algebra. These maps are closed under composition and scalar multiples, and a positive
semidefinite one is a nonnegative multiple of an orthogonal projection (Lemma 13.1 at finite type): the powers of `F`
are members at the isometric chart of the frame word, so they lie on finitely many rays, and so do the powers of
`A = ιᴴ F ι`.

* `principle_of_isometry`: (PF) for a map whose extension by an isometry is a member up to a nonzero scalar;
* `principle_of_restriction`: (PF) for the restriction of a member commuting with the restriction;
* `printedFamily_realisableEndos`: the realisable maps of `𝒩` at the family of (5c) (Lemma 15.70, Lemma 15.72(iv));
* `printedFamily_realisableEndos_principle`: their principle (PF).

Paper: Section 15, (PF); Lemma 13.1; Lemmas 15.67, 15.70, 15.72.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Codes.FrameChain SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Fine Word
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Isometry

variable {l r a : ℕ} {Pr : Presentation l r} (Rp : ResiduePalette Pr) {H : Type} [Fintype H] [DecidableEq H]
  {k : ℕ} {u : Fin a → Bool} {p : Fin a → Rp.PortCurrent} {W : Matrix (Fin a → Fin l ⊕ Fin r) H ℂ}

/-- **(PF) through an isometry** (Lemma 13.1): at finite type at the boundary, if `ι A ιᴴ` is a member at an isometric
chart up to a nonzero scalar, for an isometry `ι`, then a positive semidefinite `A` is a nonnegative multiple of an
orthogonal projection. -/
theorem principle_of_isometry (hW : Wᴴ * W = 1)
    (finite : (ResidueBoundaryGadget.rays Rp (operatorContour u u)).Finite) {ι : Matrix H (Fin k) ℂ}
    (hι : ιᴴ * ι = 1) {A : Matrix (Fin k) (Fin k) ℂ} {c : ℂ} (hc : c ≠ 0)
    (hA : c • (ι * A * ιᴴ) ∈ Rp.currentCodeMapBank u u p p W W) (psd : A.PosSemidef) :
    ∃ (l : ℝ) (E : Matrix (Fin k) (Fin k) ℂ), 0 ≤ l ∧ E * E = E ∧ Eᴴ = E ∧ A = (l : ℂ) • E := by
  have h1 := finitePowerRays_of_mem_bank Rp hW finite hA
  have h2 := SymPlGH.Evaluation.Odd.finitePowerRays_smul c⁻¹ h1
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
  have comm : ι * A * ιᴴ * (ι * ιᴴ) = ι * ιᴴ * (ι * A * ιᴴ) := by
    calc ι * A * ιᴴ * (ι * ιᴴ) = ι * A * (ιᴴ * ι) * ιᴴ := by simp only [Matrix.mul_assoc]
      _ = ι * (ιᴴ * ι) * A * ιᴴ := by rw [hι, Matrix.mul_one, Matrix.mul_one]
      _ = ι * ιᴴ * (ι * A * ιᴴ) := by simp only [Matrix.mul_assoc]
  have h3 := SymPlGH.Evaluation.Ordinary.finitePowerRays_compress h2 ι hι comm
  have e : ιᴴ * (ι * A * ιᴴ) * ι = A := by
    calc ιᴴ * (ι * A * ιᴴ) * ι = (ιᴴ * ι) * A * (ιᴴ * ι) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hι, Matrix.one_mul, Matrix.mul_one]
  rw [e] at h3
  rcases powers_rule psd h3 with h0 | ⟨l, hl, E, hE, hAE⟩
  · exact ⟨0, 0, le_rfl, by simp, by simp, by simp [h0]⟩
  · exact ⟨l, E, hl.le, hE.idempotent, hE.hermitian, hAE⟩

/-- **(PF) through the restriction to a numbering** (Lemma 13.1; Lemma 13.restriction): at finite type at the
boundary, if `ι A ιᴴ` is the restriction `p F` of a map `F` commuting with `p = ι ιᴴ`, a nonzero multiple of which is
a member at an isometric chart, then a positive semidefinite `A` is a nonnegative multiple of an orthogonal
projection: the powers of `F` lie on finitely many rays, and so do those of `A = ιᴴ F ι`. -/
theorem principle_of_restriction (hW : Wᴴ * W = 1)
    (finite : (ResidueBoundaryGadget.rays Rp (operatorContour u u)).Finite) {ι : Matrix H (Fin k) ℂ}
    (hι : ιᴴ * ι = 1) {A : Matrix (Fin k) (Fin k) ℂ} {F : Matrix H H ℂ} (hFc : F * (ι * ιᴴ) = ι * ιᴴ * F)
    (hF : ι * ιᴴ * F = ι * A * ιᴴ) {c : ℂ} (hc : c ≠ 0)
    (hX : c • F ∈ Rp.currentCodeMapBank u u p p W W) (psd : A.PosSemidef) :
    ∃ (l : ℝ) (E : Matrix (Fin k) (Fin k) ℂ), 0 ≤ l ∧ E * E = E ∧ Eᴴ = E ∧ A = (l : ℂ) • E := by
  have h1 := finitePowerRays_of_mem_bank Rp hW finite hX
  have h2 := SymPlGH.Evaluation.Odd.finitePowerRays_smul c⁻¹ h1
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
  have h3 := SymPlGH.Evaluation.Ordinary.finitePowerRays_compress h2 ι hι hFc
  have e : ιᴴ * F * ι = A := by
    calc ιᴴ * F * ι = ιᴴ * (ι * ιᴴ * F) * ι := by
          rw [← Matrix.mul_assoc ιᴴ (ι * ιᴴ), ← Matrix.mul_assoc ιᴴ ι, hι, Matrix.one_mul]
      _ = (ιᴴ * ι) * A * (ιᴴ * ι) := by rw [hF]; simp only [Matrix.mul_assoc]
      _ = A := by rw [hι, Matrix.one_mul, Matrix.mul_one]
  rw [e] at h3
  rcases powers_rule psd h3 with h0 | ⟨l, hl, E, hE, hAE⟩
  · exact ⟨0, 0, le_rfl, by simp, by simp, by simp [h0]⟩
  · exact ⟨l, E, hl.le, hE.idempotent, hE.hermitian, hAE⟩

end Isometry

section Printed

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)
  {k : ℕ} {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
  (R : Cs.FrameResolution k)

open scoped Notation.Lp

/-- **The realisable maps of `𝒩` at the family of (5c)**: zero, or a realisable map of `𝒩` (Lemma 13.restriction):
`ι A ιᴴ` is the restriction of a realisable map of the full lists commuting with the two actions of the list algebra. -/
def printedFamilyRealisable (A : Matrix (Fin k) (Fin k) ℂ) : Prop :=
  A = 0 ∨ NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R A

/-- **(PF) at the family of (5c)**: a positive semidefinite realisable map of `𝒩` to itself is a nonnegative
multiple of an orthogonal projection (Lemma 13.1, at the finite type of the local palette). -/
theorem printedFamily_realisableEndos_principle (A : Matrix (Fin k) (Fin k) ℂ)
    (hA : printedFamilyRealisable M xfer roots conj keep positive d lxfer hpc hper R A) (psd : A.PosSemidef) :
    ∃ (l : ℝ) (E : Matrix (Fin k) (Fin k) ℂ), 0 ≤ l ∧ E * E = E ∧ Eᴴ = E ∧ A = (l : ℂ) • E := by
  rcases hA with h0 | ⟨F, hFc, hF, ⟨c, hc, hX⟩, -, -⟩
  · exact ⟨0, 0, le_rfl, by simp, by simp, by simp [h0]⟩
  · exact principle_of_restriction (Lp)
      (((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges xfer roots C conj keep).wordChart_iso
        Cs.frameWord)
      (C.finite_markedRays_of_rawType finite _) R.iso hFc hF hc hX psd

/-- **The realisable maps of `𝒩` at the family of (5c)** (Lemma 15.70, for Lemma 15.72(iv)): closed under
composition and scalar multiples, with (PF). -/
theorem printedFamily_realisableEndos :
    NumberingAlgebra.RealisableEndos (X := Fin k)
      (printedFamilyRealisable M xfer roots conj keep positive d lxfer hpc hper R) where
  mul A B hA hB := by
    rcases hA with hA0 | hA
    · left; rw [hA0, Matrix.zero_mul]
    rcases hB with hB0 | hB
    · left; rw [hB0, Matrix.mul_zero]
    exact Or.inr (numberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hA hB)
  smul c A hA := by
    by_cases hc0 : c = 0
    · left; rw [hc0, zero_smul]
    rcases hA with hA0 | hA
    · left; rw [hA0, smul_zero]
    exact Or.inr (numberingRealisable_smul M xfer roots conj keep positive d lxfer hpc hper R hA hc0)
  principle := printedFamily_realisableEndos_principle M xfer roots conj keep positive d lxfer hpc hper R

end Printed

end SymPlGH.Paper.Section15Steps
