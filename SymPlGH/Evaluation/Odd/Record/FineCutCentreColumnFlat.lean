module

public import SymPlGH.Evaluation.Odd.Record.FineCutGrades
public import SymPlGH.Evaluation.Odd.Fine.VacuumUnitDims

@[expose] public section

attribute [local simp] Function.swap

/-!
# The centre column of the vacuum of a fine cut, read flat (Lemma 15.17)

See Lemma 15.17.

At a fine cut, the vacuum is the grade `0` of the host with the product `k (Π_0 ⊗ Π_0) m Π_0` (`CutVacuumCentre`), so
its centre column reads flat as `μ (1 ⊗ Z) μᴴ = d_B⁻¹ P_0` with `μ = k P_0 m (P_0 ⊗ P_0)` on the flat host
(`FineCut.centreColumn_flat`), `Z` the flat centre projection (`FineCut.centreZFlat`), and `k k̄ = |G|`
(`FineCut.vacuum_k_normSq`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Symmetric
  SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

section HostFlat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (Hs : GradedHost (BalObj.monoidalDagger A) Γ)

/-- **A centre column on the grade `0` of a host, read flat**: if `μ = k (Π_0 ⊗ Π_0) m Π_0` and
`μ^* (1 ⊗ Z) μ = d⁻¹ Π_0`, then `μ_f (1 ⊗ Z_f) μ_fᴴ = d⁻¹ P_0` with `μ_f = k P_0 m (P_0 ⊗ P_0)` on the flat host. -/
theorem hostFlat_vacColumn {Vm : Hs.H ⊗ Hs.H ⟶ Hs.H} {Ve Z : Hs.H ⟶ Hs.H} {k δ : ℂ} (he : Ve = Hs.proj 0)
    (hm : Vm = k • ((Ve ⊗ₘ Ve) ≫ Hs.mul ≫ Ve))
    (hcol : (BalObj.monoidalDagger A).adjoint Vm ≫ (Hs.H ◁ Z) ≫ Vm = δ • Ve) :
    (k • (hostFlatProj Hs 0 * hostFlatMul Hs * (hostFlatProj Hs 0 ⊗ₖ hostFlatProj Hs 0))) *
      ((1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) ⊗ₖ mat (BalObj.hom Z)) *
      (k • (hostFlatProj Hs 0 * hostFlatMul Hs * (hostFlatProj Hs 0 ⊗ₖ hostFlatProj Hs 0)))ᴴ =
      δ • hostFlatProj Hs 0 := by
  subst he hm
  have e : mat (BalObj.hom (k • ((Hs.proj 0 ⊗ₘ Hs.proj 0) ≫ Hs.mul ≫ Hs.proj 0))) *
      ((Eb Hs.H.bo Hs.H.bo)ᴴ * ((1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) ⊗ₖ mat (BalObj.hom Z)) *
        Eb Hs.H.bo Hs.H.bo) *
      (mat (BalObj.hom (k • ((Hs.proj 0 ⊗ₘ Hs.proj 0) ≫ Hs.mul ≫ Hs.proj 0))))ᴴ =
      δ • mat (BalObj.hom (Hs.proj 0)) :=
    congrArg (fun f => mat (BalObj.hom f)) hcol
  have hmul : mat (BalObj.hom (k • ((Hs.proj 0 ⊗ₘ Hs.proj 0) ≫ Hs.mul ≫ Hs.proj 0))) * (Eb Hs.H.bo Hs.H.bo)ᴴ =
      k • (hostFlatProj Hs 0 * hostFlatMul Hs * (hostFlatProj Hs 0 ⊗ₖ hostFlatProj Hs 0)) := by
    have h1 : mat (BalObj.hom (k • ((Hs.proj 0 ⊗ₘ Hs.proj 0) ≫ Hs.mul ≫ Hs.proj 0))) =
        k • (hostFlatProj Hs 0 * mat (BalObj.hom Hs.mul) * mat (BalObj.hom (Hs.proj 0) ⊗ₘ BalObj.hom (Hs.proj 0))) :=
      rfl
    have h2 := Eb_adj_kron (BalObj.hom (Hs.proj 0)) (BalObj.hom (Hs.proj 0))
    rw [h1, Matrix.smul_mul, Matrix.mul_assoc _ _ (Eb Hs.H.bo Hs.H.bo)ᴴ, ← h2]
    unfold hostFlatMul hostFlatProj
    simp only [Matrix.mul_assoc]
  have hM : mat (BalObj.hom (k • ((Hs.proj 0 ⊗ₘ Hs.proj 0) ≫ Hs.mul ≫ Hs.proj 0))) *
      ((Eb Hs.H.bo Hs.H.bo)ᴴ * ((1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) ⊗ₖ mat (BalObj.hom Z)) *
        Eb Hs.H.bo Hs.H.bo) *
      (mat (BalObj.hom (k • ((Hs.proj 0 ⊗ₘ Hs.proj 0) ≫ Hs.mul ≫ Hs.proj 0))))ᴴ =
      (mat (BalObj.hom (k • ((Hs.proj 0 ⊗ₘ Hs.proj 0) ≫ Hs.mul ≫ Hs.proj 0))) * (Eb Hs.H.bo Hs.H.bo)ᴴ) *
        ((1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) ⊗ₖ mat (BalObj.hom Z)) *
        (mat (BalObj.hom (k • ((Hs.proj 0 ⊗ₘ Hs.proj 0) ≫ Hs.mul ≫ Hs.proj 0))) * (Eb Hs.H.bo Hs.H.bo)ᴴ)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hM, hmul] at e
  exact e

end HostFlat

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The flat centre projection of the vacuum of a fine cut.** -/
def centreZFlat : Matrix c.strands.host.H.bo.bim.ι c.strands.host.H.bo.bim.ι ℂ :=
  mat (BalObj.hom (sepMorW (d.fineDagger c.R c.hV c.hp c.pass) c.vacuum.V.mul c.vacuum.V.unit c.vacuum.V.self))

/-- The scale of the vacuum product has `k k̄ = |G|`. -/
theorem vacuum_k_normSq :
    (c.vacuum.k : ℂ) * star (c.vacuum.k : ℂ) = (Fintype.card (c.strands.KR.ι × c.strands.KL.ι) : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← sq, c.vacuum_k_sq, c.strands.card_grades, Nat.cast_mul]

/-- **The centre column of the vacuum of a fine cut, read flat** (Lemma 15.17):
`μ (1 ⊗ Z) μᴴ = d_B⁻¹ P_0` with `μ = k P_0 m (P_0 ⊗ P_0)`. -/
theorem centreColumn_flat :
    ((c.vacuum.k : ℂ) • (hostFlatProj c.strands.host 0 * hostFlatMul c.strands.host *
        (hostFlatProj c.strands.host 0 ⊗ₖ hostFlatProj c.strands.host 0))) *
      ((1 : Matrix c.strands.host.H.bo.bim.ι c.strands.host.H.bo.bim.ι ℂ) ⊗ₖ c.centreZFlat) *
      ((c.vacuum.k : ℂ) • (hostFlatProj c.strands.host 0 * hostFlatMul c.strands.host *
        (hostFlatProj c.strands.host 0 ⊗ₖ hostFlatProj c.strands.host 0)))ᴴ =
      ((c.vacuum.V.dB : ℂ))⁻¹ • hostFlatProj c.strands.host 0 :=
  hostFlat_vacColumn c.strands.host c.vacuum.e_proj_zero c.vacuum.mul_eq c.vacuum.V.centre_column

end FineCut

end SymPlGH.Evaluation.Odd.Fine
