module

public import SymPlGH.Paper.Section15PairsOfLoopsFineCut
public import SymPlGH.Paper.Section15NativeCentre

@[expose] public section

/-!
# The cup of the vacuum is symmetric for its centre projection, on the carriers (Lemma 15.69)

At a fine cut `c` the cup `(e ⊗ e) μ^* η` of the vacuum on the carriers of the host is symmetric for the centre
projection `Z` (Lemma 15.17): `(Z ⊗ 1) (e ⊗ e) μ^* η = (1 ⊗ Z) (e ⊗ e) μ^* η` (`cup_natZ_symm`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

/-- The adjoint product of the vacuum on its unit, on the carriers: `m^* η = (e ⊗ e) μ^* η`, the scalars
`k k' = 1` cancelling. -/
theorem mat_cVMul_adj_cVUnit :
    (PassedCarrier.mat c.cVMul)ᴴ * PassedCarrier.mat c.cVUnit = (hVac c ⊗ₖ hVac c) * ((hMul c)ᴴ * hUnit c) := by
  have hk : (starRingEnd ℂ) (c.vacuum.k : ℂ) * c.vacuum.k' = 1 := by
    rw [Complex.conj_ofReal]; exact c.vacuum.k_mul
  have e1 : PassedCarrier.mat c.cVMul = (c.vacuum.k : ℂ) • (hVac c * hMul c * (hVac c ⊗ₖ hVac c)) := by
    unfold FineCut.cVMul
    simp only [PassedCarrier.mat_smul, PassedCarrier.mat_comp, PassedCarrier.mat_tensorHom, Matrix.mul_assoc]
  have e2 : PassedCarrier.mat c.cVUnit = c.vacuum.k' • hUnit c := rfl
  rw [e1, e2, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hh : star (c.vacuum.k : ℂ) * c.vacuum.k' = 1 := hk
  rw [hh, one_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hVac_herm,
    Matrix.mul_assoc, Matrix.mul_assoc, hVac_unit]

/-- **The cup of the vacuum is symmetric for its centre projection on the carriers** (Lemma 15.17):
`(Z ⊗ 1) (e ⊗ e) μ^* η = (1 ⊗ Z) (e ⊗ e) μ^* η`. -/
theorem cup_natZ_symm :
    (Section15.FineCut.natZ c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) *
        ((hVac c ⊗ₖ hVac c) * ((hMul c)ᴴ * hUnit c)) =
      ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ Section15.FineCut.natZ c) *
        ((hVac c ⊗ₖ hVac c) * ((hMul c)ᴴ * hUnit c)) := by
  have hc := c.opens_VUnit.comp c.opens_VMul.adjoint
  have h := Opens.eq c.r_pos (hc.comp ((Section15.FineCut.opens_Z c).whiskerRight _))
    (hc.comp ((Section15.FineCut.opens_Z c).whiskerLeft _)) c.vacuum.vacCup_sepMorW_symm
  have h2 := congrArg PassedCarrier.mat h
  rw [← mat_cVMul_adj_cVUnit c]
  exact h2

end SymPlGH.Paper.Section15Steps
