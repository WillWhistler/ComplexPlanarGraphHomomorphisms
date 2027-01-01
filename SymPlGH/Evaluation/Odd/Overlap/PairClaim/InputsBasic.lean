module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.WordMul
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ConditionedMarginal

/-!
# The first inputs of the pair claim: evenness and (R1) for the marginals

Lemmas 13.1 and 15.21, Theorem 15.22 (the block densities are actual).

For a block spinor `ψ` with actual density, on its block word `w`:
* the density `ψ ψ^*` is even (`dens_even`, the spinors are homogeneous);
* the graded identification of the density is an actual vector (`colDens_mem`);
* every marginal `expect T (ψ ψ^*)` of the word factorization is a multiple of a projection
  (`marg_r1`): its vector is actual (the actual expectation applied to the density), left
  multiplication by it is an actual endomorphism (`leftMul`), positive since the marginal is
  (`posSemidef_of_read`), and (R1) gives `L² = c L`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open scoped ComplexOrder
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx tot unitOf rowsOf colsOf tauI idxList)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure
open Algebra.Super (IsHom dens)

attribute [local instance high] SymPlGH.Evaluation.Odd.Overlap.Structure.instDecidableEqSpinIdx

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-- The index list of a spin index gives valid letters for its word. -/
alias validLetters_idxList' := SymPlGH.Evaluation.Odd.Overlap.validLetters_idxList

/-- **The block density is even.** -/
theorem dens_even (C : ActualCollection L S conj) (spinors : SpinorList L S)
    (hsp : C.SpinorsActual spinors) (k : Fin spinors.size) :
    IsHom (wpar (spinors.sites k)) 0 (dens (cSpinor spinors k)) := by
  intro a b h
  have hab : cSpinor spinors k a * star (cSpinor spinors k b) ≠ 0 := h
  have ha : spinors.coeff k (idxList a) ≠ 0 := fun h0 => by
    apply hab; simp [cSpinor, h0]
  have hb : spinors.coeff k (idxList b) ≠ 0 := fun h0 => by
    apply hab; simp [cSpinor, h0]
  have := Doubling.homogeneous_of_spinorsActual C spinors hsp k (idxList a) (idxList b)
    (validLetters_idxList' a) (validLetters_idxList' b) ha hb
  rw [Doubling.sum_letterParities, Doubling.sum_letterParities] at this
  change tot a + tot b = 0
  rw [this, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- The matrix read of a density vector is the column of the vectorised density of the spinor. -/
theorem cread_densityVector (C : ActualCollection L S conj) (spinors : SpinorList L S)
    (k : Fin spinors.size) :
    cread (densityVector spinors conj k) = colOf (spinors.sites k) (vecOfC (dens (cSpinor spinors k))) := by
  ext y u
  cases u
  rw [← GradedDensity.unitOf_rowsOf_colsOf y]
  simp only [cread, Matrix.map_apply, GradedDensity.densityVector_unitOf, colOf, Matrix.of_apply,
    vecOfC, GradedDensity.rowsOf_unitOf, GradedDensity.colsOf_unitOf, dens, vecMulVec_apply, map_mul,
    C.conj_embedding, cSpinor]
  have hs : L.complexEmbedding (signOf L (tauI (rowsOf y) (colsOf y))) =
      Algebra.Super.sgn (tauI (rowsOf y) (colsOf y)) := by
    unfold signOf Algebra.Super.sgn; split_ifs <;> simp
  rw [hs]
  simp only [Pi.star_apply, cSpinor, Complex.star_def]
  ring

/-- **The density of a block spinor, read as a vector of the block word, is actual.** -/
theorem colDens_mem (C : ActualCollection L S conj) (spinors : SpinorList L S)
    (hsp : C.SpinorsActual spinors) (k : Fin spinors.size) :
    colOf (spinors.sites k) (vecOfC (dens (cSpinor spinors k))) ∈ CActual C [] (spinors.sites k) := by
  obtain ⟨c, hc, hmem⟩ := hsp k
  have h := CActual.of_actual C hmem
  rw [cread_smul, cread_densityVector C] at h
  have hc' : L.complexEmbedding c ≠ 0 := fun h0 => hc (by
    have := L.complexEmbedding.injective (h0.trans (map_zero _).symm); exact this)
  have := CActual.smul_mem C h (inv_ne_zero hc')
  rwa [smul_smul, inv_mul_cancel₀ hc', one_smul] at this

/-- Taking columns commutes with applying a matrix. -/
theorem colOf_mulVec (w : List (Fin S.types)) (P : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ)
    (v : WordSiteIdx S w → ℂ) : colOf w (P *ᵥ v) = P * colOf w v := by
  ext y u; simp [colOf, mulVec, dotProduct, Matrix.mul_apply]

/-- **A matrix that reads as left multiplication by a positive operator is positive.** -/
theorem posSemidef_of_read {w : List (Fin S.types)} {M : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ}
    {X : Matrix (SpinIdx S w) (SpinIdx S w) ℂ} (hX : X.PosSemidef)
    (hM : ∀ u, M *ᵥ u = vecOfC (X * opOf u)) : M.PosSemidef := by
  have form : ∀ u u' : WordSiteIdx S w → ℂ,
      star u' ⬝ᵥ (M *ᵥ u) = ((opOf u')ᴴ * (X * opOf u)).trace := by
    intro u u'
    rw [hM, ← dot_vecOfC, vecOfC_opOf]
  have herm : M.IsHermitian := by
    ext i j
    have e1 : M i j = star (Pi.single i (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single j 1) := by
      simp [mulVec, dotProduct, Pi.single_apply]
    have e2 : M j i = star (Pi.single j (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single i 1) := by
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [conjTranspose_apply, e1, e2, form, form, ← trace_conjTranspose]
    refine congrArg Matrix.trace ?_
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX.1.eq,
      Matrix.mul_assoc]
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨herm, fun u => ?_⟩
  rw [form, ← Matrix.mul_assoc]
  exact (hX.conjTranspose_mul_mul_same (opOf u)).trace_nonneg

variable (C : ActualCollection L S conj) (F : ∀ t, SiteFactorization C t)

/-- **(R1) for the marginals of a block density** (Lemma 15.21). -/
theorem marg_r1 (spinors : SpinorList L S) (hsp : C.SpinorsActual spinors) (k : Fin spinors.size)
    [Nonempty (SpinIdx S (spinors.sites k))] (T : Finset (Fin (wordFact F (spinors.sites k)).m)) :
    ∃ l : ℂ, (wordFact F (spinors.sites k)).marg (cSpinor spinors k) T *
        (wordFact F (spinors.sites k)).marg (cSpinor spinors k) T =
      l • (wordFact F (spinors.sites k)).marg (cSpinor spinors k) T := by
  set ψ := cSpinor spinors k
  set ρT := (wordFact F (spinors.sites k)).marg ψ T
  obtain ⟨P, hPmem, hP⟩ := exists_expect_actual F (spinors.sites k) T
  have hv : P *ᵥ vecOfC (dens ψ) = vecOfC ρT := by
    rw [hP, opOf_vecOfC]; rfl
  have hcol : colOf (spinors.sites k) (vecOfC ρT) ∈ CActual C [] (spinors.sites k) := by
    rw [← hv, colOf_mulVec]
    exact CActual.mul_mem C hPmem (colDens_mem C spinors hsp k)
  have hLm := leftMul_mem (L := L) C (spinors.sites k) hcol
  have hLread : ∀ u, leftMul (L := L) (spinors.sites k) (vecOfC ρT) *ᵥ u = vecOfC (ρT * opOf u) := by
    intro u; rw [leftMul_mulVec, opOf_vecOfC]
  have hρpsd : ρT.PosSemidef :=
    (wordFact F (spinors.sites k)).expect_posSemidef T (posSemidef_vecMulVec_self_star ψ) (dens_even C spinors hsp k)
  obtain ⟨c, p, -, hpp, -, hLeq⟩ := CActual.r1 C hLm (posSemidef_of_read hρpsd hLread)
  refine ⟨c, ?_⟩
  have hLL : leftMul (L := L) (spinors.sites k) (vecOfC ρT) * leftMul (L := L) (spinors.sites k) (vecOfC ρT) =
      (c : ℂ) • leftMul (L := L) (spinors.sites k) (vecOfC ρT) := by
    rw [hLeq, Matrix.smul_mul, Matrix.mul_smul, hpp, smul_smul]
  have h1 := congrArg (· *ᵥ vecOfC (1 : Matrix (SpinIdx S (spinors.sites k)) (SpinIdx S (spinors.sites k)) ℂ)) hLL
  simp only [← mulVec_mulVec, hLread, smul_mulVec, opOf_vecOfC, Matrix.mul_one] at h1
  rw [← vecOfC_smul] at h1
  have := congrArg opOf h1
  rwa [opOf_vecOfC, opOf_vecOfC] at this

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
