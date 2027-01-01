module

public import SymPlGH.Paper.Section15ConjPairsProductF0
public import SymPlGH.Paper.Section15BundlesRealisationAlgebraic

/-!
# Lemma 15.66: the bundle of `J′ = J̄` is nonempty, with an algebraic realisation and a real multiplier

The object of `J′ = J̄` is the string of the pairs with the conjugate inclusion `ῑ`, on the labels of `J`; it contains
the unit `𝟙`, so it is nonempty (`conjPairsBundle_Xo_nonempty`). Its realisation has algebraic entries
(`conjPairsBundle_real_algebraic`; Lemma 15.57, Theorem 13.32(a)(iv)), and its product `m′ = conj(m_J)` is a real nonzero
multiple of a map of `𝔉₀` with the conjugate passages, the multiplier being the real `c^{1/2}` of `J`
(`conjPairsBundle_mul_F0C_real`).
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

/-- **The object of `J′` is nonempty**: its labels are those of `J`, whose range contains the unit `𝟙`. -/
theorem conjPairsBundle_Xo_nonempty : Nonempty (conjPairsBundle M xfer roots conj keep positive d hpc).X.Xo := by
  show Nonempty (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.Xo
  by_contra h
  rw [not_nonempty_iff] at h
  set ι := (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl
  set v : stringWire d (loopWord true ++ loopWord true) → ℂ := fun _ => 1
  have hv : (ι * ιᴴ) *ᵥ v = v := by
    rw [pairLoopsRange_range xfer conj keep]; exact (pairLoopsProj_spec d true).2.2.2.2
  have e := congrFun hv (stringWire_nonempty' (d := d) (loopWord true ++ loopWord true)).some
  have z : ((ι * ιᴴ) *ᵥ v) (stringWire_nonempty' (d := d) (loopWord true ++ loopWord true)).some = 0 := by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [z] at e
  exact one_ne_zero e.symm

/-- **The realisation of the bundle of `J′` has algebraic entries** (Lemma 15.57, Theorem 13.32(a)(iv)). -/
theorem conjPairsBundle_real_algebraic :
    ∀ a b, IsAlgebraic ℚ (bundleReal M xfer roots conj keep positive d hpc
      (conjPairsBundle M xfer roots conj keep positive d hpc).X (conjPairsBundle M xfer roots conj keep positive d hpc).i
      (conjPairsBundle M xfer roots conj keep positive d hpc).hi
      (conjPairsBundle M xfer roots conj keep positive d hpc).hii a b) :=
  ofObject_bundleReal_algebraic M xfer roots conj keep positive d (conjPairsRange M xfer roots conj keep positive d hpc)

/-- **The product of `J′` is a real nonzero multiple of a map of `𝔉₀` with the conjugate passages** (Lemma 15.66):
`c^{1/2} m′ = ῑ^* v̄ (ῑ ⊗ ῑ)` with `c^{1/2}` real. -/
theorem conjPairsBundle_mul_F0C_real :
    ∃ c : ℂ, c ≠ 0 ∧ star c = c ∧ F0MapC ((conjPairsBundle M xfer roots conj keep positive d hpc).juxt
      (conjPairsBundle M xfer roots conj keep positive d hpc)).X
      (conjPairsBundle M xfer roots conj keep positive d hpc).X
      (c • conjPairsBundleMul M xfer roots conj keep positive d hpc) := by
  set s : ℂ := (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ)) with hs
  have hs0 : s ≠ 0 := pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc true
  have hsr : star s = s := by rw [hs, Complex.star_def, Complex.conj_ofReal]
  refine ⟨s, hs0, hsr, ?_⟩
  let ι : Matrix (stringWire d (pairWord true)) (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.Xo ℂ :=
    (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl
  have hf := ((conjPairsBundle M xfer roots conj keep positive d hpc).X).range_facts xfer conj keep
  have hiso : (entryConj ι)ᴴ * entryConj ι = 1 :=
    entryConj_iso_of (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.iso
  have h3 : gradeZeroProj d (pairWord true) * (entryConj ι * (entryConj ι)ᴴ) = entryConj ι * (entryConj ι)ᴴ :=
    hf.2.2.1
  have hP : gradeZeroProj d (pairWord true) * entryConj ι = entryConj ι := by
    calc gradeZeroProj d (pairWord true) * entryConj ι
        = gradeZeroProj d (pairWord true) * (entryConj ι * (entryConj ι)ᴴ) * entryConj ι := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hiso, Matrix.mul_one]
      _ = entryConj ι := by rw [h3, Matrix.mul_assoc, hiso, Matrix.mul_one]
  have h := F0MapC.of_rawC xfer conj keep ((conjPairsBundle M xfer roots conj keep positive d hpc).juxt
      (conjPairsBundle M xfer roots conj keep positive d hpc)).X
    (conjPairsBundle M xfer roots conj keep positive d hpc).X (conjPairsMulG_fineMapC (M := M) (d := d))
  refine (congrArg _ ?_).mpr h
  show s • entryConj (s⁻¹ • pairsMul₀ d true ι) =
    (entryConj ι)ᴴ * (entryConj (pairsMulG2 d true) * pairsMulG1 d true) *
      (entryConj ι ⊗ₖ entryConj ι).submatrix (stringAppendEquiv d (pairWord true) (pairWord true)) id
  rw [conjPairsMul₀_compress d (entryConj ι) hP, conjPairsMul₀_eq, entryConj_entryConj, entryConj_smul, star_inv₀,
    hsr, smul_smul, mul_inv_cancel₀ hs0, one_smul]

end SymPlGH.Paper.Section15Steps
