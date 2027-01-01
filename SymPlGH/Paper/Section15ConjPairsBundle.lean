module

public import SymPlGH.Paper.Section15BundlesPairProducts
public import SymPlGH.Paper.Section15PairsOfLoopsConjLaws

/-!
# The bundle of the conjugate `J′` (Lemmas 15.66, 15.67)

The second structure of piece labels `J′ = J̄` is the object of grade zero on the string of the pairs with the
inclusion `ῑ`, the conjugate of the inclusion `ι` of `J`; its projection `ῑ ῑ^* = E_J` is that of `J`, conjugation
fixing the projection of the pairs of loops. Its product `m′ = conj(m_J)` is unchanged when preceded by the passage
of `J′` through itself (that passage is the conjugate of the passage of `J` through itself, by (15.conjpass)), and
its unit `u′ = conj(u_J)`, the compression of the real unit of pairs by `ῑ`, is a nonzero multiple of a map of
`𝔉₀`.

* `conjPairsRange`, `conjPairsBundle`: the object `J′` and its bundle;
* `conjPairsBundleMul`, `conjPairsBundleUnit`: `m′` and `u′`;
* `conjPairs_cross`, **`conjPairsBundle_self`**, **`conjPairsBundle_unit_F0`**, **`conjPairsBundle_laws`**.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}


/-- The projection of the inclusion of `J` is `E_J`. -/
theorem pairLoopsBundle_true_proj (hpc : IsPlace M bundleSort pc) :
    (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl *
        (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.inclᴴ = pairLoopsProj d true :=
  pairLoopsRange_range (M := M) (d := d) (sort := bundleSort) (pc := pc)
    (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)) xfer conj keep true

/-- The projection of the conjugate inclusion is that of `J`. -/
theorem conjPairs_proj (hpc : IsPlace M bundleSort pc) :
    entryConj (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl *
        (entryConj (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl)ᴴ =
      (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl *
        (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.inclᴴ := by
  rw [entryConj_proj_of (pairLoopsBundle_true_proj M xfer roots conj keep positive d hpc),
    pairLoopsBundle_true_proj M xfer roots conj keep positive d hpc]

/-- **The object `J′ = J̄`** (Lemma 15.66): the string of the pairs with the conjugate inclusion `ῑ`, whose
projection is that of `J`. -/
def conjPairsRange (hpc : IsPlace M bundleSort pc) : BundleObject xfer roots conj keep positive d hpc where
  word := (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.word
  Xo := (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.Xo
  incl := entryConj (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl
  iso := entryConj_iso_of (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.iso
  part := (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.part
  admitted := by
    rw [conjPairs_proj M xfer roots conj keep positive d hpc]
    exact (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.admitted

/-- **The bundle of `J′`.** -/
abbrev conjPairsBundle (hpc : IsPlace M bundleSort pc) :
    BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d)
      hpc :=
  BundleData.ofObject (conjPairsRange M xfer roots conj keep positive d hpc)

/-- **The product `m′ = conj(m_J)` of `J′`.** -/
def conjPairsBundleMul (hpc : IsPlace M bundleSort pc) :
    Matrix (conjPairsBundle M xfer roots conj keep positive d hpc).X.Xo
      ((conjPairsBundle M xfer roots conj keep positive d hpc).juxt
        (conjPairsBundle M xfer roots conj keep positive d hpc)).X.Xo ℂ :=
  entryConj (pairLoopsBundleMul M xfer roots conj keep positive d hpc true)

/-- **The unit `u′ = conj(u_J)` of `J′`.** -/
def conjPairsBundleUnit (hpc : IsPlace M bundleSort pc) :
    Matrix (conjPairsBundle M xfer roots conj keep positive d hpc).X.Xo
      (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ :=
  entryConj (pairLoopsBundleUnit M xfer roots conj keep positive d hpc true)

/-- **The passage of `J′` through itself is the conjugate of that of `J`** ((15.conjpass), K68 (B2)). -/
theorem conjPairs_cross (hpc : IsPlace M bundleSort pc) :
    (conjPairsBundle M xfer roots conj keep positive d hpc).X.cross
        (conjPairsBundle M xfer roots conj keep positive d hpc).X =
      entryConj ((pairLoopsBundle M xfer roots conj keep positive d hpc true).X.cross (pairLoopsBundle M xfer roots conj keep positive d hpc true).X) := by
  let ι : Matrix (stringWire d (pairWord true)) (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.Xo ℂ :=
    (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl
  have hι : ιᴴ * ι = 1 := (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.iso
  have hp : ι * ιᴴ = pairLoopsProj d true := pairLoopsBundle_true_proj M xfer roots conj keep positive d hpc
  have hc := pairCross_entryConj_on_pairs (ι := entryConj ι) (entryConj_iso_of hι) (entryConj_proj_of hp)
  change ((entryConj ι)ᴴ ⊗ₖ (entryConj ι)ᴴ) * stringCross d (pairWord true) (pairWord true) *
      (entryConj ι ⊗ₖ entryConj ι) =
    entryConj ((ιᴴ ⊗ₖ ιᴴ) * stringCross d (pairWord true) (pairWord true) * (ι ⊗ₖ ι))
  calc ((entryConj ι)ᴴ ⊗ₖ (entryConj ι)ᴴ) * stringCross d (pairWord true) (pairWord true) *
        (entryConj ι ⊗ₖ entryConj ι)
      = ((entryConj ι)ᴴ ⊗ₖ (entryConj ι)ᴴ) * (stringCross d (pairWord true) (pairWord true) *
        (entryConj ι ⊗ₖ entryConj ι)) := Matrix.mul_assoc _ _ _
    _ = ((entryConj ι)ᴴ ⊗ₖ (entryConj ι)ᴴ) * (entryConj (stringCross d (pairWord true) (pairWord true)) *
        (entryConj ι ⊗ₖ entryConj ι)) := congrArg (_ * ·) hc.symm
    _ = _ := by
      rw [entryConj_mul, entryConj_mul, entryConj_kronecker, entryConj_kronecker, entryConj_conjTranspose,
        Matrix.mul_assoc]

/-- **The product of `J′` is unchanged when preceded by the passage of `J′` through itself.** -/
theorem conjPairsBundle_self (hpc : IsPlace M bundleSort pc) :
    conjPairsBundleMul M xfer roots conj keep positive d hpc *
        (conjPairsBundle M xfer roots conj keep positive d hpc).X.cross
          (conjPairsBundle M xfer roots conj keep positive d hpc).X =
      conjPairsBundleMul M xfer roots conj keep positive d hpc := by
  rw [conjPairs_cross]
  unfold conjPairsBundleMul
  rw [← entryConj_mul]
  exact congrArg entryConj (pairLoopsBundle_self M xfer roots conj keep positive d hpc true)

/-- **The unit of `J′` is a nonzero multiple of a map of `𝔉₀`**: the compression by `ῑ` of the real unit of pairs. -/
theorem conjPairsBundle_unit_F0 (hpc : IsPlace M bundleSort pc) :
    ∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X
      (conjPairsBundle M xfer roots conj keep positive d hpc).X
      (c • conjPairsBundleUnit M xfer roots conj keep positive d hpc) := by
  set s : ℂ := (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ)) with hs
  refine ⟨s⁻¹, inv_ne_zero (pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc true), ?_⟩
  have h := F0Map.of_raw xfer conj keep (unitBundle M xfer roots conj keep positive d hpc).X
    (conjPairsBundle M xfer roots conj keep positive d hpc).X (pairOnes_fineMap true)
  refine (congrArg _ ?_).mpr h
  have hsr : star s = s := by rw [hs, Complex.star_def, Complex.conj_ofReal]
  let ι : Matrix (stringWire d (pairWord true)) (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.Xo ℂ :=
    (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl
  show s⁻¹ • entryConj (s • pairsUnit₀ d true ι) = (entryConj ι)ᴴ * pairOnes d true * (1 : Matrix Unit Unit ℂ)
  rw [entryConj_smul, hsr, smul_smul, inv_mul_cancel₀ (pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc true),
    one_smul, Matrix.mul_one, pairsUnit₀, entryConj_mul, entryConj_conjTranspose, pairOnes_entryConj]

/-- **The product and the unit of `J′` form a special dagger Frobenius algebra**, the conjugates of those of `J`. -/
theorem conjPairsBundle_laws (hpc : IsPlace M bundleSort pc) :
    SpecialDaggerFrobeniusMatrix (conjPairsBundleMul M xfer roots conj keep positive d hpc)
      (conjPairsBundleUnit M xfer roots conj keep positive d hpc) 1 := by
  have h := specialDaggerFrobenius_entryConj (pairLoopsBundle_laws M xfer roots conj keep positive d hpc true)
  rw [entryConj_one] at h
  exact h

end SymPlGH.Paper.Section15Steps
