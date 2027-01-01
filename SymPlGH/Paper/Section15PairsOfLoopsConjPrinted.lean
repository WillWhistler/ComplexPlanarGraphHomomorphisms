module

public import SymPlGH.Paper.Section15ConjPairsBundle
public import SymPlGH.Paper.Section15PairsOfLoopsConjCopyReading

/-!
# Lemma 15.66 for the conjugate `J′`

The second structure of piece labels is the conjugate of `J` with the conjugate product (Lemma 15.66):
`J′ = J̄`, `m_{J′} = conj(m_J)`, `u_{J′} = u_J`. As a member of the family it is the object `J` with the conjugate
inclusion `ῑ`, its product is the conjugate of the product of `J`, which is the conjugate product of pairs read
through `ῑ`, and its unit is the vector `u_J` (`lemma_15_66_conjClause3`). With the laws of `J′` and the labels over
the pairs of summands in every COPY reading (`lemma_15_66_labels_of_copyReading_conj`), this is the clause of
Lemma 15.66 for `J′` (`lemma_15_66_conj_printed`).

Paper: Lemma 15.66.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Paper.Section15 SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
attribute [local instance] StrandComponent.positionGroup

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

set_option quotPrecheck false

set_option hygiene false in
local notation "ιJ" => (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl

set_option hygiene false in
local notation "ρJ" => pairLoopsScale M xfer roots conj keep positive d hpc true

/-- **Lemma 15.66, the conjugate `J′` as a member** (clause 3 for `J′`): `J′` is the object `J` with the conjugate
inclusion `ῑ` (the same projection `E_J`); its product is the conjugate of the product of `J`, and it is the
conjugate product of pairs read through `ῑ`, `ρ^{-1/2} ῑ^* v̄ (ῑ ⊗ ῑ)`; its unit is the vector `u_J`; and for every
isometry `ι` onto `J` the product read through `ι` is the conjugate of the product of `J` read through `ῑ`. -/
theorem lemma_15_66_conjClause3 (hpc : IsPlace M bundleSort pc) :
    (conjPairsBundle M xfer roots conj keep positive d hpc).X.incl = entryConj ιJ ∧
    (conjPairsBundle M xfer roots conj keep positive d hpc).X.incl *
        (conjPairsBundle M xfer roots conj keep positive d hpc).X.inclᴴ = pairLoopsProj d true ∧
    conjPairsBundleMul M xfer roots conj keep positive d hpc =
      entryConj (pairLoopsBundleMul M xfer roots conj keep positive d hpc true) ∧
    conjPairsBundleMul M xfer roots conj keep positive d hpc =
      (((Real.sqrt ρJ : ℝ) : ℂ))⁻¹ • conjPairsMul₀ d (entryConj ιJ) ∧
    (conjPairsBundle M xfer roots conj keep positive d hpc).X.incl *
        conjPairsBundleUnit M xfer roots conj keep positive d hpc =
      ιJ * pairLoopsBundleUnit M xfer roots conj keep positive d hpc true ∧
    ∀ {Xo : Type} [Fintype Xo] [DecidableEq Xo] (ι : Matrix (stringWire d (pairWord true)) Xo ℂ),
      conjPairsMul₀ d ι = entryConj (pairsMul₀ d true (entryConj ι)) := by
  have hp := pairLoopsBundle_true_proj M xfer roots conj keep positive d hpc
  have hs : star ((((Real.sqrt ρJ : ℝ) : ℂ))⁻¹) = (((Real.sqrt ρJ : ℝ) : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  refine ⟨rfl, ?_, rfl, ?_, ?_, fun ι => conjPairsMul₀_eq ι⟩
  · exact (conjPairs_proj M xfer roots conj keep positive d hpc).trans hp
  · show entryConj ((((Real.sqrt ρJ : ℝ) : ℂ))⁻¹ • pairsMul₀ d true ιJ) = _
    rw [entryConj_smul, hs, conjPairsMul₀_eq, entryConj_entryConj]
  · show entryConj ιJ * entryConj ((((Real.sqrt ρJ : ℝ) : ℂ)) • pairsUnit₀ d true ιJ) =
      ιJ * ((((Real.sqrt ρJ : ℝ) : ℂ)) • pairsUnit₀ d true ιJ)
    rw [entryConj_ofReal_smul, pairsUnit₀, entryConj_mul, entryConj_conjTranspose, pairOnes_entryConj,
      Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, entryConj_proj_of hp, hp]

set_option hygiene false in
local notation "RI" => (FineCut.centreCornerAt c).refinement
  ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _))

set_option hygiene false in
local notation "AC" => (FineCut.centreCornerAt c).centreRefinedCut
  ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _)) (FineCut.summandBalanced c)

set_option hygiene false in
local notation "RD" => balPositiveRead (openedLetters (AC).Dl) (AC).hk

set_option hygiene false in
local notation "GL" => gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt c))
  (centreCut_fullLoops (FineCut.centreCutCopiesAt c))

/-- **Lemma 15.66 for the conjugate `J′`** (the printed clause "the same holds for its conjugate `J′`"):
(1) the relations of `J′`: for every isometry `ι` onto `J′ = J`, with the scale `ρ` of `J`, the product
`ρ^{-1/2} ι^* v̄ (ι ⊗ ι)` and the unit `ρ^{1/2} ι^* 𝟙` are special dagger Frobenius with `m m^* = 1`, commutative
(`conjPairs_laws`);
(2) `J′` as a member: the object `J` with the inclusion `ῑ`, the product `conj(m_J)`, the unit `u_J`
(`lemma_15_66_conjClause3`);
(3) the labels over the pairs of summands: at every fine cut refined by the numbered centre, for a map `mC` of the
fine cut opening to the carrier map with the conjugate matrix of the raw product of pairs and realizable at the
refinement, in every COPY reading of `J′` the labels lie over the pairs of summands of the grade-zero algebra,
`|Γ_a|` of them over each pair (`lemma_15_66_labels_of_copyReading_conj`). -/
theorem lemma_15_66_conj_printed (hpc : IsPlace M bundleSort pc) :
    (∀ {r : ℕ} {ι : Matrix (stringWire d (pairWord true)) (Fin r) ℂ} (hι : ιᴴ * ι = 1)
      (hp : ι * ιᴴ = pairLoopsProj d true),
      type_of% (conjPairs_laws hι hp (pairLoopsScale_pos M xfer roots conj keep positive d hpc true)
        (pairLoopsScale_gram M xfer roots conj keep positive d hpc true))) ∧
    type_of% (lemma_15_66_conjClause3 M xfer roots conj keep positive d hpc) ∧
    ∀ (c : FineCut d)
      (mC : (c.strands.hostObj ⊗ c.strands.hostObj) ⊗ (c.strands.hostObj ⊗ c.strands.hostObj) ⟶
        c.strands.hostObj ⊗ c.strands.hostObj)
      (gC : (c.cHost ⊗ c.cHost) ⊗ (c.cHost ⊗ c.cHost) ⟶ c.cHost ⊗ c.cHost)
      (hgC : PassedCarrier.mat gC = entryConj (PassedCarrier.mat c.cPairMulRaw)) (hopen : c.Op mC gC)
      (hnat : (RI).B.Nat mC) (Xl : Type) [Fintype Xl] [DecidableEq Xl]
      (Φ : (𝟙_ (BalObj (openedLetters (AC).Dl)) ⟶ (AC).Ks.hostObj ⊗ (AC).Ks.hostObj) →ₗ[ℂ] (Xl → ℂ)),
      IsCopyReading RD (AC).W.jUncutRange
        ((((Real.sqrt ρJ : ℝ) : ℂ))⁻¹ • (((AC).W.jUncutRange ⊗ₘ (AC).W.jUncutRange) ≫ (RI).B.map mC hnat ≫
          (AC).W.jUncutRange))
        (((Real.sqrt ρJ : ℝ) : ℂ) • ptensor (hostUnitState (Ks := (AC).Ks)) hostUnitState) Xl Φ →
      CopyLabels (AC).W.jUncutRange
        ((((Real.sqrt ρJ : ℝ) : ℂ))⁻¹ • (((AC).W.jUncutRange ⊗ₘ (AC).W.jUncutRange) ≫ (RI).B.map mC hnat ≫
          (AC).W.jUncutRange))
        (((Real.sqrt ρJ : ℝ) : ℂ) • ptensor (hostUnitState (Ks := (AC).Ks)) hostUnitState) (copyPair ρJ (AC).copy)
        (fun a => (Nat.card (GL a) : ℂ)) Xl Φ :=
  ⟨fun hι hp => conjPairs_laws hι hp (pairLoopsScale_pos M xfer roots conj keep positive d hpc true)
      (pairLoopsScale_gram M xfer roots conj keep positive d hpc true),
    lemma_15_66_conjClause3 M xfer roots conj keep positive d hpc,
    fun c mC gC hgC hopen hnat Xl _ _ Φ hΦ => lemma_15_66_labels_of_copyReading_conj c
      (pairLoopsScale_pos M xfer roots conj keep positive d hpc true)
      (pairLoopsScale_gram M xfer roots conj keep positive d hpc true) mC gC hgC hopen hnat Xl Φ hΦ⟩

end SymPlGH.Paper.Section15Steps
