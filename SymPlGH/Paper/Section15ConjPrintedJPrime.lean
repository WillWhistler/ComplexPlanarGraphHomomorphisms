module

public import SymPlGH.Paper.Section15PairsOfLoopsConjPrinted
public import SymPlGH.Paper.Section15ConjCutProduct
public import SymPlGH.Paper.Section15ConjPairMulRealizable

/-!
# Lemma 15.66 for the printed `J′ = J̄`, with the conjugate product of pairs at the fine cut

The clause of Lemma 15.66 for the conjugate `J′` (`lemma_15_66_conj_printed`) is stated for a map `mC` of the fine cut
that opens to a natural map of carriers with the conjugate matrix of the raw product of pairs. Such a map is given:
the conjugate product of pairs at the fine cut is a natural map of carriers (`FineCut.cPairMulConj`), and every natural
map of carriers is the opening of a map of words, through the isomorphisms of the words with the openings of their
carriers (`openOfCarrier`, `opens_openOfCarrier`).

* `openOfCarrier`, `opens_openOfCarrier`: the map of words opening to a given natural map of carriers;
* `FineCut.cPairMulConjOpen`, `FineCut.opens_cPairMulConjOpen`: the conjugate product of pairs at the fine cut, as a map
  of words;
* `lemma_15_66_conj_printed_count`: Lemma 15.66 for the printed `J′` with this map, for every fine cut at which it is
  realizable at the refinement;
* `lemma_15_66_conj_printed_closed`: **Lemma 15.66 for the printed `J′`**: the map is realizable at the refinement of
  every fine cut (`FineCut.pairMulRaw_conj_nat`).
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

section Opening

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ a, CPass R V (P a)}

/-- **The map of words opening to a natural map of carriers**: through the isomorphisms of the words with the openings
of their carriers. -/
def openOfCarrier {X Z : BalObj (carrierLetters R hV hp P pass)}
    (g : wordPassed R hV hp P pass X.word ⟶ wordPassed R hV hp P pass Z.word) : X ⟶ Z :=
  show X.bo ⟶ Z.bo from
    (wordOpenIso R hV hp P pass X.word).hom ≫ (carrierOpening R hV hp).map g ≫ (wordOpenIso R hV hp P pass Z.word).inv

/-- The map of words of a natural map of carriers opens to it. -/
theorem opens_openOfCarrier {X Z : BalObj (carrierLetters R hV hp P pass)}
    (g : wordPassed R hV hp P pass X.word ⟶ wordPassed R hV hp P pass Z.word) : Opens (openOfCarrier g) g := by
  unfold Opens openOfCarrier
  show ((wordOpenIso R hV hp P pass X.word).hom ≫ (carrierOpening R hV hp).map g ≫
      (wordOpenIso R hV hp P pass Z.word).inv) ≫ (wordOpenIso R hV hp P pass Z.word).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Opening

/-- **The conjugate product of pairs at the fine cut, as a map of words.** -/
def _root_.SymPlGH.Evaluation.Odd.Fine.FineCut.cPairMulConjOpen {d : FineCodeData M.X S.charts.right S.charts.left} (c : FineCut d) :
    (c.strands.hostObj ⊗ c.strands.hostObj) ⊗ (c.strands.hostObj ⊗ c.strands.hostObj) ⟶
      c.strands.hostObj ⊗ c.strands.hostObj :=
  openOfCarrier c.cPairMulConj

/-- The conjugate product of pairs at the fine cut opens to its natural map of carriers. -/
theorem _root_.SymPlGH.Evaluation.Odd.Fine.FineCut.opens_cPairMulConjOpen {d : FineCodeData M.X S.charts.right S.charts.left} (c : FineCut d) :
    c.Op c.cPairMulConjOpen c.cPairMulConj :=
  opens_openOfCarrier (X := (c.strands.hostObj ⊗ c.strands.hostObj) ⊗ (c.strands.hostObj ⊗ c.strands.hostObj))
    (Z := c.strands.hostObj ⊗ c.strands.hostObj) c.cPairMulConj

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

/-- **Lemma 15.66 for the printed conjugate `J′ = J̄`** ("the same holds for its conjugate `J′`"): (1) the relations of
`J′`; (2) `J′` as a member, the object `J` with the inclusion `ῑ`, the product `conj(m_J)` and the unit `u_J`; (3) at
every fine cut refined by the numbered centre, for the conjugate product of pairs of the fine cut as a map of words
(realizable at the refinement), in every COPY reading of `J′` the labels lie over the pairs of summands of the
grade-zero algebra, `|Γ_a|` of them over each pair. -/
theorem lemma_15_66_conj_printed_count (hpc : IsPlace M bundleSort pc) :
    (∀ {r : ℕ} {ι : Matrix (stringWire d (pairWord true)) (Fin r) ℂ} (hι : ιᴴ * ι = 1)
      (hp : ι * ιᴴ = pairLoopsProj d true),
      type_of% (conjPairs_laws hι hp (pairLoopsScale_pos M xfer roots conj keep positive d hpc true)
        (pairLoopsScale_gram M xfer roots conj keep positive d hpc true))) ∧
    type_of% (lemma_15_66_conjClause3 M xfer roots conj keep positive d hpc) ∧
    ∀ (c : FineCut d) (hnat : (RI).B.Nat c.cPairMulConjOpen) (Xl : Type) [Fintype Xl] [DecidableEq Xl]
      (Φ : (𝟙_ (BalObj (openedLetters (AC).Dl)) ⟶ (AC).Ks.hostObj ⊗ (AC).Ks.hostObj) →ₗ[ℂ] (Xl → ℂ)),
      IsCopyReading RD (AC).W.jUncutRange
        ((((Real.sqrt ρJ : ℝ) : ℂ))⁻¹ • (((AC).W.jUncutRange ⊗ₘ (AC).W.jUncutRange) ≫
          (RI).B.map c.cPairMulConjOpen hnat ≫ (AC).W.jUncutRange))
        (((Real.sqrt ρJ : ℝ) : ℂ) • ptensor (hostUnitState (Ks := (AC).Ks)) hostUnitState) Xl Φ →
      CopyLabels (AC).W.jUncutRange
        ((((Real.sqrt ρJ : ℝ) : ℂ))⁻¹ • (((AC).W.jUncutRange ⊗ₘ (AC).W.jUncutRange) ≫
          (RI).B.map c.cPairMulConjOpen hnat ≫ (AC).W.jUncutRange))
        (((Real.sqrt ρJ : ℝ) : ℂ) • ptensor (hostUnitState (Ks := (AC).Ks)) hostUnitState) (copyPair ρJ (AC).copy)
        (fun a => (Nat.card (GL a) : ℂ)) Xl Φ := by
  obtain ⟨h1, h2, h3⟩ := lemma_15_66_conj_printed M xfer roots conj keep positive d hpc
  exact ⟨h1, h2, fun c hnat Xl _ _ Φ hΦ => h3 c c.cPairMulConjOpen c.cPairMulConj c.mat_cPairMulConj
    c.opens_cPairMulConjOpen hnat Xl Φ hΦ⟩

set_option hygiene false in
local notation "HN" => SymPlGH.Paper.Section15.FineCut.pairMulRaw_conj_nat c c.cPairMulConjOpen c.cPairMulConj
  c.mat_cPairMulConj c.opens_cPairMulConjOpen

/-- **Lemma 15.66 for the printed conjugate `J′ = J̄`** ("the same holds for its conjugate `J′`"): (1) the relations of
`J′`; (2) `J′` as a member, the object `J` with the inclusion `ῑ`, the product `conj(m_J)` and the unit `u_J`; (3) at
every fine cut refined by the numbered centre, with the conjugate product of pairs of the fine cut (realizable at the
refinement), in every COPY reading of `J′` the labels lie over the pairs of summands of the grade-zero algebra,
`|Γ_a|` of them over each pair. -/
theorem lemma_15_66_conj_printed_closed (hpc : IsPlace M bundleSort pc) :
    (∀ {r : ℕ} {ι : Matrix (stringWire d (pairWord true)) (Fin r) ℂ} (hι : ιᴴ * ι = 1)
      (hp : ι * ιᴴ = pairLoopsProj d true),
      type_of% (conjPairs_laws hι hp (pairLoopsScale_pos M xfer roots conj keep positive d hpc true)
        (pairLoopsScale_gram M xfer roots conj keep positive d hpc true))) ∧
    type_of% (lemma_15_66_conjClause3 M xfer roots conj keep positive d hpc) ∧
    ∀ (c : FineCut d) (Xl : Type) [Fintype Xl] [DecidableEq Xl]
      (Φ : (𝟙_ (BalObj (openedLetters (AC).Dl)) ⟶ (AC).Ks.hostObj ⊗ (AC).Ks.hostObj) →ₗ[ℂ] (Xl → ℂ)),
      IsCopyReading RD (AC).W.jUncutRange
        ((((Real.sqrt ρJ : ℝ) : ℂ))⁻¹ • (((AC).W.jUncutRange ⊗ₘ (AC).W.jUncutRange) ≫
          (RI).B.map c.cPairMulConjOpen HN ≫ (AC).W.jUncutRange))
        (((Real.sqrt ρJ : ℝ) : ℂ) • ptensor (hostUnitState (Ks := (AC).Ks)) hostUnitState) Xl Φ →
      CopyLabels (AC).W.jUncutRange
        ((((Real.sqrt ρJ : ℝ) : ℂ))⁻¹ • (((AC).W.jUncutRange ⊗ₘ (AC).W.jUncutRange) ≫
          (RI).B.map c.cPairMulConjOpen HN ≫ (AC).W.jUncutRange))
        (((Real.sqrt ρJ : ℝ) : ℂ) • ptensor (hostUnitState (Ks := (AC).Ks)) hostUnitState) (copyPair ρJ (AC).copy)
        (fun a => (Nat.card (GL a) : ℂ)) Xl Φ := by
  obtain ⟨h1, h2, h3⟩ := lemma_15_66_conj_printed_count M xfer roots conj keep positive d hpc
  exact ⟨h1, h2, fun c Xl _ _ Φ hΦ => h3 c HN Xl Φ hΦ⟩

/-- **Lemma 15.66 ((5b) The pairs of loops are an even equality structure).** The printed statement: `lemma_15_66_conj_printed_closed`. -/
alias lemma_15_66_labels_of_copyReading_prime := lemma_15_66_conj_printed_closed

end SymPlGH.Paper.Section15Steps
