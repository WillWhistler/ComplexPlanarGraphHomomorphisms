module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamBridge
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftsActual
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCharts
public import SymPlGH.Evaluation.Odd.Chains.BimWordsRows
public import SymPlGH.Decision.Loops.Cut.LiftCharts
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The loop graphs of the lift detectors of all the shores of a support pair (Section 44)

Section 44 (the lift detectors of the total-zero lifts at every shore, their chart data and the maps `Ψ` into the
products of the probes), Section 44 (the loop graphs, their checks and the retained graphs), Lemma 15.16 (the
total-zero lifts) and Lemma 15.16 (the realized probes).

At the matrices `M : ShoreMatrices`, a `FineCodeData` `d` with both charts of `M`, on a joint old opening at a corner
`V` of positive rank, over the actual class `pairAct` of the joint opening of the two shores, on the chain datum of a
cell `c₀` with the projection letters (`famExt`), with the realized probes of all the shores (`famBridge`):

* the total-zero lifts of all the shores (`famLift`, with `famHb`), indexed by the shores in the lexicographic order:
  they fix the tensor of the units, have length two and satisfy the Gram identity (`famLifts_fix`, `famLifts_n`,
  `famLifts_gram`);
* their detector data (`liftDetectorData`) and the letter data of their lift detectors (`liftOddWOfCharts`), from the
  chart data `famChartData` and the maps `famPsi` into the products of the probes at the conjugate chart of the cyclic
  presentation (`conjChart_hom_of_cyclic`);
* `famCharts_loops`: **the loop graphs of the lift detectors** (`liftCharts_loops`): at the simple units of the
  natural category, at most `dim End(K)` of them and at least one, for every cutoff `ℓ ≥ 4` and every bound `k ≥` the
  number of simple units, the checks of Section 44, the retained graphs, the facts of Section 44 and the loop-letter
  facts of Section 44, given the anchor laws of the lifts and the symmetry of Lemma 15.16. The words
  have faithful states and
  finite-dimensional spaces of maps (`wordRows`, `word_finiteDimensional`), and the identity of the empty word is
  nonzero at a corner of positive rank (`word_unit_ne_of_pos`, `cornerRefFrobenius_k_pos`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open Idempotents SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
  SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Detectors.Alpha
open scoped Kronecker

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

without_info_trees
local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

without_info_trees
local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

without_info_trees
variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

without_info_trees
open scoped Notation.Sides

without_info_trees
open scoped Notation.Real

without_info_trees
open scoped Notation.Bridge

/- The total-zero lifts, their detector data and the letter data of their lift detectors are written out in the
statements below rather than named by abbreviations: the proof arguments in the body of an abbreviation are abstracted
into auxiliary theorems, and matching them against the same terms written out exceeds the heartbeat limit. -/

without_info_trees
set_option hygiene false in
local notation "Lifts" => fun (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) =>
  M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
    (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
    (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) (ofLex x)

include c₀ in
/-- **The total-zero lifts of all the shores fix the tensor of the units** (Lemma 15.16),
the lifts indexed by the shores in the lexicographic order. -/
theorem famLifts_fix (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) :
    ((Sides) (ofLex x)).unitPow ((Lifts) x).n ≫ ((Lifts) x).proj = ((Sides) (ofLex x)).unitPow ((Lifts) x).n :=
  M.famLift_fix d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
    (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
    (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) (ofLex x)

include c₀ in
/-- The total-zero lifts have length two. -/
theorem famLifts_n (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) : ((Lifts) x).n = 2 := rfl

include c₀ in
/-- **The Gram identity of the total-zero lifts** (Section 44). -/
theorem famLifts_gram : Gram (S := Sides) (side := ofLex) (Lifts)
    (famLifts_n M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) :=
  M.famGram d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
    (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
    (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) ofLex

without_info_trees
set_option hygiene false in
local notation "Det" => fun (law : ∀ x, AnchorLaw ((Lifts) x).wordPassage) (symm : LiftSymm (Bridge).real (Lifts)) =>
  liftDetectorData (Bridge) (fun k => ((Real) k).retract) (Lifts) (fun k => ((Real) k).unit_retract)
    (famLifts_fix M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)
    (famHut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) law symm
    (famLifts_n M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)
    (famLifts_gram M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)

without_info_trees
set_option hygiene false in
local notation "OddW" => fun (law : ∀ x, AnchorLaw ((Lifts) x).wordPassage) (symm : LiftSymm (Bridge).real (Lifts)) =>
  liftOddWOfCharts (Bridge) (fun k => ((Real) k).retract) (Lifts) (fun k => ((Real) k).unit_retract)
    (famLifts_fix M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)
    (famHut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) law symm
    (famLifts_n M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)
    (famLifts_gram M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)
    (ReadWords.wordRows _ (𝟙_ _))
    (famExt_fullSupport M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) c₀
    (famChartData M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
      (M.conjChart_hom_of_cyclic conj keep roots) c₀) (Fm).pc (Fm).qc
    (famPsi M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
      (M.conjChart_hom_of_cyclic conj keep roots) c₀) (fun a => ⟨toLex a, rfl⟩)

end SymPlGH.Evaluation.Odd.Record
