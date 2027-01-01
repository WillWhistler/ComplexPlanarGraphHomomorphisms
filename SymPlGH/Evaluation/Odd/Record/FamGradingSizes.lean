module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLoops
public import SymPlGH.Evaluation.Odd.Record.FamProbeSize
public import SymPlGH.Decision.Compile.Bal.OddRealization
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The sizes of the grading inputs at the datum of a support pair (Section 44)

Section 44 (the grading letters and the input letters at a simple unit of the natural category, of
dimensions bounded through the realized letters `W`, `Wᵛ` and chains). At the matrices `M : ShoreMatrices` of a support
pair, on a joint old opening at a corner `V`, on the chain datum of a cell `c₀` with the projection letters, read by the
words (`ReadWords.functor`):

* `card_famWire_le`: **the wires `W`, `Wᵛ` of the cell** have dimension at most `k q`, `k = oddTableK Q` bounding the
  rank of the corner and `q ≤ Q` the size of the letter: they are the opened carrier of `V_(L,1)` and its dual;
* `card_liftChainTc_eq`: in the realization of the natural category of lift detectors given by a realization of the
  opened category, **the chain of a lift is the realized probe of its shore**; with `card_famProbe_le` this is the
  bound `hC` of `oddGradedRealization` at the datum;
* `famGrading_hU`: in the realization of the natural category of the lift detectors given by the words, **the wires
  have dimension at most `oddDimP Q`** (the bound `hU` of `oddGradedRealization`).
-/

@[expose] public section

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
open SymPlGH.Decision.Compile.Bal
open scoped Kronecker

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {Dc : ChainData d act} {Pk : Type} {S : Pk → Dc.ProbeSide} [Dc.FamilyLaws S] (B : FamBridge Dc S)
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} [Fintype Ξ] [LinearOrder Ξ] {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (Dc.probeWordPassage (S a) (B.real b).word).Transparent
    ((S b).probe.unit ≫ (B.real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm B.real X) (hn : ∀ x, (X x).n = 2)
  (gram : Gram X hn) {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

end Generic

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

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

open scoped Notation.Sides Notation.Real Notation.Bridge

/- The total-zero lifts, their detector data and the letter data of their lift detectors are written out in the
statements below rather than named by abbreviations: the proof arguments in the body of an abbreviation are abstracted
into auxiliary theorems, and matching them against the same terms written out exceeds the heartbeat limit. -/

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

/-- **The wires of the cell have dimension at most `k q`** (Section 44: each of these factors embeds into a free image
of dimension at most `kq`): the wire `W` is the opened carrier of `V_(L,1)` at the corner, of dimension `r q` with the
rank `r` of the corner at most the dimension `k` of the reference of the joint old opening, and `Wᵛ` is its dual. -/
theorem card_famWire_le {Q : ℕ} (hq : q ≤ Q) (b : Bool) :
    Fintype.card ((ReadWords.functor _).obj
      ((famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀).letter b)).bim.ι ≤
      oddTableK Q * Q := by
  have hX : ∀ b, Fintype.card (M.outerFamily.X b) ≤ Q := fun b => (M.card_outerFamily_X_le b).trans hq
  have hr : r ≤ oddTableK Q := (hV.le_card.trans_eq (Fintype.card_fin O.k)).trans (O.k_le_oddTableK hX)
  have hW : Fintype.card ((ReadWords.functor _).obj
      ((famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀).letter b)).bim.ι =
      Fintype.card (carrierData O.res M.L1 hV hp pL1).letter.bim.ι := by
    cases b <;> rfl
  rw [hW, OpenedCarrierData.card_letter_eq]
  exact Nat.mul_le_mul hr ((Fintype.card_fin q).trans_le hq)

/-- `k Q ≤ oddDimP Q`. -/
theorem oddTableK_mul_le_oddDimP (Q : ℕ) : oddTableK Q * Q ≤ oddDimP Q := by
  refine le_trans ?_ (le_max_right _ _)
  unfold oddTableP
  exact Nat.le_self_pow (by norm_num) _

end SymPlGH.Evaluation.Odd.Record
