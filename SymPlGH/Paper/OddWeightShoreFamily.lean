module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLoops
public import SymPlGH.Paper.OddWeightSingleWires
public import SymPlGH.Paper.OddWeightGradeZero

/-!
# Step 10 of the proof of Section 15 at the shores of a support pair

Steps (10h), (10i), (10j) and (10k) at the construction itself. At the matrices `M : ShoreMatrices` of an odd support
pair, on a joint old opening at a corner `V`, over the actual class of the joint opening of the two shores, on the
chain datum of a cell `c₀` with the projection letters (`famExt`): the lifts of the single wires are the probes of all
the shores (`famSides`), realised in the word `Wᵛ W Wᵛ W` (`famUnitReal`, `famBridge`), and the lifts of grade zero
are the total-zero lifts of all the shores (`famLift`).

* Equation (15.unitpass), (10h): the passage of every lift of a single wire through the realisation word of every
  other passes its realised unit unchanged (`shore_unitPass`).
* Equation (15.rangerule), (10i): the range projection of an actual isometry into a word, fixing a nonzero state
  passed unchanged by the passage of a lift of a single wire, commutes with that passage (`shore_rangeRule`); at the
  realisations (`shore_rangeRule_real`).
* Equation (15.wirecross), (10j) with (W1): the passage of one lift of a single wire through another is unitary,
  intertwines the realisations, and carries both units across (`shore_wireCross`).
* Equation (15.seedpass), (K3): every total-zero lift passes the states of the legs unchanged (`shore_seedPass`).
* Equation (15.liftfusion), (K5): the lifted fusion identity at every total-zero lift (`shore_liftFusion`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Paper.OddWeight

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Record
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
set_option hygiene false in
local notation "Sides" => famSides M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

without_info_trees
set_option hygiene false in
local notation "Real" => famUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

without_info_trees
set_option hygiene false in
local notation "Bridge" => famBridge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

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

without_info_trees
set_option hygiene false in
local notation "Ext" => famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

local notation "Cut" => famCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

local notation "CutPass" => famCutPass M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

local notation "Cutι" => famCutι M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dg" => ReadWords.dagger (ReadWords.extRead (Act) (Fm).toShores.read)
  (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))

/-- The actual class of a chain datum. -/
abbrev chainAct {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
    [MonoidalLinear ℂ 𝒞] {dg : MonoidalDagger 𝒞} {act : ActualClass dg} (_ : ChainData dg act) : ActualClass dg := act

include c₀ in
/-- **Equation (15.unitpass), (10h), at the shores**: the passage of the lift of every single wire through the
realisation word of every other passes the realised unit of the latter unchanged. -/
theorem shore_unitPass (a b : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    ((Ext).probeWordPassage ((Sides) a) ((Real) b).toReal.word).Transparent
      (((Sides) b).probe.unit ≫ ((Real) b).toReal.incl) :=
  famHut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ a b

include c₀ in
/-- **Equation (15.rangerule), (10i), at the shores**: for the lift of the single wire of a shore `a`, an actual
isometry `Li` of an object into a word `T` of legs, and a state `st` of the object whose image `st ≫ Li` is nonzero and
passed unchanged by the passage of the lift through `T`, the range projection `Li^* Li` commutes with that passage. -/
theorem shore_rangeRule (a : Fin (Fm).hR ⊕ Fin (Fm).hL)
    {Z : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)} {T : List Bool} (Li : Z ⟶ (Ext).wordObj T)
    (hLa : Li ∈ (chainAct (Ext)).actual)
    (hLi : Li ≫ (Dg).adjoint Li = 𝟙 Z)
    (st : 𝟙_ _ ⟶ Z) (ht : ((Ext).probeWordPassage ((Sides) a) T).Transparent (st ≫ Li)) (hy : st ≫ Li ≠ 0) :
    (((Sides) a).probe.obj ◁ ((Dg).adjoint Li ≫ Li)) ≫ ((Ext).probeWordPassage ((Sides) a) T).map =
      ((Ext).probeWordPassage ((Sides) a) T).map ≫ (((Dg).adjoint Li ≫ Li) ▷ ((Sides) a).probe.obj) :=
  (Fm).toShores.isoRule O.res hV hp (Act) (Ext) a ((Sides) a) (by cases a <;> rfl)
    (ChainData.FamilyLaws.laws a) (ChainData.FamilyLaws.mul_actual a) (ChainData.FamilyLaws.unit_actual a)
    ((Cut) a) ((CutPass) a) ((Cutι) a)
    (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR a)
    (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR a)
    (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR a)
    (fam_snake_dual M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR a)
    (fam_cut_unit M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR a)
    (fam_cut_cup M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR a)
    Li hLa hLi st ht hy

include c₀ in
/-- **Equation (15.rangerule) at the realisations, (10i)**: the range projection of the realisation of the lift of every
single wire commutes with the passage of the lift of every single wire through the realisation word. -/
theorem shore_rangeRule_real (a b : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    (((Sides) a).probe.obj ◁ ((Dg).adjoint ((Real) b).toReal.incl ≫ ((Real) b).toReal.incl)) ≫
        ((Ext).probeWordPassage ((Sides) a) ((Real) b).toReal.word).map =
      ((Ext).probeWordPassage ((Sides) a) ((Real) b).toReal.word).map ≫
        (((Dg).adjoint ((Real) b).toReal.incl ≫ ((Real) b).toReal.incl) ▷ ((Sides) a).probe.obj) :=
  famRule M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ a b

include c₀ in
/-- **Equation (15.wirecross), (10j) with (W1), at the shores**: the passage `c_{P,Q}` of the lift of the single wire
of the shore `a` through that of the shore `b` is unitary, satisfies `R (1 ⊗ ρ_Q) = (ρ_Q ⊗ 1) c_{P,Q}`, carries the unit
of `Q` across and flips the unit of `P`, and is natural for the product of `P`. -/
theorem shore_wireCross (a b : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    ((((Sides) a).probe.obj ◁ ((Bridge).real b).incl) ≫
          ((Ext).probeWordPassage ((Sides) a) ((Bridge).real b).word).map =
        ((Bridge).crossing a b).map ≫ (((Bridge).real b).incl ▷ ((Sides) a).probe.obj) ∧
      ((Bridge).crossing a b).map ≫ (Dg).adjoint ((Bridge).crossing a b).map = 𝟙 _ ∧
      (Dg).adjoint ((Bridge).crossing a b).map ≫ ((Bridge).crossing a b).map = 𝟙 _) ∧
    ((Bridge).crossing a b).Transparent ((Sides) b).probe.unit ∧
    ((Bridge).crossing a b).UnitFlip ((Sides) a).probe ∧
    ((Bridge).crossing a b).MulNatural ((Sides) a).probe :=
  ⟨wireCross_intertwines (Bridge) a b,
    wireCross_passes_unit (Bridge)
      (famHut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) a b,
    wireCross_unitFlip (Bridge) a b, wireCross_mulNatural (Bridge) a b⟩

include c₀ in
/-- **Equation (15.seedpass), (K3), at the shores**: the total-zero lift of every shore passes the states of the legs
unchanged. -/
theorem shore_seedPass (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (b : Bool) :
    (((Lifts) x).wordPassage [b]).Transparent (wireState (Ext) b ≫ (ρ_ ((Ext).letter b)).inv) :=
  gradeZeroLift_seedPass (S := Sides) (side := ofLex) (Lifts) x b

include c₀ in
/-- **Equation (15.liftfusion), (K5), at the shores**: the lifted fusion identity
`s (1 ⊗ μ)(Π ⊗ 1)(1 ⊗ μ^*) = 1` holds at the total-zero lift of every shore, for a positive `s`. -/
theorem shore_liftFusion : Gram (S := Sides) (side := ofLex) (Lifts)
    (famLifts_n M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) :=
  famLifts_gram M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

end SymPlGH.Paper.OddWeight
