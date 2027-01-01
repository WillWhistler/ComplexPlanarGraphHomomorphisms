module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeLiftTie
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamBothSymm
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# A lift tied with the tensor of two lifts of its family (Section 15)

Lemma 15.16 (`c_(Y,X) c_(X,Y) = 1` for the lifts, cabled over tensor products),
Lemma 15.17.

For a detector family of total-zero lifts (`liftFamily`) with symmetric crossings (`LiftSymm`):

* `liftTie_lift`: two lifts of the family pass each other by inverse passages;
* `liftTie_pair`: **a lift is tied with the tensor product of two lifts of the family**, realized by the tensor of the
  realizations, by `wordCrossTie_tensor` with the rule of the family;
* `famBothPair_tie`: on the chain datum of a cell `c₀` with the letters of all the shores, **every lift of the
  total-zero and vacuum lifts of the shores is tied with the tensor of any two of them** (`famBothLifts_symm`): the
  lift of the cell at `c₀` with the words of the codes at the shores of another position pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] (real : ∀ b, ProbeRealization D (S b))
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))

/-- **Two lifts of a family with symmetric crossings pass each other by inverse passages.** -/
theorem liftTie_lift (symm : LiftSymm real X) (x y : Ξ) :
    WordCrossTie D (X x).letterPassage (lincl real X (.inr (.inr x))) (X y).letterPassage
      (lincl real X (.inr (.inr y))) :=
  ⟨symm x y, symm y x⟩

/-- **A lift tied with the tensor product of two lifts of its family** (Lemma 15.16, cabled): the realization of the
tensor is the tensor of the realizations; the range projection of the realization of `x` passes the passages of `y`
by the rule of the family. -/
theorem liftTie_pair (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
    (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
    (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
    (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm real X) (x y y' : Ξ) :
    WordCrossTie D (X x).letterPassage (lincl real X (.inr (.inr x)))
      (fun b => ((X y).letterPassage b).tensorLeft ((X y').letterPassage b))
      ((lincl real X (.inr (.inr y)) ⊗ₘ lincl real X (.inr (.inr y'))) ≫ (D.appendIso _ _).inv) :=
  wordCrossTie_tensor D ((liftAlphabet real ru X hru fix).ι_iso (.inr (.inr x)))
    ((liftFamily real ru X hru fix hut law).rule y (.inr (.inr x))) (liftTie_lift real X symm x y)
    (liftTie_lift real X symm x y')

end Generic

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed

section Family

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
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

open scoped Notation.Ext Notation.Sides Notation.VacLift Notation.VacE Notation.UReal

set_option hygiene false in
local notation "Lift" => M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)

set_option hygiene false in
local notation "VU" k => Detectors.Alpha.retractIncl ((Sides) k) ((VacLift) k).incl ((Lift) k).incl

set_option hygiene false in
local notation "VV" k => Detectors.Alpha.retractProj ((Sides) k) ((VacLift) k).incl ((Lift) k).incl
  ((UReal) k).retract

set_option hygiene false in
local notation "Both" => fun (x : (Fin (Fm).hR ⊕ Fin (Fm).hL) ⊕ (Fin (Fm).hR ⊕ Fin (Fm).hL)) =>
  Sum.rec (motive := fun x => TotalZeroLift ((Sides) (Sum.elim id id x))) (fun k => (Lift) k)
    (fun k => (VacLift) k) x

set_option hygiene false in
local notation "LC" => Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := Sum.elim id id)
  (fun k => ((UReal) k).toReal) (Both)

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **A lift of the shores tied with the tensor of two lifts of the shores** (Section 15): the family of
the total-zero and the vacuum lifts of all the shores is symmetric (`famBothLifts_symm`). -/
theorem famBothPair_tie (lxfer : LocalToFine D period M.X hl hr)
    (x y y' : (Fin (Fm).hR ⊕ Fin (Fm).hL) ⊕ (Fin (Fm).hR ⊕ Fin (Fm).hL)) :
    WordCrossTie (Ext) ((Both) x).letterPassage
      (Detectors.Alpha.lincl (fun k => ((UReal) k).toReal) (Both) (.inr (.inr x)))
      (fun b => (((Both) y).letterPassage b).tensorLeft (((Both) y').letterPassage b))
      ((Detectors.Alpha.lincl (fun k => ((UReal) k).toReal) (Both) (.inr (.inr y)) ⊗ₘ
        Detectors.Alpha.lincl (fun k => ((UReal) k).toReal) (Both) (.inr (.inr y'))) ≫ ((Ext).appendIso _ _).inv) :=
  liftTie_pair (fun k => ((UReal) k).toReal) (Both) (fun k => ((UReal) k).retract) (fun k => ((UReal) k).unit_retract)
    (famBoth_fix M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀
      (famVacLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀))
    (famHut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)
    (famBoth_law M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
      lxfer)
    (famBothLifts_symm M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      c₀ lxfer) x y y'

end Family

end SymPlGH.Evaluation.Odd.Record
