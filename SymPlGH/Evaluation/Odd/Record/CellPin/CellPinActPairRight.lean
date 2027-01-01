module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegsB2
public import SymPlGH.Evaluation.Odd.Record.CompReaderAssembly
public import SymPlGH.Evaluation.Odd.Record.CompReaderParts
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action square of the action with the pin moved for every code of the opened family (Lemma 15.17)

See Section 15.

At the cell of a support pair, over a family of opened codes whose comparison code of the first fused letter has the
opened word of `X₁ X₂`:

* `cellPinActOn`: the action with the pin moved, on the coordinates of the opened word of the comparison code;
* `cellPinActOn_hAct`: **its action square for every code of the family**, the premise `hAct` of the inputs of the
  reader of the pair (`PointInputsOn`): the outer codes by `cellPinAct_oldSquare`, the new codes by
  `cellPinAct_newSquare` from the squares of the realized middle map with their cut crossings; the pair `Wᵛ W` of the
  first fused letter is `l(L, −1) l(L, 1)`, its first carrier the half-passage at `l(L, −1)`, the rest the
  half-passage at `l(L, 1)` beside the unit;
* `cellLegsOn_hAct`: the same for the legs of an actual chart carrying its slot conjugates, every new code bridged.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.AlphY

set_option hygiene false in
local notation "aE" => Charged.dletter period false Degree.negOne

set_option hygiene false in
local notation "aV" => Charged.dletter period false Degree.one

/-- **The action with the pin moved on the coordinates of an opened word equal to the opened word of `X₁ X₂`.** -/
def cellPinActOn {w : List (Fin (Charged.dLetters period))} {X₁ X₂ : Detectors.Alpha.AWords (LObjY)}
    (hw : w = keptWord Y (X₁ ⊗ X₂)) (r : cellWv Y ⊗ X₁ ⟶ cellWv Y) (l : X₂ ⊗ cellW Y ⟶ cellW Y) :
    openedIdx S w → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ :=
  fun x => cellPinAct Y r l (cast (congrArg (openedIdx S) hw) x)

variable {Y}

section Family

variable {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)

/-- The first carrier of the pair of the first fused letter passes an outer code as the carrier of `l(L, −1)`. -/
theorem jPairFirst_pass_inl (o : Bool) :
    (pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass (Sum.inl o) =
      (chargedDCarrier period S.V S.W aE).pass o :=
  ((openedNewCodes Dt L).chargedSel_pass_inl aE (Charged.isKeptD_negOne period false) o).trans
    (chargedSel_toFrob_pass period S.V S.W _ o)

/-- The first carrier of the pair of the first fused letter passes a new code by its half-passage at `l(L, −1)`. -/
theorem jPairFirst_pass_inr (t : RNatSort) :
    (pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass (Sum.inr t) =
      (Dt t).letterPass aE :=
  (((openedNewCodes Dt L).chargedSel_pass_inr aE (Charged.isKeptD_negOne period false) t).trans
    (openedNewCodes_passSel Dt L aE (Charged.isKeptD_negOne period false) t)).trans
    ((Dt t).letterPass_kept aE (Charged.isKeptD_negOne period false)).symm

/-- The rest of the pair of the first fused letter passes an outer code as `l(L, 1)` beside the unit. -/
theorem jPairRest_pass_inl (o : Bool) :
    (pairRestCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass (Sum.inl o) =
      letterUnitPass (fun b => (chargedDCarrier period S.V S.W b).pass o) aV := by
  have e : (pairRestCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass (Sum.inl o) =
      successiveCarrierPassage
        ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' (Charged.chargeOf period aV)).pass
          (Sum.inl o)) ((FrobCodeFamily.Carrier.unitC _).pass (Sum.inl o)) := rfl
  rw [e, FrobCodeFamily.Carrier.unitC_pass,
    (openedNewCodes Dt L).chargedSel_pass_inl aV (Charged.isKeptD_one period false) o,
    chargedSel_toFrob_pass period S.V S.W _ o]
  rfl

/-- The rest of the pair of the first fused letter passes a new code by its half-passage at `l(L, 1)` beside the
unit. -/
theorem jPairRest_pass_inr (t : RNatSort) :
    (pairRestCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass (Sum.inr t) =
      letterUnitPass (Dt t).letterPass aV := by
  have e : (pairRestCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass (Sum.inr t) =
      successiveCarrierPassage
        ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' (Charged.chargeOf period aV)).pass
          (Sum.inr t)) ((FrobCodeFamily.Carrier.unitC _).pass (Sum.inr t)) := rfl
  rw [e, FrobCodeFamily.Carrier.unitC_pass,
    (openedNewCodes Dt L).chargedSel_pass_inr aV (Charged.isKeptD_one period false) t,
    openedNewCodes_passSel Dt L aV (Charged.isKeptD_one period false) t,
    ← (Dt t).letterPass_kept aV (Charged.isKeptD_one period false)]
  rfl

/-- The carrier of the pair of the first fused letter passes every code successively through its first carrier and
its rest. -/
theorem jFrobPair_pass (t : Bool ⊕ RNatSort) :
    (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t =
      successiveCarrierPassage ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t)
        ((pairRestCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t) := by
  rw [frobPairCarrier_eq_tensor]
  rfl

/-- **The passage of a code of the opened family through a word of charged letters**: of an outer code its passage
through the opened word, of a new code its cable. -/
def wordFamilyCable (w : List (Fin (Charged.dLetters period))) :
    ∀ t : Bool ⊕ (openedNewCodes Dt L).τ, Matrix (openedIdx S w × ((openedNewCodes Dt L).family.code t).H)
      (((openedNewCodes Dt L).family.code t).H × openedIdx S w) ℂ
  | Sum.inl o => oldCable S o w
  | Sum.inr t => (Dt t).cable w

variable {L}

set_option maxHeartbeats 800000 in
/-- **The action square of the action with the pin moved for every code of the family** on a word of charged letters
equal to the opened word of `X₁ X₂`, from the squares of the realized middle map with the cut crossings of the new
codes (Lemma 15.17). -/
theorem cellPinActOn_hAct_of {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} {r : cellWv Y ⊗ X₁ ⟶ cellWv Y}
    {l : X₂ ⊗ cellW Y ⟶ cellW Y} (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))
    (sq : ∀ t, (kPairRead Y).beside ((onePairRead Y).wire (Xr t).l) (Y.realizeWire (cellMidTheta Y r l)) ≫
        (kPairRead Y).place ((Xr t).cutCab (WireTree.ofList ((AlphY).rword (cellWv Y ⊗ cellW Y)))) =
      (kPairRead Y).place ((Xr t).cutCab (WireTree.ofList ((AlphY).rword ((cellWv Y ⊗ (X₁ ⊗ X₂)) ⊗ cellW Y)))) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire (Xr t).l) (Y.realizeWire (cellMidTheta Y r l)))
    (w : List (Fin (Charged.dLetters period))) (hw : w = keptWord Y (X₁ ⊗ X₂)) :
    ∀ (t : Bool ⊕ (openedNewCodes Dt L).τ) a c x,
      passageBlock ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t) a c *
        cellPinActOn Y hw r l x =
      ∑ h₁, ∑ h₂, ∑ x', wordFamilyCable L w t (x', h₂) (h₁, x) • (cellPinActOn Y hw r l x' *
        (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t) h₁ c ⊗ₖ
          passageBlock ((pairRestCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t) a
            h₂)) := by
  subst hw
  intro t a c x
  rw [jFrobPair_pass L t]
  cases t with
  | inl o =>
    rw [jPairFirst_pass_inl L o, jPairRest_pass_inl L o]
    exact cellPinAct_oldSquare hr hl o a c x
  | inr t =>
    rw [jPairFirst_pass_inr L t, jPairRest_pass_inr L t]
    exact cellPinAct_newSquare hr hl (Xr t) (sq t) a c x

/-- **The action square of the action with the pin moved on the opened word of the comparison code of the first
fused letter** (Lemma 15.17): the premise `hAct` of the inputs of the reader of its pair on the opening
`openedCodeOpening`, for the cables of the family (`familyCable`). -/
theorem cellPinActOn_hAct {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} {r : cellWv Y ⊗ X₁ ⟶ cellWv Y}
    {l : X₂ ⊗ cellW Y ⟶ cellW Y} (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))
    (sq : ∀ t, (kPairRead Y).beside ((onePairRead Y).wire (Xr t).l) (Y.realizeWire (cellMidTheta Y r l)) ≫
        (kPairRead Y).place ((Xr t).cutCab (WireTree.ofList ((AlphY).rword (cellWv Y ⊗ cellW Y)))) =
      (kPairRead Y).place ((Xr t).cutCab (WireTree.ofList ((AlphY).rword ((cellWv Y ⊗ (X₁ ⊗ X₂)) ⊗ cellW Y)))) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire (Xr t).l) (Y.realizeWire (cellMidTheta Y r l)))
    (hw : (Dt (RNatSort.comp 0)).word = keptWord Y (X₁ ⊗ X₂)) :
    ∀ t a c x,
      passageBlock ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t) a c *
        cellPinActOn Y hw r l x =
      ∑ h₁, ∑ h₂, ∑ x', familyCable Dt L (RNatSort.comp 0) t (x', h₂) (h₁, x) • (cellPinActOn Y hw r l x' *
        (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t) h₁ c ⊗ₖ
          passageBlock ((pairRestCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t) a
            h₂)) := by
  intro t a c x
  have h := cellPinActOn_hAct_of hr hl Xr sq _ hw t a c x
  cases t <;> exact h

/-- **The action square of the action with the pin moved of the legs of a chart**, for an actual chart carrying its
slot conjugates and every new code bridged (Lemma 15.17). -/
theorem cellLegsOn_hAct {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) (hχE : ConjNatE (Y := Y) ((AlphY).realize χ.hom))
    (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t)) (hbr : ∀ t, RealizedBridge Y (Xr t))
    (hw : (Dt (RNatSort.comp 0)).word = keptWord Y (H ⊗ H)) :
    ∀ t a c x,
      passageBlock ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t) a c *
        cellPinActOn Y hw (cellLegR Y χ) (cellLegL Y χ) x =
      ∑ h₁, ∑ h₂, ∑ x', familyCable Dt L (RNatSort.comp 0) t (x', h₂) (h₁, x) •
        (cellPinActOn Y hw (cellLegR Y χ) (cellLegL Y χ) x' *
          (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t) h₁
              c ⊗ₖ
            passageBlock ((pairRestCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t) a
              h₂)) :=
  cellPinActOn_hAct (cellLegR_actual Y hχ) (cellLegL_actual Y hχ) Xr
    (fun t => cellLegs_cutSquare hχ hχE (Xr t) (hbr t)) hw

end Family

end RNatCell

end SymPlGH.Evaluation.Odd.Record
