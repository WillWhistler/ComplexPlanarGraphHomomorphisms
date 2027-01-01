module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedAdjoint
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedScale
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedShore
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The adjoint coaction of the action of the centre at its scale is actual (Section 15)

Lemma 15.17 (the special rescaling of
the code), Lemma 15.23 (the scales of the codes are values of the field of the presentation).

The action of the coordinates of the opened word of the centre on the head letters by the turned action of the centre
at the scale `κ = a / s` (`centreKappa`) and the projection `e` of the code of the centre (`zWordCode`) has an actual
adjoint coaction on both head letters (`centreHeadAct_kappa_hA`): `e` is actual (a law of the code), and `κ` is the
value of a nonzero element of the field (`centreTurnScale_field`), so `centreHeadAct_hA` applies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

open scoped Notation.Lp Notation.HostY

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {Y : RNatCell S C finite}

/-- **The adjoint coaction of the action of the centre at its scale is actual** (Section 15):
for the turned action of the centre at `κ = a / s` with the projection of the code of the centre, on both head
letters; the input `hA` of `centreHost_actualAdj`. -/
theorem centreHeadAct_kappa_hA {Dt : RNatSort → OpenedCode S}
    (hw : (Dt RNatSort.centre).word = keptWord Y (HostY).obj) (j : Fin 2) :
    (fun (wy : openedIdx S (Dt RNatSort.centre).word × Fin q) y =>
      (centreHeadAct hw (centreKappa Y) (zWordCode Y).eOf j wy.1)ᴴ wy.2 y) ∈
      (Lp).currentCodeMapBank
      (shores (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))))
      (Fin.append (shores (openedKeptWord D period (Dt RNatSort.centre).word)) (shores (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1)))))))
      (currents (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))))
      (Fin.append (currents (openedKeptWord D period (Dt RNatSort.centre).word)) (currents (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1)))))))
      (wordPinChart (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))))
      (orderedProductChart (openedKeptChart S (Dt RNatSort.centre).word) (wordPinChart (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))))) :=
  (centreTurnScale_field Y).elim fun t ht =>
    centreHeadAct_hA hw (centreKappa Y) t ht.1 (ht.2.trans (centreKappa_eq_turnScale Y).symm)
      (CellWordCode.he (zWordCode Y)) j

end RNatCell

end SymPlGH.Evaluation.Odd.Record
