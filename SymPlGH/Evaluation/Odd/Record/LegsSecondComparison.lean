module

public import SymPlGH.Evaluation.Odd.Record.LegsCentreSelector
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartW
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMidActProduct
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostJIdent
public import SymPlGH.Evaluation.Odd.Record.CompJSourcePair
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsActDef
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The second-leg comparison of the actions of the comparison codes (Lemma 15.17)

See Lemma 15.17.

The second leg of the centre at a code coordinate `z` (`secondLegAtCentre`): the middle action of the probe leg of the
chart of the host letters against the included column `z` of the code of the centre, scaled by `a / c_S`. An action
`ρ` of the comparison codes compares on the second leg (`LegsSecondComparison`) when, at each shore `b`, for some
passing matrix `f` natural for the pair carrier and the code passages, the passage of the centre through the first
letter beside the second leg is `Σ_c f(c, m) p₀(c)` and the slices of `ρ b` are `p₀`, read along the pair unitary on
the second shore.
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
open SymPlGH.Even.Record (pointReaders)
namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
open scoped Notation.cSY Notation.HostY Notation.ιP


set_option maxHeartbeats 1300000 in
/-- The second leg at a centre point: the scaled sum of the middle letters weighted by the pair readings of the centre
embedding. -/
def secondLegAtCentre (z : (zWordCode Y).codeR.H) : Matrix (Fin q × Unit) (Fin q × Unit) ℂ :=
  ((zWordCode Y).a / (cSY)) • ∑ b,
    (∑ w, pairReadAll Y ((zWordCode Y).eOf ≫ (ιP)) (cellPairPt S, b)
      (cellPairPt S, cellKeptEquiv Y (HostY).obj w) * (zWordCode Y).embR (cellPairPt S, w) z) •
    cellMidL Y (cellLegL Y Y.jHostChartW) b

set_option maxHeartbeats 1500000 in
/-- The second-leg comparison of an action: at each copy there is a map from the copy to the centre, natural for the
carrier and the family passages, through which the second leg at the centre passes to the slices of the action,
conjugated by the pair unitary on the second copy. -/
def LegsSecondComparison {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)
    (ρ : ∀ j, Matrix (Fin q × (Fin q × Unit)) ((Dt (RNatSort.comp j)).code.H × (Fin q × (Fin q × Unit))) ℂ) :
    Prop :=
  ∀ (hZ : (Dt RNatSort.centre).code = (zWordCode Y).codeR) (b : Fin 2),
    let d := Equiv.cast (congrArg (fun K : FrobCode => K.H) hZ).symm
    let N := openedNewCodes Dt L
    let s := Sum.inr (RNatSort.comp b)
    let t := Sum.inr RNatSort.centre
    let A := frobPairCarrier period N.V' N.W' 0
    ∃ (f : Matrix (Dt (RNatSort.comp b)).code.H (Dt RNatSort.centre).code.H ℂ)
      (p₀ : (Dt (RNatSort.comp b)).code.H → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ),
      MatrixPassNatural (A.pass t) (A.pass s) f ∧
      (∀ u, MatrixPassNatural (N.family.T t u) (N.family.T s u) f) ∧
      (∀ m, (∑ z, passageBlock ((pairFirstCarrier period N.V' N.W' 0).pass t) z m ⊗ₖ
        Y.secondLegAtCentre (d.symm z)) = ∑ c, f c m • p₀ c) ∧
      (∀ c, placeSlice (ρ b) c = if b = 0 then p₀ c else
        (pairOneSrc (period := period) D)ᴴ * p₀ c * pairOneSrc (period := period) D)

end RNatCell
end SymPlGH.Evaluation.Odd.Record
