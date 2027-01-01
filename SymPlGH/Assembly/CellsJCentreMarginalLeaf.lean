module

public import SymPlGH.Assembly.CellsJCentreMarginalPlain
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelRwShared
public import SymPlGH.Evaluation.Odd.Record.MarginalMarkedOfPlain
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePlainOne
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCutPinSupport
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsLegForm
public import SymPlGH.Assembly.CellsJFrameCountsCentre
public import SymPlGH.Assembly.Notation

/-!
# The controlled first marginal of the centre at every cell (Lemma 15.17)

Lemma 15.21 and Section 15 (A).

The plain marginal on the first fused letter, `σ⁰_z = Σ_h λ conj(M(z, h)) Θ⁰_h`, gives the plain marginal on the
second fused letter (`cellsJCentrePlain1_of`): there the centre acts along the unitary of the grade of `l(R, 1)`
(`centreHeadAct`) and the points of the comparison code along the unitary of the pair (`cellLegsAct_one_eq`), and the
comparison codes of the two letters coincide (`jCutComp` is constant), so `σ¹_z = Pᴴ σ⁰_z P = Σ_h λ conj(M(z, h)) Θ¹_h`
(`centrePlain_one`). With the junction blocks summing to `1` (`headPinBlock_sum`), a plain marginal is the marked
marginal constant in the junction (`marked_of_plain`): the controlled first marginal `cellsJCentreMarginalF` of the
centre at every cell (`cellsJCentreMarginal_of_plain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Assembly.OuterJoin

open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
  SymPlGH.Evaluation.Odd.Record
open ResolvedChargedData
open scoped Kronecker

section KeptFirst

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {Dt : RNatSort → OpenedCode S}

/-- **The first letter of the pair of the first fused letter passes a new code by its half-passage** at the kept
grade of `l(L, −1)`: a function of the code alone. -/
theorem pairFirstZero_pass_inr (L : CrossLaws Dt) (t : RNatSort) :
    (pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass (Sum.inr t) =
      Charged.keptSel period (Dt t).passV (Dt t).passW
        (Charged.chargeOf period (Charged.dletter period false Degree.negOne))
        (Charged.isKeptD_pairDeg period false) := by
  have e := (openedNewCodes Dt L).chargedSel_pass_inr (Charged.dletter period false Degree.negOne)
    (Charged.isKeptD_pairDeg period false) t
  exact e.trans (openedNewCodes_passSel Dt L _ (Charged.isKeptD_pairDeg period false) t)

/-- The plain combination of the passed partitions of the actions of the points of a code through the first letter
of the pair of the first fused letter: a function of the code, the actions and the weights. -/
def keptFirstPlain (E : OpenedCode S)
    (A : openedIdx S E.word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ) (f : E.code.H → ℂ) :
    Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ :=
  ∑ h, f h • refPassedPartition (Charged.keptSel period E.passV E.passW
    (Charged.chargeOf period (Charged.dletter period false Degree.negOne)) (Charged.isKeptD_pairDeg period false)) id
    (middleAction E.emb A) h

/-- **A plain marginal on the first fused letter read on the second comparison code** (Lemma 15.17): when the plain
combinations of the two comparison codes through the first letter of the first pair agree, a plain marginal
`σ = Σ_h f₀(h) Θ⁰_h` is the plain combination of the second code through that letter. -/
theorem plain_zero_swap (L : CrossLaws Dt)
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (Act₀ : openedIdx S (Dt (RNatSort.comp 1)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (σ : Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (f₀ : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 0))).H → ℂ)
    (f₁ : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 1))).H → ℂ)
    (h₀ : σ = ∑ h, f₀ h • placeSlice (openedPointAction Dt L Act 0) h)
    (hsw : keptFirstPlain (Dt (RNatSort.comp 0)) (Act 0) f₀ = keptFirstPlain (Dt (RNatSort.comp 1)) Act₀ f₁) :
    σ = ∑ h, f₁ h • refPassedPartition
      ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
        (Sum.inr (RNatSort.comp 1))) id (middleAction (Dt (RNatSort.comp 1)).emb Act₀) h := by
  rw [pairFirstZero_pass_inr L]
  refine h₀.trans (Eq.trans ?_ hsw)
  refine Finset.sum_congr rfl fun h _ => ?_
  show f₀ h • refPassedPartition ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
    (Sum.inr (RNatSort.comp 0))) id (middleAction (Dt (RNatSort.comp 0)).emb (Act 0)) h = _
  rw [pairFirstZero_pass_inr L]
  rfl

end KeptFirst

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD Notation.HWc Notation.cSc Notation.JDc Notation.MDc Notation.ActC Notation.QJ_2
  Notation.ZAc Notation.HZn Notation.HJn Notation.MDk

/-- **The plain first marginal of the centre on the second fused letter at every cell** (Section 15 and Lemma 15.21):
from the plain marginal on the first fused letter, read along the unitary of the pair of the second. -/
theorem cellsJCentrePlain1_of
    (h0 : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (z : HZn),
        placeSlice (ZAc 0) z = ∑ h : HJn 0,
          (cellsJCentreMarginalScale C hs finite roots pair S cell L 0 * star ((MDk 0) z h)) • QJ 0 h) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (z : HZn),
        placeSlice (ZAc 1) z = ∑ h : HJn 1,
          (cellsJCentreMarginalScale C hs finite roots pair S cell L 1 * star ((MDk 1) z h)) • QJ 1 h := by
  intro q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L z
  have h₀ := @h0 q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L z
  kernel_exact centrePlain_one L cell.M (fun t m => cell.cellCodes_passV _ t m)
    (cellsJCentreAct C hs finite roots pair S cell L) (by kernel_refl) ActC
    (fun x => kcast% (((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) •
      RNatCell.cellPinAct cell (RNatCell.cellLegR cell cell.jHostChartW) (RNatCell.cellLegL cell cell.jHostChartW)
        (cast (congrArg (openedIdx S) (HWc 1)) x)))
    (fun x => kcast% (RNatCell.cellLegsAct_one_eq cell DtD HWc
      ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) x)) z
    (fun h => cellsJCentreMarginalScale C hs finite roots pair S cell L 1 * star ((MDk 1) z h))
    (plain_zero_swap L ActC
      (fun x => kcast% (((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) •
        RNatCell.cellPinAct cell (RNatCell.cellLegR cell cell.jHostChartW) (RNatCell.cellLegL cell cell.jHostChartW)
          (cast (congrArg (openedIdx S) (HWc 1)) x)))
      (placeSlice (ZAc 0) z)
      (fun h => cellsJCentreMarginalScale C hs finite roots pair S cell L 0 * star ((MDk 0) z h))
      (fun h => cellsJCentreMarginalScale C hs finite roots pair S cell L 1 * star ((MDk 1) z h)) h₀
      (by kernel_refl))

/-- **The controlled first marginal of the centre at every cell** (Lemma 15.17): the
`hmarg` input of `cellsJFrameCounts_of_selector` and `cellsJCentreSelectorRead_ofMarginal` at `cellsJCentreAct` and
`cellsJCentreMarginalF`, from the plain marginal on the first fused letter. -/
theorem cellsJCentreMarginal_of_plain
    (h0 : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (z : HZn),
        placeSlice (ZAc 0) z = ∑ h : HJn 0,
          (cellsJCentreMarginalScale C hs finite roots pair S cell L 0 * star ((MDk 0) z h)) • QJ 0 h) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2) z,
        placeSlice (ResolvedChargedData.centreHostAction DtD L (cellsJCentreAct C hs finite roots pair S cell L) a) z =
          ∑ y, cellsJCentreMarginalF C hs finite roots pair S cell L a y z • (QJ a y.1 *
            (cell.headPinBlock a y.2 ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))) := by
  intro q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L a z
  have hp : ∀ a : Fin 2, placeSlice (ZAc a) z = ∑ h : HJn a,
      (cellsJCentreMarginalScale C hs finite roots pair S cell L a * star ((MDk a) z h)) • QJ a h :=
    Fin.forall_fin_two.mpr ⟨kcast% (@h0 q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L z),
      kcast% (@cellsJCentrePlain1_of @h0 q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L z)⟩
  rw_shared hp a
  kernel_exact marked_of_plain (fun h => QJ a h) (cell.headPinBlock a) (RNatCell.headPinBlock_sum cell a)
    (fun h => cellsJCentreMarginalScale C hs finite roots pair S cell L a * star ((MDk a) z h))

end SymPlGH.Assembly.OuterJoin
