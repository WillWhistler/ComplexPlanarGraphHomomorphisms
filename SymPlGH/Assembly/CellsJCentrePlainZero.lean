module

public import SymPlGH.Assembly.CellsJCentreMarginalPlain
public import SymPlGH.Util.KernelParts
public import SymPlGH.Assembly.CellsJFrameCountsCentre
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePlainSorts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Assembly.Notation

/-!
# The plain first marginal of the centre on the first shore at every cell (Lemma 15.17)

Lemma 15.17 (A).

At every cell, the slices of the host action of the centre on the first shore are the plain marginal of the slices of
the action of the comparison code of the whole bundle: `σ_z = Σ_h λ conj(M(z, h)) ρ_h` with `λ = b_J / b_Z`
(`cellsJCentreMarginalScale`) and `M` the push-forward of the first position map on the cut range
(`cellsJCentrePlain0`, from `RNatCell.centre_plain_sorts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Assembly.OuterJoin

open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
  SymPlGH.Evaluation.Odd.Record
open ResolvedChargedData
open scoped Kronecker

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD Notation.JDc Notation.MDc Notation.MDk Notation.HWc Notation.cSc Notation.ActC

set_option maxHeartbeats 1600000 in
/-- **The plain first marginal of the centre on the first shore at every cell** (Lemma 15.17):
`σ_z = Σ_h λ conj(M(z, h)) ρ_h` for the host action `σ` of the centre and the action `ρ` of the comparison code
by the scaled legs of the chart of the host letters. -/
theorem cellsJCentrePlain0 :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (z : ((openedNewCodes DtD L).family.code (Sum.inr RNatSort.centre)).H),
        placeSlice (centreHostAction DtD L (cellsJCentreAct C hs finite roots pair S cell L) 0) z =
          ∑ h : ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp 0))).H,
            (cellsJCentreMarginalScale C hs finite roots pair S cell L 0 * star ((MDk 0) z h)) •
              placeSlice (openedPointAction DtD L ActC 0) h := by
  intro q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L z
  have hk : (cellsJWholeDiag C hs finite roots pair S cell).1 0 =
      (cell.jCutWordCode (JDc).Dm (JDc).n (JDc).h (JDc).hs).code.P.rank := by
    kernel_exact congrFun (cellsJWholeDiag_kc C hs finite roots pair S cell) 0
  kernel_exact RNatCell.centre_plain_sorts cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld
    (JDc) (cellsJWholeDiag C hs finite roots pair S cell).1 (kterm% (cellsJWholeDiag C hs finite roots pair S cell).2.1)
    (Dw := cell.jCutLawInputsOf.Dw) (Dc := cell.jCutLawInputsOf.Dc) (kterm% L) (kterm% hk)
    (kterm% cell.jCutLawInputsOf.facts.reads) (kterm% cell.jFineCut.vacuum_endCutPass_maps) (kterm% HWc)
    ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc)
    (kterm% (one_mul (RNatCell.jCutScale (jCutDataEvery C hs finite roots pair S cell)))) (kterm% z)

end SymPlGH.Assembly.OuterJoin
