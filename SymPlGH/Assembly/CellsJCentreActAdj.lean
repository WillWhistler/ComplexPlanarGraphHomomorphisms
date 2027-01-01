module

public import SymPlGH.Assembly.CellsJFrameCountsCentre
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedAdjointKappa
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelRwShared
public import SymPlGH.Assembly.Notation

/-!
# The action of the centre at every cell has an actual adjoint coaction (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

At every cell, the action of the coordinates of the opened word of the centre on the head letters by the turned action
of the centre at the scale `κ = a / s` (`cellsJCentreAct`) has an actual adjoint coaction on both head letters
(`cellsJCentreAct_actualAdj`, the premise `hA` of `cellsJFrameCounts_of_centre`), from `centreHeadAct_kappa_hA`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Assembly.OuterJoin

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Parity
open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix SymPlGH.Evaluation.Odd.Record
open ResolvedChargedData
open scoped Kronecker
open SymPlGH.Evaluation.Odd (OddSupportPair)

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD SymPlGH.Notation.Lp

/-- **The adjoint coaction of the action of the centre at every cell is actual** (Lemmas 15.17 and 13.19),
for an action at every cell equal to the turned action of the centre at the scale `κ = a / s` on the head letters. -/
theorem cellsJCentreAct_actualAdj_of_turn
    (A : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD), Fin 2 → openedIdx S (DtD RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ)
    (hA : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD),
          A C hs finite roots pair S cell L = RNatCell.centreHeadAct (Y := cell) (Dt := DtD) (by kernel_refl)
            (RNatCell.centreKappa cell) (RNatCell.zWordCode cell).eOf) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) j,
        (fun (wy : openedIdx S (DtD RNatSort.centre).word × Fin q) y =>
          (A C hs finite roots pair S cell L j wy.1)ᴴ wy.2 y) ∈
        (Lp).currentCodeMapBank
        (shores (chargedLetterWord D (2 ^ s)
          (Charged.dletter (2 ^ s) (decide (j = 1)) (ExpansionTable.pairDeg (2 ^ s) (decide (j = 1))))))
        (Fin.append (shores (openedKeptWord D (2 ^ s) (DtD RNatSort.centre).word))
          (shores (chargedLetterWord D (2 ^ s)
            (Charged.dletter (2 ^ s) (decide (j = 1)) (ExpansionTable.pairDeg (2 ^ s) (decide (j = 1)))))))
        (currents (chargedLetterWord D (2 ^ s)
          (Charged.dletter (2 ^ s) (decide (j = 1)) (ExpansionTable.pairDeg (2 ^ s) (decide (j = 1))))))
        (Fin.append (currents (openedKeptWord D (2 ^ s) (DtD RNatSort.centre).word))
          (currents (chargedLetterWord D (2 ^ s)
            (Charged.dletter (2 ^ s) (decide (j = 1)) (ExpansionTable.pairDeg (2 ^ s) (decide (j = 1)))))))
        (wordPinChart (chargedLetterWord D (2 ^ s)
          (Charged.dletter (2 ^ s) (decide (j = 1)) (ExpansionTable.pairDeg (2 ^ s) (decide (j = 1))))))
        (orderedProductChart (openedKeptChart S (DtD RNatSort.centre).word)
          (wordPinChart (chargedLetterWord D (2 ^ s)
            (Charged.dletter (2 ^ s) (decide (j = 1)) (ExpansionTable.pairDeg (2 ^ s) (decide (j = 1))))))) := by
  intro q P Rp D s C hs finite roots pair i₁ i₂ S cell L j
  rw_shared (@hA q P Rp D s C hs finite roots pair i₁ i₂ S cell L)
  kernel_exact RNatCell.centreHeadAct_kappa_hA (Y := cell) (Dt := DtD) rfl j

/-- **The leaf `hA`**: the adjoint coaction of `cellsJCentreAct` at every cell is actual. -/
theorem cellsJCentreAct_actualAdj :
    type_of% (@cellsJCentreAct_actualAdj_of_turn @cellsJCentreAct
      (fun {_ _ _ _ _} C hs finite roots pair _ _ S cell L => by kernel_refl)) :=
  cellsJCentreAct_actualAdj_of_turn @cellsJCentreAct
    (fun {_ _ _ _ _} C hs finite roots pair _ _ S cell L => by kernel_refl)

end SymPlGH.Assembly.OuterJoin
