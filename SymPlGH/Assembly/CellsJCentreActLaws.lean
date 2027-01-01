module

public import SymPlGH.Assembly.CellsJFrameCountsCentre
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedHeadLaws
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelRwShared
public import SymPlGH.Assembly.Notation

/-!
# The action of the centre at every cell acts by places and has algebraic slices (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

At every cell, the action of the coordinates of the opened word of the centre on the head letters by the turned action
of the centre at the scale `κ = a / s` (`cellsJCentreAct`) has algebraic entries, so the slices of the host action of
the centre are algebraic (`cellsJCentreAct_algebraic`, the premise `hAalg` of `cellsJFrameCounts_of_centre`); with the
`*`-law of the turned action restricting to the cup of the code of the centre, the host action of the centre is an
action by places (`cellsJCentreAct_placeAction_of_star`, the premise `hρZ`).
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
open scoped Notation.SCc Notation.DtD

/-- **The slices of the host action of the centre at every cell are algebraic** (Lemmas 15.17 and 13.19), for an action
at every cell equal to the turned action of the centre at the scale `κ = a / s` on the head letters. -/
theorem cellsJCentreAct_algebraic_of_turn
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
          (L : CrossLaws DtD) j h u v,
            IsAlgebraic ℚ (placeSlice (centreHostAction DtD L (A C hs finite roots pair S cell L) j) h u v) := by
  intro q P Rp D s C hs finite roots pair i₁ i₂ S cell L j h u v
  rw_shared (@hA q P Rp D s C hs finite roots pair i₁ i₂ S cell L)
  kernel_exact RNatCell.centreHeadAct_slices_algebraic cell L rfl j h u v

/-- **The leaf `hAalg`**: the slices of the host action of the centre for `cellsJCentreAct` are algebraic. -/
theorem cellsJCentreAct_algebraic :
    type_of% (@cellsJCentreAct_algebraic_of_turn @cellsJCentreAct
      (fun {_ _ _ _ _} C hs finite roots pair _ _ S cell L => by kernel_refl)) :=
  cellsJCentreAct_algebraic_of_turn @cellsJCentreAct
    (fun {_ _ _ _ _} C hs finite roots pair _ _ S cell L => by kernel_refl)

/-- **The host action of the centre at every cell is an action by places** (Lemmas 15.17 and 13.19), for an
action at every cell equal to the turned action of the centre at the scale `κ = a / s` on the head letters, from the
`*`-law `A_wᴴ = Σ_v S(v, w) A_v` of the turned action with `S` restricting to the cup of the code of the centre. -/
theorem cellsJCentreAct_placeAction_of_star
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
            (RNatCell.centreKappa cell) (RNatCell.zWordCode cell).eOf)
    (hstar : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD),
        ∃ Sz : Matrix (openedIdx S (DtD RNatSort.centre).word) (openedIdx S (DtD RNatSort.centre).word) ℂ,
          (∀ w, (RNatCell.centreTurnAct cell (RNatCell.centreKappa cell) (RNatCell.zWordCode cell).eOf w)ᴴ =
            ∑ v, Sz v w • RNatCell.centreTurnAct cell (RNatCell.centreKappa cell) (RNatCell.zWordCode cell).eOf v) ∧
          ∀ c h, (((DtD RNatSort.centre).emb)ᴴ * Sz * (DtD RNatSort.centre).emb.map (starRingEnd ℂ)) c h =
            ((openedNewCodes DtD L).family.code (Sum.inr RNatSort.centre)).cup h c) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) j,
            ((openedNewCodes DtD L).family.code (Sum.inr RNatSort.centre)).PlaceAction
              (centreHostAction DtD L (A C hs finite roots pair S cell L) j) := by
  intro q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L j
  have hst₀ := @hstar q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L
  cases hst₀ with
  | intro Sz hS₀ =>
    cases hS₀ with
    | intro hst hS =>
      rw_shared (@hA q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L)
      kernel_exact RNatCell.centreHeadAct_placeAction cell (two_lt_two_pow hs) cell.gradeLetterDataOld
        cell.centreLetterDataOld (jCutCompEvery jCutDataEvery C hs finite roots pair S cell)
        (cellsJWholeDiag C hs finite roots pair S cell).1 (cellsJWholeDiag C hs finite roots pair S cell).2.1 L Sz hst
        hS j

end SymPlGH.Assembly.OuterJoin
