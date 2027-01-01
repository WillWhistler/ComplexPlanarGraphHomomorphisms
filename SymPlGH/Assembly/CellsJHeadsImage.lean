module

public import SymPlGH.Assembly.SolutionOpenWired
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeHeadsImageCell
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Assembly.Notation

/-!
# The heads in the image of the comparison slices and of the adjoint carried fibres at every cell (Lemma 15.17)

See Lemma 15.17.

At every cell, with the comparison codes on the sub-codes of the whole bundle and the scaled legs of the chart of the
host letters as their action, the head slice `B_(r_o p) ⊗ 1` of either old code at its copied point is a combination
of the slices of the comparison code, once that action is an action by places (`cellsJHeads_inImage_of`): the head is
the sum over the other outer coordinate of the cable blocks of the pair passage, which are the slices at the relative
units (`RNatCell.whole_heads_inImage`); and the carried head block `C^L_(p_L) C^R_(p_R)` is a combination of the
adjoint carried fibres of the comparison code (`cellsJCarriedHeads_inImage_of`), being their value at the relative unit
of `(p_L, p_R)` (`RNatCell.whole_carriedHeads_inImage`).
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
open ComplexRecordData (carriedFibre)
open SymPlGH.Evaluation.Odd (OddSupportPair)

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD Notation.HWc Notation.cSc Notation.ActC Notation.QJ_2 SymPlGH.Notation.PassN
  Notation.CJ

set_option hygiene false in
local notation "CH" o:max j:max p:max => carriedFibre (PassN j (Sum.inl o))
  (fun g => (placeSlice (ResolvedChargedData.headAction (Dt := DtD) (L := L) (copiedPt S) o j) g)ᴴ) p

/-- **The head slices of the old codes lie in the image of the comparison slices at every cell**
(Lemma 15.17): from the place action of the comparison codes by the scaled legs (`hρ`), the head slice of either old
code at its copied point is a combination of the slices; the premise `himH` of `cellsJHeadWeightL_idem_of`. -/
theorem cellsJHeads_inImage_of
    (hρ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2),
            ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp j))).PlaceAction
              (openedPointAction DtD L ActC j)) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2) (o : Bool) (p : ((openedNewCodes DtD L).family.code (Sum.inl o)).H),
            ∃ u : ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp j))).H → ℂ,
              placeSlice (ResolvedChargedData.headAction (Dt := DtD) (L := L) (copiedPt S) o j) p =
                ∑ h, u h • placeSlice (openedPointAction DtD L ActC j) h := by
  intro q P Rp D s C hs finite roots pair inR inL S cell L j o p
  kernel_exact crossApp% (@RNatCell.whole_heads_inImage) q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair S C
    finite inR inL cell (two_lt_two_pow hs) SCc L HWc ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc)
    j (hρ C hs finite roots pair S cell L j) o p

end SymPlGH.Assembly.OuterJoin
