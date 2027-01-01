module

public import SymPlGH.Assembly.CellsReadersActPCut
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSourcesClosed
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeInputsCell
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLamHFixCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsActTransfer
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJCutPairLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeCentreCores
public import SymPlGH.Assembly.Notation

/-!
# The base inputs of the readers of the comparison codes on the cut range at every cell
# See Section 15.

See Section 15.

At every cell, for the comparison codes on the cut range at a choice of their laws at every cell:

* `cellsJBaseCrossLaws`: the cross laws of the codes of the cell at the sorts, from the realized data of the full
  codes given by their bridges (`RNatCell.cellPremisesOfBridges`): the self-passage laws, the slot-conjugate classes
  of the passages carried by the lifts and the two-pair symmetry from the double crossings of the grade code and of
  the code of the centre (`cells_twoPairSymm₂_cut`); the self-crossings fix the coproducts (`RealizedMul.comm`);
* `cells_j_legs_words_base`, `cells_j_legs_words_diag`: the opened words of the comparison codes, on the full codes and on
  their sub-codes, are that of the pair of wire twins of the two probes;
* `cellsJLegsLam`: on sub-codes of the comparison codes, the action by the legs of the chart of the host letters
  through `Λ` is that by the legs of the chart, since `ΛH ⊗ ΛH` fixes the columns of the comparison code on the cut
  range (`rhat_cellLamH_jCutEmb_apply`) and the columns of a sub-code are combinations of them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record Word

set_option quotPrecheck false
set_option linter.unusedVariables false
open scoped Notation.SCc_BaseC_etc Notation.HWc_cSc

/-- **The cross laws of the codes of every cell at the sorts with the comparison codes on the cut range**
(for Lemma 15.17): from the realized data of the full codes given by the bridges of the codes,
with the self-passage laws, the slot-conjugate classes of the passages carried by the lifts and the two-pair symmetry
of the realized codes; the self-crossings of the realized codes fix their coproducts. -/
theorem cellsJBaseCrossLaws (hJ : CellsJCutCompData) :
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
            CrossLaws BaseC := by
  intro q P Rp D s C hs finite roots pair _ _ S cell
  have Bt := cell.cellSortBridges cell.gradeLetterDataOld cell.centreLetterDataOld
    (jCutCompEvery hJ C hs finite roots pair S cell) (cell.centreSortBridge cell.centreLetterDataOld)
    (jCutCompEveryBridge hJ C hs finite roots pair S cell)
  have hpass := cell.cellSorts_conjLift cell.gradeLetterDataOld cell.centreLetterDataOld
    (jCutCompEvery hJ C hs finite roots pair S cell) (two_lt_two_pow hs)
    (jCutCompEvery_conjLiftNatural hJ C hs finite roots pair S cell)
  have F := (cell.cellPremisesOfBridges cell.gradeLetterDataOld cell.centreLetterDataOld
    (jCutCompEvery hJ C hs finite roots pair S cell) (two_lt_two_pow hs)
    (cell.gradeSortCode_selfPassMul' cell.gradeLetterDataOld)
    (jCutCompEvery_selfPassMul hJ C hs finite roots pair S cell)
    Bt (cell.cellSorts_sqPass cell.gradeLetterDataOld cell.centreLetterDataOld
      (jCutCompEvery hJ C hs finite roots pair S cell) (two_lt_two_pow hs) Bt hpass)
    (cell.oldCodes (two_lt_two_pow hs) (jCutCompEvery hJ C hs finite roots pair S cell)) rfl
    (cell.oldCodes_symm_of_bridges (two_lt_two_pow hs) (jCutCompEvery hJ C hs finite roots pair S cell) Bt
      (cells_twoPairSymm₂_cut hJ cells_gradeCentre_cores C hs finite roots pair S cell))).inputs
  exact cellCrossLaws cell _ F.Kp F.X F.sqE F.sqP F.sqPass F.symm F.Mt F.pinLinear
    (fun hlin hnat M => M.comm hlin hnat)

/-- **The opened words of the comparison codes on the cut range are that of the pair of wire twins of the two
probes.** -/
theorem cells_j_legs_words_base (hJ : CellsJCutCompData) :
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
            cell.JLegsWords BaseC :=
  fun _ _ _ _ _ _ _ _ _ _ => rfl

/-- **The opened words of the sub-codes of the comparison codes on the cut range are that of the pair of wire twins
of the two probes**: the sub-codes keep the words of the codes. -/
theorem cells_j_legs_words_diag (hJ : CellsJCutCompData)
    (hD :
      ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
            Σ' (kc : Fin 2 → ℕ) (Dd : ∀ j, RNatCell.CellDiagData cell (SCc (.comp j)).K (SCc (.comp j)).Pw (kc j))
              (_ : ∀ s' j (b b' : (BaseC s').code.H),
                passageBlock ((BaseC s').cable (BaseC (.comp j)).word) b b' *
                  ((BaseC (.comp j)).emb * ((VJc kc Dd) * ((VJc kc Dd))ᴴ) *
                    ((BaseC (.comp j)).emb)ᴴ) =
                ((BaseC (.comp j)).emb * ((VJc kc Dd) * ((VJc kc Dd))ᴴ) *
                    ((BaseC (.comp j)).emb)ᴴ) *
                  passageBlock ((BaseC s').cable (BaseC (.comp j)).word) b b'),
              Σ' (κ : ℂ) (_ : star κ = κ), ∀ j, (Dd j).κ = κ) :
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
            cell.JLegsWords DtD :=
  fun _ _ _ _ _ _ _ _ _ _ => rfl

/-- If a matrix `r` fixes the columns of `M`, it fixes the columns of `M * v`. -/
theorem cols_fixed_mul {A B C : Type} [Fintype A] [Fintype B] (r : Matrix A A ℂ) (M : Matrix A B ℂ)
    (v : Matrix B C ℂ) (h : ∀ x' y, ∑ x, r x' x * M x y = M x' y) (x' : A) (k : C) :
    ∑ x, r x' x * (M * v) x k = (M * v) x' k := by
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← h x' y, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm

/-- **The action by the legs of the chart of the host letters through `Λ` on sub-codes of the comparison codes on the
cut range is that by the legs of the chart** (Lemma 15.17): `ΛH ⊗ ΛH` fixes the columns of the comparison
code on the cut range (`rhat_cellLamH_jCutEmb_apply`), and the columns of a sub-code are combinations of them. -/
theorem cellsJLegsLam (hJ : CellsJCutCompData)
    (hD :
      ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
            Σ' (kc : Fin 2 → ℕ) (Dd : ∀ j, RNatCell.CellDiagData cell (SCc (.comp j)).K (SCc (.comp j)).Pw (kc j))
              (_ : ∀ s' j (b b' : (BaseC s').code.H),
                passageBlock ((BaseC s').cable (BaseC (.comp j)).word) b b' *
                  ((BaseC (.comp j)).emb * ((VJc kc Dd) * ((VJc kc Dd))ᴴ) *
                    ((BaseC (.comp j)).emb)ᴴ) =
                ((BaseC (.comp j)).emb * ((VJc kc Dd) * ((VJc kc Dd))ᴴ) *
                    ((BaseC (.comp j)).emb)ᴴ) *
                  passageBlock ((BaseC s').cable (BaseC (.comp j)).word) b b'),
              Σ' (κ : ℂ) (_ : star κ = κ), ∀ j, (Dd j).κ = κ)
    (hwD :
      ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
            cell.JLegsWords DtD) :
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
            (L : CrossLaws DtD),
            openedPointAction _ L (cell.cellLegsAct _ cell.jHostChartW HWc) =
              openedPointAction _ L (cell.cellLegsAct _ (cell.cellLamH ≫ cell.jHostChartW) HWc) := by
  intro q P Rp D s C hs finite roots pair _ _ S cell L
  refine (RNatCell.openedPointAction_legs_comp L cell.jHostChartW_actual cell.cellLamH_actual HWc fun j x' k => ?_).symm
  kernel_exact cols_fixed_mul (RNatCell.rhat cell (cell.cellLamH ⊗ₘ cell.cellLamH))
    (cell.jCutWordCode (hJ C hs finite roots pair S cell).Dm (hJ C hs finite roots pair S cell).n
      (hJ C hs finite roots pair S cell).h (hJ C hs finite roots pair S cell).hs).embR
    (by kernel_exact ((hD C hs finite roots pair S cell).2.1 j).v :
      Matrix (cell.jCutWordCode (hJ C hs finite roots pair S cell).Dm (hJ C hs finite roots pair S cell).n
      (hJ C hs finite roots pair S cell).h (hJ C hs finite roots pair S cell).hs).codeR.H
        (Fin ((hD C hs finite roots pair S cell).1 j)) ℂ)
    (fun x' y => RNatCell.rhat_cellLamH_jCutEmb_apply cell (hJ C hs finite roots pair S cell).Dm
      (hJ C hs finite roots pair S cell).n (hJ C hs finite roots pair S cell).h (hJ C hs finite roots pair S cell).hs
      x' y) x' k

end SymPlGH.Evaluation.Odd.Record
