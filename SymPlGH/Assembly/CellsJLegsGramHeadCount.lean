module

public import SymPlGH.Assembly.CellsJLegsGramHead
public import SymPlGH.Assembly.CellsJWholeHeads
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadPinTrace
public import SymPlGH.Assembly.Notation

/-!
# The Gram of the slices of the scaled legs at every cell from the count of the head at the copied pin
(Lemma 15.17)

Lemma 15.17 (the count of the points, the head of the relative unit at the
copied point pair, and the sizes of the pieces), Section 15 (the head pin blocks).

At every cell and pair take the column `e_o` of the relative unit at the copied point pair. Its action is the head
`F_o = B(o, o) ⊗ 1` (`cellsJ_head_eq_relUnit`), whose trace is `|S| |T|` (`cellHeadPin_trace`). So the count
`d_B tr(P L_(e_o)) = |S| |T|`, with `P` the projection off the kernel of the slices and `L_(e_o)` the left
multiplication by `e_o`, is the premise `hhead` of `cellsJLegs_gram_of_head` with `e = e_o`: the Gram of the slices is
`d_B` times `P` (`cellsJLegs_gram_of_headCount`). No relation between `P` and `L_(e_o)` is assumed.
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
open SymPlGH.Even.Record (pointReaders)
open scoped Kronecker
open SymPlGH.Evaluation.Odd (OddSupportPair)

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD Notation.HWc Notation.cSc SymPlGH.Notation.Lp Notation.cwD Notation.ActC
  SymPlGH.Notation.KJ Notation.QJ Notation.eo

/-- **The trace of a head beside `1`**: `tr(A ⊗ 1) = q tr A` on `Fin q × Unit`. -/
theorem trace_kron_one_finUnit {n : Type} [Fintype n] (q : ℕ) (A : Matrix n n ℂ) :
    (A ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)).trace = A.trace * q := by
  rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one]

/-- **The Gram of the slices of the scaled legs at every cell is `d_B` times the projection off its kernel, from the
count of the head at the copied pin** (Lemma 15.17): from the actuality of the adjoint coaction of the
slices (`hadj`), their place actions (`hρ`), and at each pair the count `d_B tr(P L_(e_o)) = |S| |T|` of the column
`e_o` of the relative unit at the copied point pair (`hcount`). -/
theorem cellsJLegs_gram_of_headCount
    (hadj : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2),
        (fun (cy : (DtD (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters (2 ^ s)) => q)
            (chargedPair (2 ^ s) j)) y => (placeSlice (openedPointAction DtD L ActC j) cy.1)ᴴ cy.2 y) ∈
          (Lp).currentCodeMapBank
          (shores (cwD (chargedPair (2 ^ s) j)))
          (Fin.append (shores (openedKeptWord D (2 ^ s) (DtD (RNatSort.comp j)).word))
            (shores (cwD (chargedPair (2 ^ s) j))))
          (currents (cwD (chargedPair (2 ^ s) j)))
          (Fin.append (currents (openedKeptWord D (2 ^ s) (DtD (RNatSort.comp j)).word))
            (currents (cwD (chargedPair (2 ^ s) j))))
          (pairPinChart D (2 ^ s) j)
          (orderedProductChart (openedKeptChart S (DtD (RNatSort.comp j)).word * (DtD (RNatSort.comp j)).emb)
            (pairPinChart D (2 ^ s) j)))
    (hρ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2),
        ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp j))).PlaceAction (openedPointAction DtD L ActC j))
    (hcount : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2),
        (cell.hostDB : ℂ) *
          ((kerProj (famGramCols (placeSlice (openedPointAction DtD L ActC j))) : Matrix (KJ j).H (KJ j).H ℂ) *
            frobeniusLeftAction (KJ j).m (Matrix.of fun h (_ : Unit) => (eo j) h)).trace =
          (pair.rightSupport.card : ℂ) * pair.leftSupport.card) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2),
        famGram (placeSlice (openedPointAction DtD L ActC j)) =
          (cell.hostDB : ℂ) • kerProj (famGramCols (placeSlice (openedPointAction DtD L ActC j))) := by
  refine cellsJLegs_gram_of_head hadj hρ ?_
  intro q P Rp D s C hs finite roots pair _ _ S cell L j
  have hF := cellsJ_head_eq_relUnit hρ C hs finite roots pair S cell L j (RNatCell.cellPairPt S)
  have htr : (∑ h, (eo j) h • QJ j h).trace =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card := by
    rw [← hF, trace_kron_one_finUnit, RNatCell.cellHeadPin_trace]
    obtain ⟨x⟩ := (inferInstance : Nonempty pair.rightSupport)
    have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos x.1).ne'
    field_simp
  have hST : (pair.rightSupport.card : ℂ) * pair.leftSupport.card ≠ 0 := by
    obtain ⟨x⟩ := (inferInstance : Nonempty pair.rightSupport)
    obtain ⟨y⟩ := (inferInstance : Nonempty pair.leftSupport)
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨x.1, x.2⟩))
      (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨y.1, y.2⟩))
  refine ⟨eo j, ?_, ?_⟩
  · kernel_exact htr.trans (hcount C hs finite roots pair S cell L j).symm
  · intro h0
    kernel_exact hST (htr.symm.trans h0)

end SymPlGH.Assembly.OuterJoin
