module

public import SymPlGH.Assembly.SolutionOpenWired
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadersActionScaled
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutScale
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegsChart
public import SymPlGH.Assembly.Notation

/-!
# The adjoint slices of the scaled legs at every cell have an actual coaction (Lemma 15.17)

Section 15 (the reader and its adjoint are actual; the special-product scale of the
action of `J` by the two legs; the scales are values of the field).

At every cell the action of the coordinates of the comparison codes by the legs of the chart of the host letters,
scaled by `κ · jCutScale` with `κ = 1`, has adjoint slices with an actual coaction (`cellsJLegs_actualAdj`, the
premise `hadj` of `cellsJLegs_gram_of`): the chart is actual (`jHostChartW_actual`) and the scale is a real value of
a nonzero element of the field (`jCutScale_field`, `jCutScale_star`), so `scaledLegs_actualAdj` applies.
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

/-- **The adjoint slices of the scaled legs at every cell have an actual coaction** (Section 15):
the premise `hadj` of `cellsJLegs_gram_of`. -/
theorem cellsJLegs_actualAdj :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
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
            (pairPinChart D (2 ^ s) j)) := by
  intro q P Rp D s C hs finite roots pair _ _ S cell L j
  have hκ : (cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 = 1 := by kernel_refl
  have hJ := RNatCell.jCutScale_field (jCutDataEvery C hs finite roots pair S cell)
  cases hJ with
  | intro t htt =>
    cases htt with
    | intro ht hte =>
      have hcF : ∃ t : D.presentation.field.K, t ≠ 0 ∧
          D.presentation.field.complexEmbedding t = (cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc :=
        ⟨t, ht, by rw [hκ, one_mul]; exact hte⟩
      have hcR : star ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) =
          (cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc := by
        rw [hκ, one_mul]; exact RNatCell.jCutScale_star _
      kernel_exact RNatCell.scaledLegs_actualAdj L HWc _ cell.jHostChartW_actual hcF hcR j

end SymPlGH.Assembly.OuterJoin
