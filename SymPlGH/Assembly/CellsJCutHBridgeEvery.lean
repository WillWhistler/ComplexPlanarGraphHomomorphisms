module

public import SymPlGH.Assembly.CellsJCutPlaceActions
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutHBridgeGlue
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutPair3Cable

/-!
# The product at the copied pair restricts at the copied pin at every cell (Lemma 15.17)

See Lemma 15.17.

At every cell, with the laws of the comparison code on the cut range from the inputs at the cell
(`cellsJCutLawInputs_of`), the product at the copied pair restricts at the copied pin (`cellsJCutHBridgeEvery`,
the premise `RNatCell.JCutHBridge` of `cellsJCutPlaceActions`), from `RNatCell.jCutSort_hbridge`: the cut range passes
through `r_(J,C)` on the pair (`jCutRange_pair3_keep`, from the reading of `Λ` at a fine cut and the idempotence of the
cut range), `r_(J,C)` followed by the realization of the word of the two probes is the cut cable of the passages of
the word of the code (`jCutPair3_hostCable`), and the code on the cut range passes the pins with the literal row at
the copied pair (`jCut_pinLiteral`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Assembly.OuterJoin

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The product at the copied pair restricts at the copied pin at every cell** (Lemma 15.17): the
compression of the passage of the form of the code on the cut range, contracted with the rows of the code at the
copied pin and with its columns, is the passage of the opened code scaled by `jCutPlaceScale`, contracted alike. -/
theorem cellsJCutHBridgeEvery :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.JCutHBridge (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).Dm
            (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).n
            (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).h
            (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).hs
            (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).hE (two_lt_two_pow hs)
            (cells_j_legs_words_old C hs finite roots pair S cell) := by
  intro q P Rp D s C hs finite roots pair _ _ S cell
  refine ⟨fun i => ?_⟩
  have hlaws := (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).h.2.1
  have hRR := hlaws.idem
  have hJP := cell.jCutRange_pair3_keep (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).Dm
    (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).hE cell.jCutLawInputsOf.c
    cell.jCutLawInputsOf.facts.hv
    hRR
  have hB := cell.jCutPair3_hostCable (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).Dm
    (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).n
    (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).h
    (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).hE cell.jCutLawInputsOf.c
    cell.jCutLawInputsOf.facts.hv
  have hL := fun k g u => cell.jCut_pinLiteral
    (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).Dm
    (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).n
    (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).h
    (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).hs
    (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).hE (two_lt_two_pow hs) i k g u
  exact cell.jCutSort_hbridge (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).Dm
    (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).n
    (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).h
    (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).hs
    (cellsJCutCompData_of cellsJCutLawInputs_of C hs finite roots pair S cell).hE (two_lt_two_pow hs) i
    (cells_j_legs_words_old C hs finite roots pair S cell i) hJP hB hL

end SymPlGH.Assembly.OuterJoin
