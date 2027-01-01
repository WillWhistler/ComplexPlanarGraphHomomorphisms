module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPremises

/-!
# The data of the codes at every cell

Lemma 15.17. At
every support pair of every two-power cyclic presentation of period `2 ^ s`, `1 < s`, with finite raw type and
conjugation roots, every charged support datum and every cell there, the data of the codes of the cell
(`CellCodeSourcesEvery`) give the codes of the verification component at every cell (`rnatCodesAtCells_of_every`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd

/-- **The data of the codes of every cell** (Lemma 15.17): at
every support pair of every two-power cyclic presentation of period `2 ^ s`, `1 < s`, with finite raw type and
conjugation roots, every charged support datum and every cell there, the data of the codes of the cell
(`RNatCell.CellCodeSources`). -/
def CellCodeSourcesEvery : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
        Nonempty (cell.CellCodeSources (two_lt_two_pow hs))

/-- **The codes of the verification component at every cell from the data of the codes of every cell**
(`rnatCodesAtCells_of_sources`). -/
theorem rnatCodesAtCells_of_every (h : CellCodeSourcesEvery) : RNatCodesAtCells :=
  rnatCodesAtCells_of_sources h

end SymPlGH.Evaluation.Odd.Record
