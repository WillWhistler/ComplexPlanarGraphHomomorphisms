module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJCutPairLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodesParts

/-!
# The comparison codes on the cut range are the comparison code of the cell (Lemma 15.17)

Lemma 15.17 (the comparison code `J = (D ⊗ D) J′` on the pair of host letters),
Lemma 15.17.

* `CellsJCutCompData`: a choice of the laws of the comparison code on the cut range at every cell;
* `JCutCompData.comp_leftCode_code`: the code of a comparison code on the cut range at its left letters is the code
  of the comparison code on the cut range;
* `JCutCompData.jCutCodesAtD`, `cellsJCutCodesAtD_cut`: **at the codes of the cell with the comparison codes on the cut
  range on any sub-codes, the comparison codes at the sorts are pin-summed sub-codes of the comparison code of the
  cell**, at one cell and at every cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes

/-- **A choice of the laws of the comparison code on the cut range at every cell** of every framed cyclic
presentation of period `2 ^ s`, `1 < s`, with finite raw type and conjugation roots (Lemma 15.17). -/
abbrev CellsJCutCompData : Type 1 :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (_ : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
        cell.JCutCompData

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {Y : RNatCell S C finite}

/-- **At the codes of the cell with comparison codes on the cut range on any sub-codes, the comparison codes at the
sorts are pin-summed sub-codes of the comparison code of the cell** (Lemma 15.17). -/
theorem JCutCompData.jCutCodesAtD (J : Y.JCutCompData) (hper : 2 < period) {comp : Fin 2 → CellSortCode Y}
    (hc : comp = J.comp) (kc : Fin 2 → ℕ) (Dd : ∀ j, CellDiagData Y (comp j).K (comp j).Pw (kc j)) :
    Y.JCutCodesAtD (Y.oldSortsLeftD hper comp kc Dd) := by
  subst hc
  exact ⟨J.Dm, J.n, J.h, J.hs, J.hE, fun j => ⟨kc j, Dd j, rfl⟩⟩

end RNatCell

/-- **At every cell, with the comparison codes on the cut range on any sub-codes, the comparison codes at the sorts
are pin-summed sub-codes of the comparison code of the cell** (Lemma 15.17). -/
theorem cellsJCutCodesAtD_cut
    (hJ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (_ : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.JCutCompData)
    {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
    (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (kc : Fin 2 → ℕ) (Dd : ∀ j, RNatCell.CellDiagData cell (jCutCompEvery hJ C hs finite roots pair S cell j).K
      (jCutCompEvery hJ C hs finite roots pair S cell j).Pw (kc j)) :
    cell.JCutCodesAtD (cell.oldSortsLeftD (two_lt_two_pow hs) (jCutCompEvery hJ C hs finite roots pair S cell) kc Dd) :=
  (hJ C hs finite roots pair S cell).jCutCodesAtD (two_lt_two_pow hs)
    (jCutCompEvery_apply hJ C hs finite roots pair S cell) kc Dd

end SymPlGH.Evaluation.Odd.Record
