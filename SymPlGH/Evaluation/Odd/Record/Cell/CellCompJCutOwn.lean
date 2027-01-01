module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJCut
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodesJ

/-!
# Comparison codes on the cut range are those of a choice of their laws (Lemma 15.17)

See Lemma 15.17.

* `RNatCell.cutComp_iff`: comparison codes are on the cut range (`RNatCell.CutComp`) exactly when they are the
  comparison codes of a choice of the laws of the code on the cut range (`JCutCompData.comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

/-- **Comparison codes are on the cut range exactly when they are those of a choice of the laws of the code on the cut
range** (Lemma 15.17). -/
theorem RNatCell.cutComp_iff (cell : RNatCell S C finite) (comp : Fin 2 → RNatCell.CellSortCode cell) :
    cell.CutComp comp ↔ ∃ J : cell.JCutCompData, comp = J.comp :=
  ⟨fun ⟨Dm, n, h, hs, hE, hc, e⟩ => ⟨{ Dm := Dm, n := n, h := h, hE := hE, hs := hs, comm := hc }, e⟩,
    fun ⟨J, e⟩ => ⟨J.Dm, J.n, J.h, J.hs, J.hE, J.comm, e⟩⟩

/-- **The comparison codes of a choice of the laws of the code on the cut range are on the cut range.** -/
theorem RNatCell.JCutCompData.cutComp {cell : RNatCell S C finite} (J : cell.JCutCompData) : cell.CutComp J.comp :=
  (cell.cutComp_iff J.comp).mpr ⟨J, rfl⟩

end SymPlGH.Evaluation.Odd.Record
