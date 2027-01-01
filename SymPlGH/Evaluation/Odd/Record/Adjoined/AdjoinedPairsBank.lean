module

public import SymPlGH.Evaluation.Odd.Fine.PairCharts
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresent

/-!
# The passage of pairs of slots through a word is a member (Lemmas 13.19 and 15.17)

Lemma 15.17 (the pairs of the later codes pass back through the cell words of the earlier
ones), Lemma 13.19 (crossings extend to words by cabling: the passage of a cable is the successive passage of
its codes).

For codes of two sorts and letters placed on a palette (`PaletteFrameData`) whose codes pass the letters by members
(`SlotPassesBank`), the passage of one pair of slots through a word (`slotPairPass`) and of `n` pairs
(`slotPairsPass`) are members at the charts of the pairs and of the word:

* `PaletteFrameData.slotPairPass_bank`: the cable of the passages of the two sorts;
* `PaletteFrameData.slotPairsPass_bank`: the first pair, then the others, by induction.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct
open SymPlGH.Evaluation.Odd.Codes (slotPairPass slotPairsPass)
open scoped Kronecker

namespace PaletteFrameData

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr} {F : CodeFamily Bool}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (D : PaletteFrameData Pal F Y)
  {P : ∀ a, F.Carrier (Y a)}

/-- **The passage of a pair of slots through a word is a member**: the cable of the passages of its two slots. -/
theorem slotPairPass_bank (hP : D.SlotPassesBank P) (w : Word L) :
    slotPairPass (wordCar P w) ∈ Pal.currentCodeMapBank (Fin.append D.pairShores (D.palShores w))
      (Fin.append (D.palShores w) D.pairShores) (Fin.append D.pairCurrents (D.palCurrents w))
      (Fin.append (D.palCurrents w) D.pairCurrents)
      (orderedProductChart D.pairChart (D.palChart w)) (orderedProductChart (D.palChart w) D.pairChart) :=
  Pal.currentCodeMapBank_orderedCable (D.codeIso false) (D.codeIso true) (D.pal_iso w)
    ((wordCar P w).pass false) ((wordCar P w).pass true) (D.codeWire false) (D.codeWire true)
    (D.slotWordPass_bank hP w false) (D.slotWordPass_bank hP w true)

/-- **The passage of `n` pairs of slots through a word is a member**: the first pair, then the others; no pair is
the identity of the word. -/
theorem slotPairsPass_bank (hP : D.SlotPassesBank P) (w : Word L) : ∀ n : ℕ,
    slotPairsPass (wordCar P w) n ∈ Pal.currentCodeMapBank (Fin.append (D.pairsShores n) (D.palShores w))
      (Fin.append (D.palShores w) (D.pairsShores n)) (Fin.append (D.pairsCurrents n) (D.palCurrents w))
      (Fin.append (D.palCurrents w) (D.pairsCurrents n))
      (orderedProductChart (D.pairsChart n) (D.palChart w)) (orderedProductChart (D.palChart w) (D.pairsChart n))
  | 0 => by
    have h₁ := bank_emptyInputLeft (D.pairsShores 0) (D.pairsCurrents 0) (D.pal_wire w)
    have h := Pal.currentCodeMapBank_recastCuts h₁ rfl (Nat.add_zero _) rfl
      (append_emptyRight (D.pairsShores 0) (D.palShores w)) rfl
      (append_emptyRight (D.pairsCurrents 0) (D.palCurrents w)) (Equiv.refl _) (Equiv.prodPUnit _) rfl
      (chart_emptyRight (D.palChart w))
    have k := Pal.currentCodeMapBank_recastCuts h rfl rfl rfl rfl rfl rfl
      ((pairsNilEquiv F).prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr (pairsNilEquiv F)) rfl rfl
    have e : slotPairsPass (wordCar P w) 0 = (((1 : Matrix (wordTy Y w) (wordTy Y w) ℂ).submatrix id
        (Equiv.punitProd _)).submatrix (Equiv.prodPUnit _) id).submatrix ((Equiv.refl _).prodCongr (pairsNilEquiv F))
        ((pairsNilEquiv F).prodCongr (Equiv.refl _)) := by
      ext ⟨y, f⟩ ⟨f', y'⟩
      simp [slotPairsPass, Matrix.one_apply]
    rw [e]
    exact k
  | n + 1 => by
    have two := Pal.currentCodeMapBank_orderedCable D.pairChart_iso (D.pairsChart_iso n) (D.pal_iso w)
      (slotPairPass (wordCar P w)) (slotPairsPass (wordCar P w) n) D.pairChart_wire (D.pairsChart_wire n)
      (D.slotPairPass_bank hP w) (slotPairsPass_bank hP w n)
    exact Pal.currentCodeMapBank_recastCuts two rfl rfl rfl rfl rfl rfl
      ((Fin.consEquiv fun _ : Fin (n + 1) => F.X false × F.X true).symm.prodCongr (Equiv.refl _))
      ((Equiv.refl _).prodCongr (Fin.consEquiv fun _ : Fin (n + 1) => F.X false × F.X true).symm) rfl rfl

end PaletteFrameData

end SymPlGH.Evaluation.Odd.Fine
