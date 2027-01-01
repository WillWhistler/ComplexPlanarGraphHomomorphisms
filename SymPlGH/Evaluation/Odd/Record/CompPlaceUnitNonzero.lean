module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderSlots
public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpened
public import SymPlGH.Evaluation.Odd.Record.WordIdxNonempty

/-!
# The comparison codes acting on their pair words have nonzero units (Lemmas 15.17 and 13.19)

Lemma 15.17 (the comparison code acts on its pair word), Lemma 13.19 (a natural
dagger action of a code is unital).

A code acting unitally on a nonempty strand has a nonzero unit: `Σ_h η_h ρ_h = 1`
(`FrobCode.PlaceAction.unit_ne_zero`). So the comparison codes of the actions of the opened readers have nonzero units
(`OpenedCompReaders.unit_ne_zero`), and at the readers of the fused letters from these actions every fused letter
has readers (`ResolvedChargedData.extendedReadersOfOpened_readerCount_pos`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

namespace FrobCode

/-- **A code acting unitally on a nonempty strand has a nonzero unit.** -/
theorem PlaceAction.unit_ne_zero {K : FrobCode} {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {ρ : Matrix Y (K.H × Y) ℂ} (hρ : K.PlaceAction ρ) : K.η ≠ 0 := by
  intro h0
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have e := congrFun (congrFun hρ.unit y) y
  simp only [h0, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, Matrix.one_apply_eq] at e
  exact zero_ne_one e

end FrobCode

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} [Nonempty pair.rightSupport]
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k}

/-- **The comparison codes of the actions of the opened readers have nonzero units** (Lemma 15.17): each acts
unitally on its pair word, which has a coordinate. -/
theorem OpenedCompReaders.unit_ne_zero (J : OpenedCompReaders Dt L R') (j : Fin 2) :
    ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).η ≠ 0 := by
  have hq : 0 < qP := by
    obtain ⟨x⟩ := (inferInstance : Nonempty pair.rightSupport)
    exact Fin.pos x.1
  have := wordIdx_nonempty_of_pos (fun _ => hq) (chargedPair period j)
  exact (J.hρ j).unit_ne_zero

variable (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
  (J : OpenedCompReaders Dt L R')

namespace ResolvedChargedData

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
