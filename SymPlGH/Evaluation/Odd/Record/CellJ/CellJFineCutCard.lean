module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJEndCutPassAt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacStandard

/-!
# The host carrier of the fine cut of the cell has `|S| |T|` coordinates (Section 15)

Lemma 15.17 (the host of the comparison code on the two fine strands), Section 15 (the Gram `|S| |T|` of the realized
host unit).

The host carrier of the fine cut is the carrier of the word `D_R D_L` of the two fine strands, whose coordinates are
the labels `T × S` of the two supports: `jFineCut_card_cHost`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The host carrier of the fine cut of the cell has `|S| |T|` coordinates.** -/
theorem jFineCut_card_cHost :
    Fintype.card Y.jFineCut.cHost.Y = cellVacSupport Y.M true * cellVacSupport Y.M false := by
  have e : Fintype.card Y.jFineCut.cHost.Y = Fintype.card (pair.leftSupport × pair.rightSupport) :=
    Fintype.card_congr (Equiv.refl _)
  rw [e, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
  rfl

/-- **The host carrier of the fine cut of the cell has `|S| |T|` coordinates**, with the supports of the pair. -/
theorem jFineCut_card_cHost_supports :
    Fintype.card Y.jFineCut.cHost.Y = pair.leftSupport.card * pair.rightSupport.card := by
  have e : Fintype.card Y.jFineCut.cHost.Y = Fintype.card (pair.leftSupport × pair.rightSupport) :=
    Fintype.card_congr (Equiv.refl _)
  rw [e, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
