module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMulField
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLegs

/-!
# The labelled readers in the member frame of a merged frame

Lemma 13.19 (opened points: the coaction of a reader puts the point of the letter on a new
leg merged into the slot of the reader), Lemmas 15.19 and 15.16
(the reader `ρ_c` of a letter at the line coordinate `c`).

The labelled reader of a letter `a` (the field `rd` of `PhysicalClosure`, for the code legs on the slots) is
realized by the physical coaction `mergedRdMat`: the letter is read at a line coordinate `c` of the sort of `a` by
`ρ_c`, and `c` is put on a new line at the end of the block. Merged into the place `j` of its leg, the new line
multiplies the opened reference on the right by the image of `c` at `j`, which is the reader
`Θ_j = Σ_c R_{γ_j(c)} ⊗ ρ_c` applied after the opening (`mergedTBO_rd`).

For a slot resolution these are `slotRdMat` and `slotTBO_rd` (`slotRdMat_eq`, by `rfl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily PhysicalFrame SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} (D : RecordDatum L)

/-- The legs of a block without its last leg. -/
def TypedLegs.initSnoc {q : ℕ} {σ : Type} {legSet : σ → Finset (Fin q)} {p : ℕ} {τ : Fin p → σ} {s : σ}
    (w : TypedLegs legSet (Fin.snoc τ s : Fin (p + 1) → σ)) : TypedLegs legSet τ :=
  ⟨Fin.init w.1, fun l => by simpa [Fin.init] using w.2 l.castSucc⟩

section Merged

variable {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s)

end Merged

section Copy

variable (F : CodeFamily D.sorts) {n : ℕ} {sort : Fin (n + 2) → D.sorts} (R : F.SlotResolution sort D.rdim)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s)

local notation "S" => R.slotReaders full

end Copy

end SymPlGH.Evaluation.Odd.Record
