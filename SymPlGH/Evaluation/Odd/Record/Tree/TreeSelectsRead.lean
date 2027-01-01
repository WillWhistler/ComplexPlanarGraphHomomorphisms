module

public import SymPlGH.Evaluation.Odd.Record.InsertPass
public import SymPlGH.Evaluation.Odd.Record.ReadPassFixed

/-!
# The tree states read on every letter lie in their selected pieces

Lemma 15.24 (`P_U u = u`: the product of the piece projections fixes the tree state
`u`), Lemma 15.17 (the projection onto the piece at reader slot `i` is the reader `Θ_i`).

At a tree state without grows read on every letter (`readAll`), the piece at every position is the piece of its
letter at the slot of the final reader there (`treeSel_readAll`), and that reader fixes the tree state
(`posReader_termX_flat`). The projection onto a word of pieces is the cut by `e` times the product of the readers at
the slots of its pieces (`atUnit_pieceProj`), and the cut commutes with the readers. So at every verification datum
the projection onto the selected pieces fixes the tree state cut by `e` (`treeSelects_readAll`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open Bend

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **A product of readers each fixing a map fixes it.** -/
theorem selL_mul_of_fix (w : List (Fin R.letters)) {Y : Type}
    {X : Matrix (R.Reg × WordIdx R.letterDim w) Y L.K} :
    ∀ ps : List (ℕ × ℕ), (∀ p ∈ ps, R.posReader laws w p.1 p.2 * X = X) → R.selL laws w ps * X = X
  | [], _ => by rw [R.selL_nil, Matrix.one_mul]
  | p :: ps, h => by
    rw [R.selL_cons, Matrix.mul_assoc, selL_mul_of_fix w ps fun q hq => h q (List.mem_cons_of_mem _ hq),
      h p List.mem_cons_self]

end RecordDatum

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- The positions of a word of pieces carry the reader slots of its pieces. -/
theorem mem_pieceSlots : ∀ {U : List (Fin V.pieces)} {x : ℕ × ℕ}, x ∈ V.pieceSlots U →
    ∃ (q : ℕ) (hq : q < U.length), x = (q, (V.slotOf U[q] : ℕ))
  | [], x, hx => by simp [pieceSlots] at hx
  | p :: U, x, hx => by
    simp only [pieceSlots, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := mem_pieceSlots hy
      refine ⟨q + 1, by simp only [List.length_cons]; omega, ?_⟩
      simp only [List.getElem_cons_succ, Prod.mk.injEq, and_true]
      omega

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
