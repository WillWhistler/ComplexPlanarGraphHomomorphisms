module

public import SymPlGH.Evaluation.Odd.Record.TurnValues
public import SymPlGH.Evaluation.Odd.Record.TextLegs
public import SymPlGH.Even.Direct.TwistZstarPositions
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryLifted
/-!
# The legs of the turn slots of the text

Lemma 14.36 and Section 14 (the position of a letter is the slot image of its start
variable under the product of the decorations on its path; the supports are pulled
back through the positions and lists of v, slot images of group words, which commute with phi_kappa), read in the
labelled frame of Section 14.

A turn slot of the text is read either at a reference, the image of the slot of the start of a reader variable under
the value at the lifts of a group word, or at an explicit word, a fixed slot of a typed reader (`TurnSlot`). At a point
read by the layout of the text:

* `LiftedLetters.start_eq_of_reads`: the slot of the start of a reader variable is the slot carried by its leg;
  `LiftedLetters.blocksOf_rdIdx_of_decodes`: at a tuple of blocks decoding into codes, that leg is the global slot of
  the code of the variable;
* `LiftedLetters.atomBlock_reader_eq_posLabel_of_start`: **the leg of a reference slot is the label of the position**
  of its group word at its start; `LiftedLetters.atomBlock_reader_lit`: the leg of an explicit slot is its block;
* `LiftedLetters.turnLegs`: **the legs of the turn slots commute with a Mal'tsev operation closed on the layout**, a
  reference slot by the label of its position, an explicit slot by its fixed block: the hypothesis `hturn` of
  `commutingLegs_of_agrees`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct
open SymPlGH.Evaluation.Summation (blocksOf)

attribute [local instance] Classical.propDecidable

/-- **The datum of a turn slot**: an explicit slot `i` of a typed reader `x`, or the group word `w` read at the start of
the reader variable `r`. -/
inductive TurnSlot {L : ExactFieldPresentation} (R : RecordDatum L) (K : ℕ) where
  | lit (x : Fin R.letters) (i : Fin (R.readerCount x))
  | ref (w : ℕ) (r : Fin K)

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (laws : R.Laws) {q : ℕ} (hq : R.slotWidth ≤ q) (E : Expr S [] []) {m : ℕ}
  (sel : Fin m ↪ Fin (Expr.arity E))
  (Φ : Finset R.sorts) (τ : H → Equiv.Perm (Σ s, Fin (R.slots s)))
  (tw : Fin (Fintype.card (T.OccVar E sel)) → H) (π : Fin (Fintype.card (T.OccVar E sel)) → Equiv.Perm R.sorts)
  (hτπ : ∀ f x, (τ (tw f) x).1 = π f x.1) (hπ : ∀ f s, π f s ∈ Φ ↔ s ∈ Φ)
  (G : Fin (Fintype.card (T.OccVar E sel)) → Set R.Perms)
  (hΦ : ∀ r, R.letterSort (T.rdLetter E sel r) ∈ Φ) (words : List GroupWordNode)

/-- **The leg of a reader variable at a tuple of blocks decoding into codes is the global slot of its code** (the
reading of a reader on one leg, Lemma 13.27 rule 3). -/
theorem blocksOf_rdIdx_of_decodes [R.PrincipalReaders] {d : ℕ} (code : R.Perms ↪ Fin d)
    {z : Fin (∑ j, T.textWidth laws hq E sel j) → Fin q} {cz : Fin m → Fin d}
    (hdec : SymPlGH.Evaluation.Summation.Decodes (T.textWidth laws hq E sel)
      (fun j => (RecordCodeLegs.ofSlots R hq laws).kindBlocks code (T.liftKindAt 1 E (sel j)).kindIndex) cz z)
    (r : Fin (Fintype.card (T.RdVar E sel))) :
    ∃ is : Fin (R.readerCount (T.rdLetter E sel r)), (cz (T.rdIdx E sel r)).val = is.val ∧
      blocksOf (T.textWidth laws hq E sel) z (T.rdIdx E sel r)
        (Fin.cast (T.textWidth_rd laws hq E sel r).symm ⟨0, Nat.one_pos⟩) =
          Fin.castLE hq (R.globalSlot ⟨R.letterSort (T.rdLetter E sel r), R.readerSlot _ is⟩) := by
  have hκ : Expr.kindShape (T.liftKindAt 1 E (sel (T.rdIdx E sel r))).kindIndex = .reader (T.rdLetter E sel r) := by
    rw [T.kindShape_kindIndex_liftKindAt, liftKindAt_rdIdx]
  obtain ⟨is, hw, hc, hb⟩ := kindBlocks_reader laws hq code hκ (hdec (T.rdIdx E sel r))
  refine ⟨is, hc, ?_⟩
  have e := hb ⟨0, Nat.one_pos⟩
  have e' : (Fin.cast hw.symm ⟨0, Nat.one_pos⟩ : Fin ((RecordCodeLegs.ofSlots R hq laws).kindWidth
      (T.liftKindAt 1 E (sel (T.rdIdx E sel r))).kindIndex)) =
      Fin.cast (T.textWidth_rd laws hq E sel r).symm ⟨0, Nat.one_pos⟩ := Fin.ext rfl
  rw [e'] at e
  exact e

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
