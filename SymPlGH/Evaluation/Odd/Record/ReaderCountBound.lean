module

public import SymPlGH.Evaluation.Odd.Record.Datum

/-!
# The number of readers of a letter is bounded by the number of slot permutations

Lemma 15.17: the readers of a letter are the tuples of slots of the distinct sorts of its legs.

* `RecordDatum.card_slotTuples_le_perms`: the slot tuples of distinct sorts inject into the slot permutations;
* `RecordDatum.readerCount_le_of_code`: every reader count is at most the size of an alphabet coding the slot
  permutations.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace RecordDatum

/-- **The slot tuples of distinct sorts inject into the slot permutations**: a tuple `x` over the distinct sorts of
`w` goes to the permutation that is the transposition `(0 x_t)` at the sort of each leg `t` and the identity at the
other sorts. -/
theorem card_slotTuples_le_perms (w : List R.sorts) (hw : w.Nodup) :
    Fintype.card ((t : Fin w.length) → Fin (R.slots (w.get t))) ≤ Fintype.card R.Perms := by
  classical
  let ix : (s : R.sorts) → s ∈ w → Fin w.length := fun s h => ⟨w.idxOf s, List.idxOf_lt_length_iff.2 h⟩
  have hix : ∀ s h, w.get (ix s h) = s := fun s h => List.getElem_idxOf (List.idxOf_lt_length_iff.2 h)
  let gx : ((t : Fin w.length) → Fin (R.slots (w.get t))) → (s : R.sorts) → s ∈ w → Fin (R.slots s) :=
    fun x s h => Fin.cast (congrArg R.slots (hix s h)) (x (ix s h))
  let f : ((t : Fin w.length) → Fin (R.slots (w.get t))) → R.Perms := fun x s =>
    if h : s ∈ w then Equiv.swap ⟨0, Fin.pos (gx x s h)⟩ (gx x s h) else 1
  have hf : ∀ x s (h : s ∈ w) (p : 0 < R.slots s), f x s ⟨0, p⟩ = gx x s h := by
    intro x s h p
    simp only [f, h, ↓reduceDIte]
    exact Equiv.swap_apply_left _ _
  refine Fintype.card_le_of_injective f fun x x' hxx => ?_
  funext t
  have ht : w.get t ∈ w := List.get_mem w t
  have hp : 0 < R.slots (w.get t) := Fin.pos (x t)
  have e : gx x (w.get t) ht = gx x' (w.get t) ht := by
    rw [← hf x _ ht hp, ← hf x' _ ht hp, hxx]
  have e' : x (ix _ ht) = x' (ix _ ht) := Fin.cast_injective _ e
  have hi : ix (w.get t) ht = t := Fin.ext (List.Nodup.idxOf_getElem hw t.val t.isLt)
  have key : ∀ u, u = t → x u = x' u → x t = x' t := by
    rintro u rfl h
    exact h
  exact key _ hi e'

/-- **Every reader count is at most the size of an alphabet coding the slot permutations**: the readers inject into
the tuples of slots of the distinct sorts of their legs, these into the slot permutations
(`card_slotTuples_le_perms`), and these into the alphabet by the code. -/
theorem readerCount_le_of_code {d : ℕ} (code : R.Perms ↪ Fin d) (a : Fin R.letters) : R.readerCount a ≤ d := by
  classical
  have h1 := Fintype.card_le_of_injective _ (R.readerSys a).legs_injective
  rw [Fintype.card_fin] at h1
  have h2 := R.card_slotTuples_le_perms (R.readerSys a).w (R.readerSys a).w_nodup
  have h3 := Fintype.card_le_of_injective code code.injective
  rw [Fintype.card_fin] at h3
  exact h1.trans (h2.trans h3)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
