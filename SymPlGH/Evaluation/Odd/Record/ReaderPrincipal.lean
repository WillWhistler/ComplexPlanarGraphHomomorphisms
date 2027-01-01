module

public import SymPlGH.Evaluation.Odd.Record.ComplexDatum
public import SymPlGH.Evaluation.Odd.Record.LegRoot
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLegs

/-!
# Readers read at their principal slots

Lemma 15.17 (the readers of a letter are the tuples of slots of the sorts of its reader
word, permuted coordinatewise), Lemma 12.7.

A reader system reads its readers on the legs of a word of distinct sorts. At a leg `t` every slot of the sort of `t`
is read by some reader (`ReaderSystem.exists_legs_eq`), unless there are no readers while that sort has slots. A
reader system is *on its principal slots* when it reads one leg, the principal slot of every reader is its value on
that leg, and the principal slot of the reader `i` is the slot `i` of the sort of the letter
(`ReaderSystem.OnPrincipal`): the readers at the slots of one sort (`ReaderSystem.onPrincipal_ofSort`), the setting of
the even lifts.

* `ReaderSystem.exists_legs_eq`: **every slot of the sort of a leg is read at that leg**;
* `ReaderSystem.OnPrincipal`, `ReaderSystem.OnPrincipal.sigma_legs`, `ReaderSystem.OnPrincipal.pos_n`,
  `ReaderSystem.OnPrincipal.n_eq`: the principal slot on a leg, as a slot of the sort of the letter, the slot of the
  number of the reader;
* `RecordDatum.PrincipalReaders`, `ComplexRecordData.principalReaders_lift`: every letter of the datum reads its
  principal slots, as at the lift of complex record data;
* `RecordDatum.readerCount_eq_slots`, `RecordDatum.readerSlot_val`, `RecordDatum.readerSlot_eq_cast`: there the
  readers of a letter are the slots of its sort;
* `ReaderSystem.OnPrincipal.sigma_legs_of`, `ofSlots_atomBlock_principal`: the block of a reader on the slot legs is
  then the global number of its principal slot.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace ReaderSystem

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {s₀ : σ}

/-- **Every slot of the sort of a leg is read at that leg**, when there is a reader or the sort has no slot: the legs
of the readers are all the tuples of slots of the reader word. -/
theorem exists_legs_eq (S : ReaderSystem slots s₀) (t : Fin S.w.length) (hn : 0 < S.n ∨ slots (S.w.get t) = 0)
    (l : Fin (slots (S.w.get t))) : ∃ i, S.legs i t = l := by
  rcases hn with hn | hn
  · obtain ⟨i, hi⟩ := S.legs_surjective (Function.update (S.legs ⟨0, hn⟩) t l)
    exact ⟨i, by rw [hi]; simp⟩
  · exact absurd l.isLt (by omega)

/-- **A reader system on its principal slots**: the readers are read on one leg, of the sort of the letter, at their
principal slots, and the principal slot of a reader is the slot of its number: the readers are the slots of that
sort. -/
structure OnPrincipal (S : ReaderSystem slots s₀) : Prop where
  length_w : S.w.length = 1
  leg : ∃ t : Fin S.w.length, S.w.get t = s₀ ∧ ∀ i, (S.legs i t : ℕ) = S.principal i
  bij : Function.Bijective S.principal
  principal_val : ∀ i, (S.principal i : ℕ) = i

/-- The readers at the slots of one sort are on their principal slots. -/
theorem onPrincipal_ofSort (slots : σ → ℕ) (s : σ) : (ReaderSystem.ofSort slots s).OnPrincipal :=
  ⟨rfl, ⟨⟨0, Nat.zero_lt_one⟩, rfl, fun _ => rfl⟩, Function.bijective_id, fun _ => rfl⟩

/-- **The slot of a reader on the principal leg is its principal slot.** -/
theorem OnPrincipal.sigma_legs {S : ReaderSystem slots s₀} {t : Fin S.w.length} (ht : S.w.get t = s₀)
    (hl : ∀ i, (S.legs i t : ℕ) = S.principal i) (i : Fin S.n) :
    (⟨S.w.get t, S.legs i t⟩ : Σ s, Fin (slots s)) = ⟨s₀, S.principal i⟩ := by
  refine Sigma.ext ht ?_
  exact (Fin.heq_ext_iff (congrArg slots ht)).mpr (hl i)

/-- **The slot of a reader on its leg is its principal slot**, for a reader system on its principal slots. -/
theorem OnPrincipal.sigma_legs_of {S : ReaderSystem slots s₀} (h : S.OnPrincipal) (t : Fin S.w.length) (i : Fin S.n) :
    (⟨S.w.get t, S.legs i t⟩ : Σ s, Fin (slots s)) = ⟨s₀, S.principal i⟩ := by
  obtain ⟨t₀, ht, hl⟩ := h.leg
  have e : t = t₀ := Fin.ext (by have h1 := h.length_w; have h2 := t.isLt; have h3 := t₀.isLt; omega)
  subst e
  exact OnPrincipal.sigma_legs ht hl i

/-- **A reader system on its principal slots has one reader for each slot of the sort of the letter.** -/
theorem OnPrincipal.n_eq {S : ReaderSystem slots s₀} (h : S.OnPrincipal) : S.n = slots s₀ := by
  simpa using Fintype.card_congr (Equiv.ofBijective _ h.bij)

/-- A reader system on its principal slots has a reader when the sort of the letter has a slot. -/
theorem OnPrincipal.pos_n {S : ReaderSystem slots s₀} (h : S.OnPrincipal) (hs : 0 < slots s₀) : 0 < S.n := by
  obtain ⟨i, -⟩ := h.bij.2 ⟨0, hs⟩
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt

end ReaderSystem

/-- **Every letter of the datum reads its principal slots** (the readers at the slots of one sort, as at every datum
with the default reader systems). -/
class RecordDatum.PrincipalReaders {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) :
    Prop where
  onPrincipal : ∀ a, (R.readerSys a).OnPrincipal

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) [R.PrincipalReaders]

/-- At a datum reading its principal slots a letter has one reader for each slot of its sort. -/
theorem readerCount_eq_slots (a : Fin R.letters) : R.readerCount a = R.slots (R.letterSort a) :=
  (PrincipalReaders.onPrincipal a).n_eq

/-- At a datum reading its principal slots the principal slot of the reader `i` is the slot `i`. -/
@[simp] theorem readerSlot_val (a : Fin R.letters) (i : Fin (R.readerCount a)) : (R.readerSlot a i : ℕ) = i :=
  (PrincipalReaders.onPrincipal a).principal_val i

/-- The principal slot of a reader is the slot of its number. -/
theorem readerSlot_eq_cast (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.readerSlot a i = Fin.cast (R.readerCount_eq_slots a) i :=
  Fin.ext (R.readerSlot_val a i)

/-- At a datum reading its principal slots, a slot permutation moves the number of a reader as it moves the slot of
that number of the sort of the letter. -/
theorem readerAct_val (g : R.Perms) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    (R.readerAct g a i : ℕ) = (g (R.letterSort a) (R.readerSlot a i) : ℕ) := by
  rw [← R.readerSlot_act, R.readerSlot_val]

end RecordDatum

/-- The datum of complex record data, with the default reader systems, reads its principal slots. -/
instance ComplexRecordData.principalReaders_lift (C : ComplexRecordData)
    (L : PlanarCounting.Statement.ExactFieldPresentation) (f : ℂ → L.K) (conj : L.K →+* L.K) :
    (C.lift L f conj).PrincipalReaders :=
  ⟨fun a => ReaderSystem.onPrincipal_ofSort C.slots (C.letterSort a)⟩

section Blocks

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {q d : ℕ}

/-- **The block of a reader on the slot legs is the global number of its principal slot**, at a datum whose letters
read their principal slots (one leg per reader). -/
theorem ofSlots_atomBlock_principal [R.PrincipalReaders] (hq : R.slotWidth ≤ q) (laws : R.Laws)
    (code : R.Perms ↪ Fin d) (x : Fin R.letters) (v : Fin d) (hv : v.val < R.readerCount x) :
    (RecordCodeLegs.ofSlots R hq laws).atomBlock code (.reader x) v =
      some (fun _ => Fin.castLE hq (R.globalSlot ⟨R.letterSort x, R.readerSlot x ⟨v.val, hv⟩⟩)) := by
  simp only [RecordCodeLegs.atomBlock, hv, ↓reduceDIte]
  refine congrArg some (funext fun t => ?_)
  exact congrArg (fun z => Fin.castLE hq (R.globalSlot z))
    ((RecordDatum.PrincipalReaders.onPrincipal x).sigma_legs_of t _)

end Blocks

end SymPlGH.Evaluation.Odd.Record
