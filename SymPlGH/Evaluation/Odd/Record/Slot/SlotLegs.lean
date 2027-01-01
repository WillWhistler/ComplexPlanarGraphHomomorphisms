module

public import SymPlGH.Evaluation.Odd.Record.CodeLegs

/-!
# Labels of a record datum read on one leg per slot

Lemma 13.27 (the entire list can be read using one variable at each slot;
the product for all slots is zero for an impossible list and the single projection for the
specified permutation otherwise). For any record datum, a slot permutation `g` is read on a block
of legs, one for each slot, valued in the slot image `g_s(i)` (`slotBlock`); a reader slot is read
on one leg (`readerBlock`). Legs are valued in the global numbering of the slots of all sorts
(`globalSlot`): the copy indices of the fused code of the frame (Lemma 13.19, opened points), so that
legs of every sort are lines of one code. The labelled resolution is `Π_g` on the block of `g` and zero on a
block of no permutation (`slotRes`); the labelled reader is `Θ_i` on the block of `i` and zero
otherwise (`slotRd`). Both block maps are injective: the slot images determine the permutation.
These are code legs of the datum
(`RecordCodeLegs.ofSlots`): the code letters are the sorts, one leg per slot for a resolution and
one leg of the sort of the letter for a reader.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} (R : RecordDatum L) {q : ℕ}

namespace RecordDatum

/-- The number of slots of all sorts: one leg for each. -/
def slotWidth : ℕ := Fintype.card (Σ s, Fin (R.slots s))

/-- The slot at a leg. -/
def slotAt (p : Fin R.slotWidth) : Σ s, Fin (R.slots s) := (Fintype.equivFin _).symm p

/-- The global number of a slot, among the slots of all sorts. -/
def globalSlot (x : Σ s, Fin (R.slots s)) : Fin R.slotWidth := Fintype.equivFin _ x

/-- The global slot index is injective. -/
theorem globalSlot_injective : Function.Injective R.globalSlot := (Fintype.equivFin _).injective

/-- Every sort has at most the slot width many slots. -/
theorem slots_le_slotWidth (s : R.sorts) : R.slots s ≤ R.slotWidth := by
  have h := Fintype.card_le_of_injective (fun i : Fin (R.slots s) => (⟨s, i⟩ : Σ s, Fin (R.slots s)))
    (fun i j h => by simpa using h)
  rwa [Fintype.card_fin] at h

variable (hq : R.slotWidth ≤ q)

/-- **The block of a slot permutation**: at the leg of the slot `(s, i)`, the global number of the
slot image `g_s(i)`. -/
def slotBlock (g : R.Perms) : Fin R.slotWidth → Fin q :=
  fun p => Fin.castLE hq (R.globalSlot ⟨(R.slotAt p).1, g (R.slotAt p).1 (R.slotAt p).2⟩)

/-- The slot block of a slot permutation read at the leg of a slot. -/
theorem slotBlock_at_globalSlot (g : R.Perms) (y : Σ s, Fin (R.slots s)) :
    R.slotBlock hq g (R.globalSlot y) = Fin.castLE hq (R.globalSlot (Equiv.sigmaCongrRight (fun s => g s) y)) := by
  unfold slotBlock slotAt globalSlot
  rw [Equiv.symm_apply_apply]
  rfl

/-- The slot block map is injective. -/
theorem slotBlock_injective : Function.Injective (R.slotBlock hq) := by
  intro g g' h
  funext s
  ext i
  have e := congrFun h (Fintype.equivFin _ ⟨s, i⟩)
  have key : ∀ x : Σ s, Fin (R.slots s), x = ⟨s, i⟩ →
      R.globalSlot ⟨x.1, g x.1 x.2⟩ = R.globalSlot ⟨x.1, g' x.1 x.2⟩ → (g s i : ℕ) = g' s i := by
    rintro x rfl hx
    have e' := R.globalSlot_injective hx
    have := (Sigma.mk.inj_iff.mp e').2
    rw [eq_of_heq this]
  exact key _ (Equiv.symm_apply_apply _ _) (Fin.castLE_injective hq e)

/-- **The labelled resolution**: `Π_g` on the block of `g`, zero on a block of no permutation. -/
def slotRes (t : Fin R.slotWidth → Fin q) : Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K := by
  classical
  exact if h : ∃ g, R.slotBlock hq g = t then R.resolution (Classical.choose h) else 0

/-- The slot resolution at the slot block of `g` is the resolution of `g`. -/
theorem slotRes_block (g : R.Perms) : R.slotRes hq (R.slotBlock hq g) = R.resolution g := by
  classical
  have h : ∃ g', R.slotBlock hq g' = R.slotBlock hq g := ⟨g, rfl⟩
  unfold slotRes
  simp only [h, ↓reduceDIte]
  rw [R.slotBlock_injective hq (Classical.choose_spec h)]

/-- The slot resolution vanishes off the slot blocks. -/
theorem slotRes_off (t : Fin R.slotWidth → Fin q) (h : ∀ g, R.slotBlock hq g ≠ t) : R.slotRes hq t = 0 := by
  classical
  unfold slotRes
  have h' : ¬ ∃ g, R.slotBlock hq g = t := fun ⟨g, e⟩ => h g e
  simp only [h', ↓reduceDIte]

/-- **The block of a reader slot**: one leg at each slot of the reader, valued in the global number of the slot. -/
def readerBlock (a : Fin R.letters) (i : Fin (R.readerCount a)) : Fin (R.readerSys a).w.length → Fin q :=
  fun t => Fin.castLE hq (R.globalSlot ⟨(R.readerSys a).w.get t, (R.readerSys a).legs i t⟩)

/-- The reader block map of a letter is injective. -/
theorem readerBlock_injective (a : Fin R.letters) : Function.Injective (R.readerBlock hq a) := by
  intro i i' h
  apply (R.readerSys a).legs_injective
  funext t
  have e := R.globalSlot_injective (Fin.castLE_injective hq (congrFun h t))
  exact eq_of_heq (Sigma.mk.inj_iff.mp e).2

/-- **The labelled reader**: `Θ_i` on the block of `i`, zero on other blocks. -/
def slotRd (a : Fin R.letters) (t : Fin (R.readerSys a).w.length → Fin q) :
    Matrix (R.Reg × WordIdx R.letterDim [a]) (R.Reg × WordIdx R.letterDim [a]) L.K := by
  classical
  exact if h : ∃ i, R.readerBlock hq a i = t then R.wordReader a (Classical.choose h) else 0

/-- The slot reader at the reader block of `i` is the word reader of `i`. -/
theorem slotRd_block (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.slotRd hq a (R.readerBlock hq a i) = R.wordReader a i := by
  classical
  have h : ∃ i', R.readerBlock hq a i' = R.readerBlock hq a i := ⟨i, rfl⟩
  unfold slotRd
  simp only [h, ↓reduceDIte]
  rw [R.readerBlock_injective hq a (Classical.choose_spec h)]

/-- The slot reader vanishes off the reader blocks. -/
theorem slotRd_off (a : Fin R.letters) (t : Fin (R.readerSys a).w.length → Fin q) (h : ∀ i, R.readerBlock hq a i ≠ t) :
    R.slotRd hq a t = 0 := by
  classical
  unfold slotRd
  have h' : ¬ ∃ i, R.readerBlock hq a i = t := fun ⟨i, e⟩ => h i e
  simp only [h', ↓reduceDIte]

/-- The sorts of the legs of a resolution, one for each slot. -/
def slotWord : List R.sorts := List.ofFn fun p : Fin R.slotWidth => (R.slotAt p).1

/-- The slot word has the slot width. -/
theorem length_slotWord : R.slotWord.length = R.slotWidth := List.length_ofFn

/-- The `i`-th letter of the slot word is the sort of the `i`-th slot. -/
theorem get_slotWord (i : Fin R.slotWord.length) :
    R.slotWord.get i = (R.slotAt (Fin.cast R.length_slotWord i)).1 := by
  show (List.ofFn fun p : Fin R.slotWidth => (R.slotAt p).1).get i = _
  exact List.get_ofFn _ _

end RecordDatum

variable (hq : R.slotWidth ≤ q)

/-- **Code legs of a record datum on its slots** (Lemma 13.27 rule 3): the code letters are the sorts
of slots; a slot permutation is read on one leg per slot, valued in its slot image, and a reader on
one leg of the sort of its letter. -/
def RecordCodeLegs.ofSlots (laws : R.Laws) : RecordCodeLegs R laws q where
  CodeSort := R.sorts
  codeSize _ := q
  codeSize_le _ := le_refl q
  ptsOf := R.slots
  ptsOf_le s := (R.slots_le_slotWidth s).trans hq
  resWord := R.slotWord
  resBlock g := R.slotBlock hq g ∘ Fin.cast R.length_slotWord
  resBlock_injective := by
    intro g g' h
    apply R.slotBlock_injective hq
    funext p
    have := congrFun h (Fin.cast R.length_slotWord.symm p)
    simpa using this
  resBlock_lt g i := (R.slotBlock hq g (Fin.cast R.length_slotWord i)).isLt
  res t := R.slotRes hq (t ∘ Fin.cast R.length_slotWord.symm)
  res_block g := by
    have : (R.slotBlock hq g ∘ Fin.cast R.length_slotWord) ∘ Fin.cast R.length_slotWord.symm =
        R.slotBlock hq g := by
      funext p
      simp
    simp only [this, RecordDatum.slotRes_block]
  res_off t h := by
    apply R.slotRes_off hq
    intro g e
    apply h g
    funext i
    have := congrFun e (Fin.cast R.length_slotWord i)
    simpa using this
  rdWord a := (R.readerSys a).w
  rdBlock a i := R.readerBlock hq a i
  rdBlock_injective a := R.readerBlock_injective hq a
  rdBlock_lt a i j := (R.readerBlock hq a i j).isLt
  rd a t := R.slotRd hq a t
  rd_block a i := R.slotRd_block hq a i
  rd_off a t h := R.slotRd_off hq a t h

end SymPlGH.Evaluation.Odd.Record
