module

public import SymPlGH.Evaluation.Odd.Record.TextLayout

/-!
# The domain of a text, block by block (Lemma 14.36)

The domain of a tuple of blocks (`BlockDomain`, with the root off the program and no circle) is a condition on each
block alone: at an occurrence, the block read through the twist is the labelled list of a permitted list and the block
is the slot block of a permitted list (`OccBlockOK`); at a reader, its leg is a position of its code and the slot of a
slot of its sort (`RdBlockOK`).

* `rdBlockOK_map`: the condition at a reader is carried by the twist of the slots at a change of lift;
* `blockDomain_iff_blocks`: the domain of the tuple of blocks is the conjunction of the conditions on its blocks;
* `textDomain_iff_blocks`: the same for the domain of a text (`TextDomain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation (blocksOf)

attribute [local instance] Classical.propDecidable

variable {L : ExactFieldPresentation} (R : RecordDatum L) {q : ℕ} (hq : R.slotWidth ≤ q) (Φ : Finset R.sorts)
  {H : Type} (τ : H → Equiv.Perm (Σ s, Fin (R.slots s)))

/-- **The condition at the block of an occurrence**: read through the twist `t` the block is the labelled list of a
permitted list twisted by `t`, and it is the slot block of a permitted list. -/
def OccBlockOK (G₀ : Set R.Perms) (t : H) (ht : ∀ x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ) (b : Fin R.slotWidth → Fin q) : Prop :=
  (∃ g ∈ G₀, ∀ x : (R.sortFrame hq Φ).Slot, b (R.globalSlot (τ t (R.sortFrameSlot hq Φ x))) =
      (R.sortFrame hq Φ).label (R.sortFrameList hq Φ (twSlotList τ g t) (twSlotList_mem_iff τ g t ht) x)) ∧
    SlotBlockRel R hq G₀ b

/-- **The condition at the block of a reader**: its leg is a position of its code and the slot of a slot of its sort. -/
def RdBlockOK (c : Fin Φ.card) (b : Fin 1 → Fin q) : Prop :=
  (∃ p : Fin ((R.sortFrame hq Φ).size c), b 0 = (R.sortFrame hq Φ).embed c p) ∧
    SortSlotsRel R hq (R.sortFrameSort Φ c) b

/-- **The condition at the block of a reader is carried by a map of the legs moving the global slots by a
permutation of the slots** that sends the slots of the sort of `c` to slots of the sort of `c'` (the twist of the
slots at a change of lift). -/
theorem rdBlockOK_map (σ : Fin q → Fin q) (P : Equiv.Perm (Σ s, Fin (R.slots s)))
    (hσ : ∀ x, σ (Fin.castLE hq (R.globalSlot x)) = Fin.castLE hq (R.globalSlot (P x))) {c c' : Fin Φ.card}
    (hc : ∀ i, (P ⟨R.sortFrameSort Φ c, i⟩).1 = R.sortFrameSort Φ c') {b : Fin 1 → Fin q}
    (h : RdBlockOK R hq Φ c b) : RdBlockOK R hq Φ c' (σ ∘ b) := by
  obtain ⟨-, i, hb⟩ := h
  have key : ∃ j : Fin (R.slots (R.sortFrameSort Φ c')),
      σ (b 0) = Fin.castLE hq (R.globalSlot ⟨R.sortFrameSort Φ c', j⟩) := by
    rw [hb]
    change ∃ j, σ (Fin.castLE hq (R.globalSlot ⟨R.sortFrameSort Φ c, i⟩)) = _
    rw [hσ]
    have hci := hc i
    revert hci
    generalize P ⟨R.sortFrameSort Φ c, i⟩ = y
    obtain ⟨s', j⟩ := y
    intro hs
    simp only at hs
    subst hs
    exact ⟨j, rfl⟩
  obtain ⟨j, hj⟩ := key
  refine ⟨⟨j, hj⟩, j, ?_⟩
  funext k
  rw [Fin.fin_one_eq_zero k]
  exact hj

variable {m : ℕ} (s : Fin m → ℕ) {K K' : ℕ} (occ : Fin K → Fin m) (hocc : ∀ f, s (occ f) = R.slotWidth)
  (tw : Fin K → H) (π : Fin K → Equiv.Perm R.sorts)
  (hτπ : ∀ f x, (τ (tw f) x).1 = π f x.1) (hπ : ∀ f s, π f s ∈ Φ ↔ s ∈ Φ) (G : Fin K → Set R.Perms)
  (rd : Fin K' → Fin m) (hrd : ∀ r, s (rd r) = 1) (rcode : Fin K' → Fin Φ.card)

/-- **The domain of a tuple of blocks is a condition on each block**, with the root off the program and no circle. -/
theorem blockDomain_iff_blocks (words : List GroupWordNode) (z : Fin (∑ j, s j) → Fin q) :
    BlockDomain R hq Φ s occ hocc τ tw π hτπ hπ G rd hrd rcode words words.length [] z ↔
      (∀ f, OccBlockOK R hq Φ τ (G f) (tw f) (twist_mem_iff R Φ τ tw π hτπ hπ f)
          (fun i => blocksOf s z (occ f) (Fin.cast (hocc f).symm i))) ∧
        ∀ r, RdBlockOK R hq Φ (rcode r) (fun i => blocksOf s z (rd r) (Fin.cast (hrd r).symm i)) := by
  constructor
  · rintro ⟨⟨lists, pos, hr, -, -⟩, hG, hS⟩
    refine ⟨fun f => ⟨?_, hG f⟩, fun r => ⟨⟨pos r, ?_⟩, hS r⟩⟩
    · obtain ⟨g, hg, hl⟩ := hr.allowed f
      refine ⟨g, hg, fun x => ?_⟩
      have := hr.slots f x
      rw [hl] at this
      exact this
    · exact hr.starts r
  · rintro ⟨hocc', hrd'⟩
    choose g hg hgx using fun f => (hocc' f).1
    choose p hp using fun r => (hrd' r).1
    refine ⟨⟨fun f => R.sortFrameList hq Φ (twSlotList τ (g f) (tw f))
        (twSlotList_mem_iff τ (g f) (tw f) (twist_mem_iff R Φ τ tw π hτπ hπ f)), p,
      ⟨fun f => ⟨g f, hg f, rfl⟩, fun f x => hgx f x, fun r => hp r⟩, groupWordValue_length words _,
      fun c hc => absurd hc List.not_mem_nil⟩, fun f => (hocc' f).2, fun r => (hrd' r).2⟩

namespace LiftedLetters

variable {R} {n : ℕ} {H' : Type} [Group H'] (T : LiftedLetters R n H') {S : CouponSignature n} (laws : R.Laws)
  (E : Expr S [] []) {m' : ℕ} (sel : Fin m' ↪ Fin (Expr.arity E))
  (τ' : H' → Equiv.Perm (Σ s, Fin (R.slots s)))
  (tw' : Fin (Fintype.card (T.OccVar E sel)) → H') (π' : Fin (Fintype.card (T.OccVar E sel)) → Equiv.Perm R.sorts)
  (hτπ' : ∀ f x, (τ' (tw' f) x).1 = π' f x.1) (hπ' : ∀ f s, π' f s ∈ Φ ↔ s ∈ Φ)
  (G' : Fin (Fintype.card (T.OccVar E sel)) → Set R.Perms)
  (hΦ : ∀ r, R.letterSort (T.rdLetter E sel r) ∈ Φ) (words : List GroupWordNode)

/-- **The domain of a text is a condition on each block**: at every occurrence `OccBlockOK`, at every reader
`RdBlockOK` at the code of the sort of its letter. -/
theorem textDomain_iff_blocks [R.PrincipalReaders] (z : Fin (∑ j, T.textWidth laws hq E sel j) → Fin q) :
    T.TextDomain laws hq E sel Φ τ' tw' π' hτπ' hπ' G' hΦ words z ↔
      (∀ f, OccBlockOK R hq Φ τ' (G' f) (tw' f) (twist_mem_iff R Φ τ' tw' π' hτπ' hπ' f)
          (fun i => blocksOf (T.textWidth laws hq E sel) z (T.occIdx E sel f)
            (Fin.cast (T.textWidth_occ laws hq E sel f).symm i))) ∧
        ∀ r, RdBlockOK R hq Φ (R.sortFrameCode Φ _ (hΦ r))
          (fun i => blocksOf (T.textWidth laws hq E sel) z (T.rdIdx E sel r)
            (Fin.cast (T.textWidth_rd laws hq E sel r).symm i)) :=
  blockDomain_iff_blocks R hq Φ τ' _ _ _ _ _ hτπ' hπ' _ _ _ _ words z

end LiftedLetters

end SymPlGH.Paper.Section14Record
