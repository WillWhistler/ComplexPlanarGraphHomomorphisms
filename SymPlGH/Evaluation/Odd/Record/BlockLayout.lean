module

public import SymPlGH.Evaluation.Odd.Record.TwistSortFrame
public import SymPlGH.Evaluation.Summation.TupleRecoding

/-!
# The layout of a tuple of blocks of slot legs

Lemma 14.36 and Section 12, read in the labelled frame of
Section 14 and with the slot legs of Lemma 13.27: a tuple of blocks of legs, one
block of slot legs for every occurrence (the slot images of its list) and one leg for every reader (its slot), read
on the frame of a set `Φ` of sorts.

* `RecordDatum.sortFrameCodePerm`: the permutation of the codes of the frame of `Φ` induced by a permutation of the
  sorts keeping `Φ`;
* `blockLayout`: **the layout of the tuple**: an occurrence for every occurrence block, the slot `x` of the frame read
  on the leg of the twisted slot `τ_t x` of its block, its allowed lists the stored lists `α_g A_t` of a permitted set
  read on the frame (`RecordDatum.sortFrameList`); a start for every reader block, read on its leg;
* `blockLayout_reads`: a tuple whose occurrence blocks are the slot blocks of permitted lists and whose reader legs
  are slots of their codes reads the stored lists and the slots;
* `blockLayout_closed`: **the layout is closed under an operation** preserving the slot blocks of the permitted sets
  and their action graphs at the sorts of `Φ` (`closed_sortFrame`);
* `BlockDomain`, `blockDomain_preserved`: **the domain `Z_*` of the layout, cut to the tuples whose occurrence blocks
  are slot blocks of permitted lists and whose reader legs are slots of their sorts, is preserved**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Record.Direct
open SymPlGH.Evaluation.Summation (blocksOf)

variable {L : ExactFieldPresentation} (R : RecordDatum L) {q : ℕ} (hq : R.slotWidth ≤ q) (Φ : Finset R.sorts)

namespace RecordDatum

/-- **The permutation of the codes of the frame of `Φ` induced by a permutation of the sorts keeping `Φ`.** -/
def sortFrameCodePerm (π : Equiv.Perm R.sorts) (hπ : ∀ s, π s ∈ Φ ↔ s ∈ Φ) : Equiv.Perm (Fin Φ.card) :=
  Φ.equivFin.symm.trans ((π.subtypePerm hπ).trans Φ.equivFin)

/-- The sort of the permuted code is the permuted sort, for a permutation preserving `Φ`. -/
theorem sortFrameSort_codePerm (π : Equiv.Perm R.sorts) (hπ : ∀ s, π s ∈ Φ ↔ s ∈ Φ) (c : Fin Φ.card) :
    R.sortFrameSort Φ (R.sortFrameCodePerm Φ π hπ c) = π (R.sortFrameSort Φ c) := by
  unfold sortFrameCodePerm sortFrameSort
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.Perm.subtypePerm_apply]

/-- The sort numbering of the frame is injective. -/
theorem sortFrameSort_injective : Function.Injective (R.sortFrameSort Φ) := by
  intro c c' h
  have e : Φ.equivFin.symm c = Φ.equivFin.symm c' := Subtype.ext h
  exact Φ.equivFin.symm.injective e

end RecordDatum

variable {H : Type} {m : ℕ} (s : Fin m → ℕ) {K K' : ℕ} (occ : Fin K → Fin m) (hocc : ∀ f, s (occ f) = R.slotWidth)
  (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) (tw : Fin K → H) (π : Fin K → Equiv.Perm R.sorts)
  (hτπ : ∀ f x, (τ (tw f) x).1 = π f x.1) (hπ : ∀ f s, π f s ∈ Φ ↔ s ∈ Φ) (G : Fin K → Set R.Perms)
  (rd : Fin K' → Fin m) (hrd : ∀ r, s (rd r) = 1) (rcode : Fin K' → Fin Φ.card)

include hτπ hπ in
/-- Twisting a slot keeps its sort in `Φ` or out of it. -/
theorem twist_mem_iff (f : Fin K) (x : Σ s, Fin (R.slots s)) : (τ (tw f) x).1 ∈ Φ ↔ x.1 ∈ Φ := by
  rw [hτπ]
  exact hπ f x.1

/-- **The layout of a tuple of blocks of slot legs** (Sections 12 and 14): the occurrence `f` reads the
slot `x` of the frame of `Φ` on the leg of the twisted slot `τ_(t f) x` of its block, and its allowed lists are the
stored lists `α_g A_(t f)` of the lists `g` of `G f`; the reader `r` is a start of the code `rcode r`, read on its leg;
the group words, the root and the circles are given. -/
def blockLayout (words : List GroupWordNode) (root : ℕ) (circles : List (ℕ × Fin K')) :
    TwistLayout (R.sortFrame hq Φ) (∑ j, s j) where
  occurrences := K
  slot f x := finSigmaFinEquiv ⟨occ f, Fin.cast (hocc f).symm (R.globalSlot (τ (tw f) (R.sortFrameSlot hq Φ x)))⟩
  allowed f := {P | ∃ g ∈ G f, P = R.sortFrameList hq Φ (twSlotList τ g (tw f))
    (twSlotList_mem_iff τ g (tw f) (twist_mem_iff R Φ τ tw π hτπ hπ f))}
  codeMap f := R.sortFrameCodePerm Φ (π f) (hπ f)
  allowed_code f P hP x := by
    obtain ⟨g, -, rfl⟩ := hP
    have h := R.sortFrameSlot_sortFrameList hq Φ (twSlotList τ g (tw f))
      (twSlotList_mem_iff τ g (tw f) (twist_mem_iff R Φ τ tw π hτπ hπ f)) x
    have h1 : R.sortFrameSort Φ (R.sortFrameList hq Φ (twSlotList τ g (tw f))
        (twSlotList_mem_iff τ g (tw f) (twist_mem_iff R Φ τ tw π hτπ hπ f)) x).1 = π f (R.sortFrameSort Φ x.1) := by
      have h2 := congrArg Sigma.fst h
      refine h2.trans ?_
      unfold twSlotList
      rw [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, hτπ]
      rfl
    exact R.sortFrameSort_injective Φ (h1.trans (R.sortFrameSort_codePerm Φ (π f) (hπ f) x.1).symm)
  starts := K'
  code := rcode
  start r := finSigmaFinEquiv ⟨rd r, Fin.cast (hrd r).symm ⟨0, Nat.one_pos⟩⟩
  words := words
  root := root
  circles := circles

variable (words : List GroupWordNode) (root : ℕ) (circles : List (ℕ × Fin K'))

/-- **A tuple whose occurrence blocks are slot blocks of permitted lists and whose reader legs are slots of their codes
reads the stored lists and the slots** (the assignment `z ∈ Z` of Section 14). -/
theorem blockLayout_reads (z : Fin (∑ j, s j) → Fin q) (g : Fin K → R.Perms) (hg : ∀ f, g f ∈ G f)
    (hz : ∀ f (i : Fin R.slotWidth), blocksOf s z (occ f) (Fin.cast (hocc f).symm i) = R.slotBlock hq (g f) i)
    (pos : (r : Fin K') → Fin (R.slots (R.sortFrameSort Φ (rcode r))))
    (hzr : ∀ r, blocksOf s z (rd r) (Fin.cast (hrd r).symm ⟨0, Nat.one_pos⟩) =
      (R.sortFrame hq Φ).embed (rcode r) (pos r)) :
    (blockLayout R hq Φ s occ hocc τ tw π hτπ hπ G rd hrd rcode words root circles).Reads z
      (fun f => R.sortFrameList hq Φ (twSlotList τ (g f) (tw f))
        (twSlotList_mem_iff τ (g f) (tw f) (twist_mem_iff R Φ τ tw π hτπ hπ f))) pos := by
  refine ⟨fun f => ⟨g f, hg f, rfl⟩, fun (f : Fin K) x => ?_, fun r => hzr r⟩
  exact (hz f _).trans (label_sortFrameList_twSlotList τ (g f) (tw f) _ x).symm

/-- **The layout is closed under an operation** (Section 14, `closed_sortFrame`) preserving the slot
blocks of the permitted sets and their action graphs at the sorts of `Φ`. -/
theorem blockLayout_closed {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (R.sortFrame hq Φ) op)
    (hG : ∀ f, PreservesRelation op (SlotBlockRel R hq (G f)))
    (hA : ∀ f, ∀ t ∈ Φ, PreservesRelation op (ActionGraphRel R hq τ (G f) (tw f) t)) :
    hop.Closed (blockLayout R hq Φ s occ hocc τ tw π hτπ hπ G rd hrd rcode words root circles) :=
  closed_sortFrame τ _ hop tw (twist_mem_iff R Φ τ tw π hτπ hπ) G (fun _ => rfl) hG hA

/-- **The domain of the record on the tuple of blocks**: the points of `Z_*` of the layout whose occurrence blocks are
slot blocks of permitted lists and whose reader legs are slots of their sorts. -/
def BlockDomain (z : Fin (∑ j, s j) → Fin q) : Prop :=
  (blockLayout R hq Φ s occ hocc τ tw π hτπ hπ G rd hrd rcode words root circles).Zstar z ∧
    (∀ f, SlotBlockRel R hq (G f) fun i => blocksOf s z (occ f) (Fin.cast (hocc f).symm i)) ∧
    ∀ r, SortSlotsRel R hq (R.sortFrameSort Φ (rcode r))
      fun i => blocksOf s z (rd r) (Fin.cast (hrd r).symm i)

/-- A relation on the legs of a block, pulled back to the tuples, is preserved when it is. -/
theorem preserves_block {op : Fin q → Fin q → Fin q → Fin q} (j : Fin m) {w : ℕ} (hw : s j = w)
    (Rel : (Fin w → Fin q) → Prop) (hR : PreservesRelation op Rel) :
    PreservesRelation op fun z : Fin (∑ j, s j) → Fin q => Rel fun i => blocksOf s z j (Fin.cast hw.symm i) :=
  fun _ _ _ h₁ h₂ h₃ => hR _ _ _ h₁ h₂ h₃

/-- **The domain of the record on the tuple of blocks is preserved** by an operation closed on the layout that
preserves the slot blocks of the permitted sets and the slots of the sorts of the readers. -/
theorem blockDomain_preserved {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (R.sortFrame hq Φ) op)
    (closed : hop.Closed (blockLayout R hq Φ s occ hocc τ tw π hτπ hπ G rd hrd rcode words root circles))
    (hG : ∀ f, PreservesRelation op (SlotBlockRel R hq (G f)))
    (hS : ∀ r, PreservesRelation op (SortSlotsRel R hq (R.sortFrameSort Φ (rcode r)))) :
    PreservesRelation op (BlockDomain R hq Φ s occ hocc τ tw π hτπ hπ G rd hrd rcode words root circles) := by
  intro z₁ z₂ z₃ ⟨d₁, o₁, r₁⟩ ⟨d₂, o₂, r₂⟩ ⟨d₃, o₃, r₃⟩
  refine ⟨TwistLayout.zstar_preserved hop (R.sortFrame_label_injective hq Φ) closed _ _ _ d₁ d₂ d₃,
    fun f => preserves_block s (occ f) (hocc f) _ (hG f) _ _ _ (o₁ f) (o₂ f) (o₃ f),
    fun r => preserves_block s (rd r) (hrd r) _ (hS r) _ _ _ (r₁ r) (r₂ r) (r₃ r)⟩

end SymPlGH.Evaluation.Odd.Record
