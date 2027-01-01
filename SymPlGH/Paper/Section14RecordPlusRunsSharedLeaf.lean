module

public import SymPlGH.Paper.Section14RecordPlusRuns
public import SymPlGH.Paper.Section14RecordDenotes

/-!
# The nodes below a node of the program, and the shared leaves

`ProgReach ws p q`: the node `q` lies below the node `p` (`p` itself, or below a child of a concatenation or a dual).
Below a concatenation lie the node and what lies below its two parts (`progReach_cat_iff`), below a dual the node and
what lies below its node (`progReach_dual_iff`), below any other node the node alone (`progReach_leaf_iff`). In a
program that refers backwards a node lies below no later node (`progReach_le`), and appending nodes changes nothing
below an old node (`progReach_append`). A shared leaf depends only on the program and the nodes of the items
(`sharedLeaf_congr`, with `portFree_eq`); it is the node of no item, crossing or readout leaf (`Record.SharedLeaf.not_node`),
and it lies below no node used as a port by the expressions (`Record.SharedLeaf.portFree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

section Reach

variable {ws : WordProgram}

theorem progReach_cat_iff {p a b q : ℕ} (h : ws.getD p .empty = .cat a b) :
    ProgReach ws p q ↔ q = p ∨ ProgReach ws a q ∨ ProgReach ws b q := by
  constructor
  · intro hr
    cases hr with
    | refl => exact .inl rfl
    | catL h' ha => rw [h] at h'; cases h'; exact .inr (.inl ha)
    | catR h' hb => rw [h] at h'; cases h'; exact .inr (.inr hb)
    | dual h' _ => rw [h] at h'; cases h'
  · rintro (rfl | ha | hb)
    · exact .refl _
    · exact .catL h ha
    · exact .catR h hb

theorem progReach_dual_iff {p a q : ℕ} (h : ws.getD p .empty = .dual a) :
    ProgReach ws p q ↔ q = p ∨ ProgReach ws a q := by
  constructor
  · intro hr
    cases hr with
    | refl => exact .inl rfl
    | catL h' _ => rw [h] at h'; cases h'
    | catR h' _ => rw [h] at h'; cases h'
    | dual h' ha => rw [h] at h'; cases h'; exact .inr ha
  · rintro (rfl | ha)
    · exact .refl _
    · exact .dual h ha

theorem progReach_leaf_iff {p q : ℕ} (hc : ∀ a b, ws.getD p .empty ≠ .cat a b) (hd : ∀ a, ws.getD p .empty ≠ .dual a) :
    ProgReach ws p q ↔ q = p := by
  constructor
  · intro hr
    cases hr with
    | refl => rfl
    | catL h' _ => exact absurd h' (hc _ _)
    | catR h' _ => exact absurd h' (hc _ _)
    | dual h' _ => exact absurd h' (hd _)
  · rintro rfl; exact .refl _

theorem progReach_trans {p q s : ℕ} (h₁ : ProgReach ws p q) (h₂ : ProgReach ws q s) : ProgReach ws p s := by
  induction h₁ with
  | refl => exact h₂
  | catL h _ ih => exact .catL h (ih h₂)
  | catR h _ ih => exact .catR h (ih h₂)
  | dual h _ ih => exact .dual h (ih h₂)

/-- **In a program that refers backwards a node lies below no later node.** -/
theorem progReach_le (hB : Backward ws) {p q : ℕ} (h : ProgReach ws p q) (hp : p < ws.length) : q ≤ p := by
  induction h with
  | refl => exact le_refl _
  | @catL p a b q h _ ih =>
      have := hB p hp; rw [List.getD_eq_getElem _ _ hp] at h; rw [h] at this
      have := ih (by omega); omega
  | @catR p a b q h _ ih =>
      have := hB p hp; rw [List.getD_eq_getElem _ _ hp] at h; rw [h] at this
      have := ih (by omega); omega
  | @dual p a q h _ ih =>
      have := hB p hp; rw [List.getD_eq_getElem _ _ hp] at h; rw [h] at this
      have := ih (by omega); omega

/-- **Appending nodes changes nothing below an old node** of a program that refers backwards. -/
theorem progReach_append (hB : Backward ws) (more : WordProgram) {p q : ℕ} (hp : p < ws.length) :
    ProgReach (ws ++ more) p q ↔ ProgReach ws p q := by
  have hget : ∀ i, i < ws.length → (ws ++ more).getD i .empty = ws.getD i .empty :=
    fun i hi => List.getD_append _ _ _ _ hi
  have hlt : ∀ i a b, i < ws.length → ws.getD i .empty = .cat a b → a < i ∧ b < i := by
    intro i a b hi h; have := hB i hi; rw [List.getD_eq_getElem _ _ hi] at h; rw [h] at this; exact this
  have hlt' : ∀ i a, i < ws.length → ws.getD i .empty = .dual a → a < i := by
    intro i a hi h; have := hB i hi; rw [List.getD_eq_getElem _ _ hi] at h; rw [h] at this; exact this
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | @catL p a b q h _ ih =>
        rw [hget p hp] at h; exact .catL h (ih (by have := hlt p a b hp h; omega))
    | @catR p a b q h _ ih =>
        rw [hget p hp] at h; exact .catR h (ih (by have := hlt p a b hp h; omega))
    | @dual p a q h _ ih =>
        rw [hget p hp] at h; exact .dual h (ih (by have := hlt' p a hp h; omega))
  · intro h
    induction h with
    | refl => exact .refl _
    | @catL p a b q h _ ih =>
        have := hlt p a b hp h; exact .catL (by rw [hget p hp]; exact h) (ih (by omega))
    | @catR p a b q h _ ih =>
        have := hlt p a b hp h; exact .catR (by rw [hget p hp]; exact h) (ih (by omega))
    | @dual p a q h _ ih =>
        have := hlt' p a hp h; exact .dual (by rw [hget p hp]; exact h) (ih (by omega))

end Reach

section Shared

variable {K : RecordKit}

theorem portFree_eq {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs) :
    Record.PortFree r' = Record.PortFree r := by
  funext q; unfold Record.PortFree; rw [hp, he]

/-- **A shared leaf depends only on the program, the expressions and the nodes of the items.** -/
theorem sharedLeaf_congr {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs)
    (hn : ∀ p, p ∈ Record.itemNodes r' ↔ p ∈ Record.itemNodes r) (q : ℕ) :
    Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q := by
  unfold Record.SharedLeaf
  rw [hp, portFree_eq hp he]
  exact and_congr Iff.rfl (forall_congr' fun p => imp_congr (hn p) Iff.rfl)

/-- **The ports of a node of the expressions lie on the program** when the node refers to it. -/
theorem portRoots_lt {e : ENode} {b : ℕ} (h : e.NodesBelow b) : ∀ p ∈ e.portRoots, p < b := by
  intro p hp
  cases e <;> simp only [ENode.portRoots, List.mem_singleton, List.not_mem_nil] at hp <;> subst hp <;> exact h

/-- **A shared leaf lies below no port of the expressions.** -/
theorem Record.SharedLeaf.portFree {r : Record} {q : ℕ} (h : Record.SharedLeaf K r q) : Record.PortFree r q := by
  obtain ⟨⟨_, _, _, _, h⟩, _⟩ := h; exact h

theorem mem_itemNodes {r : Record} {p : ℕ} :
    p ∈ Record.itemNodes r ↔ p ∈ r.allItems.map RItem.node ∨ (∃ κ, (κ, p) ∈ Record.crossingItems r) ∨
      ∃ κ d, (κ, p, d) ∈ Record.readoutItems r := by
  unfold Record.itemNodes
  simp only [List.mem_append, List.mem_map, Prod.exists]
  constructor
  · rintro ((h | ⟨κ, p', h, rfl⟩) | ⟨κ, p', d, h, rfl⟩)
    · exact .inl (by simpa using h)
    · exact .inr (.inl ⟨κ, h⟩)
    · exact .inr (.inr ⟨κ, d, h⟩)
  · rintro (h | ⟨κ, h⟩ | ⟨κ, d, h⟩)
    · exact .inl (.inl (by simpa using h))
    · exact .inl (.inr ⟨κ, p, h, rfl⟩)
    · exact .inr ⟨κ, p, d, h, rfl⟩

/-- **A shared leaf is the node of no item, crossing or readout leaf.** -/
theorem Record.SharedLeaf.not_node {r : Record} {q : ℕ} (h : Record.SharedLeaf K r q) :
    q ∉ r.allItems.map RItem.node ∧ (∀ κ, (κ, q) ∉ Record.crossingItems r) ∧
      ∀ κ d, (κ, q, d) ∉ Record.readoutItems r := by
  refine ⟨fun hq => h.2 q (mem_itemNodes.mpr (.inl hq)) (.refl _),
    fun κ hq => h.2 q (mem_itemNodes.mpr (.inr (.inl ⟨κ, hq⟩))) (.refl _),
    fun κ d hq => h.2 q (mem_itemNodes.mpr (.inr (.inr ⟨κ, d, hq⟩))) (.refl _)⟩

/-! ## Removed nodes paid for by surviving roots -/

/-- **The roots of a record**: the nodes of its items, crossings and readout leaves, and the nodes that its
expressions use as ports. -/
def Record.roots (r : Record) : List ℕ := Record.itemNodes r ++ r.exprs.flatMap ENode.portRoots

/-- **A shared leaf is a bank leaf below no root.** -/
theorem sharedLeaf_iff_roots {r : Record} {q : ℕ} :
    Record.SharedLeaf K r q ↔ (∃ c o, r.program.getD q .empty = .letter c o ∧ ∃ s, K.bank s (c, o)) ∧
      ∀ p ∈ Record.roots r, ¬ ProgReach r.program p q := by
  unfold Record.SharedLeaf Record.PortFree Record.roots
  simp only [List.mem_append]
  constructor
  · rintro ⟨⟨c, o, e, hb, hpf⟩, hit⟩
    exact ⟨⟨c, o, e, hb⟩, fun p hp => hp.elim (hit p) (hpf p)⟩
  · rintro ⟨⟨c, o, e, hb⟩, h⟩
    exact ⟨⟨c, o, e, hb, fun p hp => h p (.inr hp)⟩, fun p hp => h p (.inl hp)⟩

/-- **Sharedness is kept when the bank leaf stays and its roots are paid for** (for the moves that
remove an item or a crossing): at a bank leaf `q` of both records, some root of `r'` lies above `q` exactly when some
root of `r` does. -/
theorem sharedLeaf_congr_roots {r r' : Record} {q : ℕ}
    (hbank : r'.program.getD q .empty = r.program.getD q .empty)
    (hpaid : (∃ c o, r.program.getD q .empty = .letter c o ∧ ∃ s, K.bank s (c, o)) →
      ((∃ p ∈ Record.roots r', ProgReach r'.program p q) ↔ ∃ p ∈ Record.roots r, ProgReach r.program p q)) :
    Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q := by
  rw [sharedLeaf_iff_roots, sharedLeaf_iff_roots, hbank]
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun p hp hr => ?_⟩
    obtain ⟨p', hp', hr'⟩ := (hpaid hb).mpr ⟨p, hp, hr⟩
    exact h p' hp' hr'
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun p hp hr => ?_⟩
    obtain ⟨p', hp', hr'⟩ := (hpaid hb).mp ⟨p, hp, hr⟩
    exact h p' hp' hr'

/-- **A removed node paid for by a new root**: a root `p` that is the removed node `a` itself or a new dual of it
lies above the same nodes as `a`, apart from itself. -/
theorem progReach_paid {ws : WordProgram} {p a q : ℕ} (hp : p = a ∨ ws.getD p .empty = .dual a) (hq : q ≠ p) :
    ProgReach ws p q ↔ ProgReach ws a q := by
  rcases hp with rfl | hd
  · exact Iff.rfl
  · rw [progReach_dual_iff hd]
    exact ⟨fun h => h.resolve_left hq, .inr⟩

end Shared

end SymPlGH.Paper.Section14Record
