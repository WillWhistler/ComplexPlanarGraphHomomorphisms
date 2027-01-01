module

public import SymPlGH.Paper.Section14RecordPlusRunsFormCodes
public import SymPlGH.Paper.Section14RecordPlusRunsFaceSlots
public import SymPlGH.Paper.Section14RecordMoveM2InvExprs
public import SymPlGH.Paper.Section14RecordExprsTgtShape

/-!
# The target items of the maps of the stored forms, from the invariants of the run

At a record that keeps the invariants of the run (`RunInv`) and whose expressions have the shape `ExprsTgtShape`,
the target items of a node are nodes of the program unless a transport is read for its target. The expressions of
the shape read a transport only as a side of the map of a rotated form, never apply one, and contain no bent map;
since a node is read at most once as an argument (`Record.ExprsLinear`) and the map of a form is read by no node as
an argument, no target of a map of a form comes from a transport (`Record.mapTgtNodes_of`).

`ExprsTgtShape` is a property of the list of expressions alone; it passes to an appended block that has it relative
to its address (`ExprsTgtBlock`, `ExprsTgtShape.append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The shape of the expressions -/

theorem ENode.count_sideRefs_add_bodyRefs (e : ENode) (m : ℕ) :
    e.sideRefs.count m + e.bodyRefs.count m = e.argRefs.count m := by
  cases e <;> simp [ENode.sideRefs, ENode.bodyRefs, ENode.argRefs, ENode.refs, List.count_cons]
  omega

theorem count_sideRefs_add_bodyRefs (es : List ENode) (m : ℕ) :
    (es.flatMap ENode.sideRefs).count m + (es.flatMap ENode.bodyRefs).count m =
      (es.flatMap ENode.argRefs).count m := by
  induction es with
  | nil => simp
  | cons e es ih =>
      simp only [List.flatMap_cons, List.count_append]
      have := e.count_sideRefs_add_bodyRefs m
      omega

theorem ENode.mem_argRefs_of_sideRefs {e : ENode} {m : ℕ} (h : m ∈ e.sideRefs) : m ∈ e.argRefs := by
  cases e <;> simp_all [ENode.sideRefs, ENode.argRefs, ENode.refs]
  rcases h with h | h <;> simp [h]

/-- **A block of expressions appended at the address `n` with the shape for their targets**: no bent map; every
transport of the block is read as a side of the map of a rotated form of the block; and every application of the
block applies a node of the block that is no transport. -/
structure ExprsTgtBlock (n : ℕ) (xs : List ENode) : Prop where
  noBend : ∀ a k, ENode.bend a k ∉ xs
  transports : ∀ j e, xs[j]? = some e → e.isTransport = true → n + j ∈ xs.flatMap ENode.sideRefs
  applies : ∀ m a, ENode.apply m a ∈ xs → ∃ d e, m = n + d ∧ xs[d]? = some e ∧ e.isTransport = false

/-- A block without bent maps, transports and applications has the shape for its targets. -/
theorem ExprsTgtBlock.plain (n : ℕ) {xs : List ENode} (hxs : ∀ e ∈ xs, e.isTransport = false ∧
    (∀ a k, e ≠ .bend a k) ∧ ∀ m a, e ≠ .apply m a) : ExprsTgtBlock n xs where
  noBend a k h := (hxs _ h).2.1 a k rfl
  transports j e h ht := by
    have := (hxs e (List.mem_of_getElem? h)).1
    rw [this] at ht; cases ht
  applies m a h := absurd rfl ((hxs _ h).2.2 m a)

theorem ExprsTgtBlock.nil (n : ℕ) : ExprsTgtBlock n [] := ExprsTgtBlock.plain n (by simp)

theorem ExprsTgtBlock.append {n : ℕ} {xs ys : List ENode} (hx : ExprsTgtBlock n xs)
    (hy : ExprsTgtBlock (n + xs.length) ys) : ExprsTgtBlock n (xs ++ ys) where
  noBend a k h := by
    rcases List.mem_append.mp h with h | h
    · exact hx.noBend a k h
    · exact hy.noBend a k h
  transports j e h ht := by
    rw [List.flatMap_append, List.mem_append]
    rcases Nat.lt_or_ge j xs.length with hj | hj
    · rw [List.getElem?_append_left hj] at h
      exact .inl (hx.transports j e h ht)
    · rw [List.getElem?_append_right hj] at h
      have := hy.transports _ e h ht
      rw [show n + xs.length + (j - xs.length) = n + j by omega] at this
      exact .inr this
  applies m a h := by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨d, e, rfl, hd, ht⟩ := hx.applies m a h
      exact ⟨d, e, rfl, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hd).1]; exact hd, ht⟩
    · obtain ⟨d, e, rfl, hd, ht⟩ := hy.applies m a h
      refine ⟨xs.length + d, e, by omega, ?_, ht⟩
      rw [List.getElem?_append_right (by omega), show xs.length + d - xs.length = d by omega]
      exact hd

/-- **A list of expressions that is a block at the address `0`** has the shape for its targets. -/
theorem ExprsTgtBlock.shape {es : List ENode} (h : ExprsTgtBlock 0 es) : ExprsTgtShape es where
  noBend := h.noBend
  transports i e hi ht := by simpa using h.transports i e hi ht
  applies m a hm := by
    obtain ⟨d, e, rfl, hd, ht⟩ := h.applies m a hm
    exact ⟨e, by rw [zero_add]; exact hd, ht⟩

theorem ExprsTgtShape.nil : ExprsTgtShape [] := (ExprsTgtBlock.nil 0).shape

/-- **Appending a block with the shape for its targets** keeps the shape. -/
theorem ExprsTgtShape.append {es xs : List ENode} (h : ExprsTgtShape es) (hx : ExprsTgtBlock es.length xs) :
    ExprsTgtShape (es ++ xs) where
  noBend a k hm := by
    rcases List.mem_append.mp hm with hm | hm
    · exact h.noBend a k hm
    · exact hx.noBend a k hm
  transports i e hi ht := by
    rw [List.flatMap_append, List.mem_append]
    rcases Nat.lt_or_ge i es.length with hj | hj
    · rw [List.getElem?_append_left hj] at hi
      exact .inl (h.transports i e hi ht)
    · rw [List.getElem?_append_right hj] at hi
      have := hx.transports _ e hi ht
      rw [show es.length + (i - es.length) = i by omega] at this
      exact .inr this
  applies m a hm := by
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨e, he, ht⟩ := h.applies m a hm
      exact ⟨e, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1]; exact he, ht⟩
    · obtain ⟨d, e, rfl, hd, ht⟩ := hx.applies m a hm
      refine ⟨e, ?_, ht⟩
      rw [List.getElem?_append_right (by omega), show es.length + d - es.length = d by omega]
      exact hd

/-! ## The target items -/

/-- A list of items of nodes. -/
def NodeItems (l : List Item) : Prop := ∀ a ∈ l, ∃ p b, a = Item.node p b

theorem NodeItems.append {l l' : List Item} (h : NodeItems l) (h' : NodeItems l') : NodeItems (l ++ l') := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact h a ha
  · exact h' a ha

theorem NodeItems.of_sub {l l' : List Item} (h : NodeItems l) (hs : ∀ a ∈ l', a ∈ l) : NodeItems l' :=
  fun a ha => h a (hs a ha)

theorem NodeItems.dualItems {l : List Item} (h : NodeItems l) : NodeItems (dualItems l) := by
  intro a ha
  simp only [SymPlGH.Paper.Section14Record.dualItems, List.mem_map, List.mem_reverse] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  obtain ⟨p, c, rfl⟩ := h b hb
  exact ⟨p, !c, rfl⟩

mutual
theorem RTree.items_nodeItems : ∀ (t : RTree) (l : List Item), t.items = some l → NodeItems l
  | .equality cs, l, h => RForest.items_nodeItems cs l h
  | .crossing _ p inv c, l, h => by
      simp only [RTree.items, Option.map_eq_some_iff] at h
      obtain ⟨l₀, h₀, rfl⟩ := h
      have := RTree.items_nodeItems c l₀ h₀
      intro a ha
      split at ha <;>
      · simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | ha | rfl
        · exact ⟨_, _, rfl⟩
        · exact this a ha
        · exact ⟨_, _, rfl⟩
  | .readout _ _ p _, l, h => by
      simp only [RTree.items, Option.some.injEq] at h
      subst h
      intro a ha
      simp only [List.mem_singleton] at ha
      exact ⟨p, false, ha⟩
  | .corner _, l, h => by simp [RTree.items] at h

theorem RForest.items_nodeItems : ∀ (cs : RForest) (l : List Item), cs.items = some l → NodeItems l
  | .nil, l, h => by
      simp only [RForest.items, Option.some.injEq] at h
      subst h; intro a ha; simp at ha
  | .cons t rest, l, h => by
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨l₁, h₁, l₂, h₂, rfl⟩ := h
      exact (RTree.items_nodeItems t l₁ h₁).append (RForest.items_nodeItems rest l₂ h₂)
end

section Targets

variable {K : RecordKit} {r : Record}

/-- **A node read as an argument other than a side of a rotated form is no transport**, when the expressions have
the shape for their targets and read every node at most once as an argument. -/
theorem not_transport_of_bodyRefs (hlin : r.ExprsLinear) (hs : ExprsTgtShape r.exprs) {j : ℕ}
    (hj : j ∈ r.exprs.flatMap ENode.bodyRefs) {e : ENode} (he : r.exprs[j]? = some e) : e.isTransport = false := by
  cases ht : e.isTransport
  · rfl
  · have h1 := hs.transports j e he ht
    have h2 := count_sideRefs_add_bodyRefs r.exprs j
    have h3 := (hlin j).1
    have c1 := List.count_pos_iff.mpr h1
    have c2 := List.count_pos_iff.mpr hj
    omega

/-- **The target items of a node that is no transport are nodes of the program's addresses**, when the expressions
have the shape for their targets and read every node at most once as an argument. -/
theorem exprLegs_tgt_nodeItems (hlin : r.ExprsLinear) (hs : ExprsTgtShape r.exprs) :
    ∀ i, (∀ e, r.exprs[i]? = some e → e.isTransport = false) →
      ∀ u v, r.exprLegs K i = some (u, v) → NodeItems v := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hnt u v h
  have hi := Record.exprLegs_lt h
  obtain ⟨env, hE⟩ : ∃ env : ℕ → Option (List Item × List Item),
      env = fun j => if j < i then r.exprLegs K j else none := ⟨_, rfl⟩
  rw [exprLegs_eq K r i hi, ← hE] at h
  have hmem : r.exprs[i] ∈ r.exprs := List.getElem_mem hi
  have henv : ∀ j ∈ (r.exprs[i]).bodyRefs, ∀ x, env j = some x → NodeItems x.2 := by
    intro j hj x hx
    rw [hE] at hx
    simp only at hx
    split at hx
    · rename_i hlt
      exact ih j hlt (fun e he => not_transport_of_bodyRefs hlin hs
        (List.mem_flatMap.mpr ⟨_, hmem, hj⟩) he) x.1 x.2 hx
    · cases hx
  have happ : ∀ m a, r.exprs[i] = .apply m a → ∀ x, env m = some x → NodeItems x.2 := by
    intro m a he x hx
    rw [hE] at hx
    simp only at hx
    split at hx
    · rename_i hlt
      obtain ⟨e', he', ht'⟩ := hs.applies m a (he ▸ hmem)
      exact ih m hlt (fun e he'' => by rw [he'] at he''; cases he''; exact ht') x.1 x.2 hx
    · cases hx
  have hnb : ∀ a k, r.exprs[i] ≠ .bend a k := fun a k he => hs.noBend a k (he ▸ hmem)
  have hnt' : (r.exprs[i]).isTransport = false := hnt _ (List.getElem?_eq_getElem hi)
  generalize r.exprs[i] = e at h henv happ hnb hnt'
  cases e with
  | fixed t s g =>
      simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      intro a ha; simp only [List.mem_map] at ha; obtain ⟨p, -, rfl⟩ := ha; exact ⟨p, false, rfl⟩
  | fixedMap t s g =>
      simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      intro a ha; simp only [List.mem_map] at ha; obtain ⟨p, -, rfl⟩ := ha; exact ⟨p, false, rfl⟩
  | cup p =>
      simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact ⟨_, _, rfl⟩
  | ident p =>
      simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      intro a ha; simp only [List.mem_singleton] at ha; exact ⟨p, false, ha⟩
  | juxt a b =>
      simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨x, hx, y, hy, -, rfl⟩ := h
      exact (henv a (by simp [ENode.bodyRefs]) x hx).append (henv b (by simp [ENode.bodyRefs]) y hy)
  | mtensor a b =>
      simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨x, hx, y, hy, -, rfl⟩ := h
      exact (henv a (by simp [ENode.bodyRefs]) x hx).append (henv b (by simp [ENode.bodyRefs]) y hy)
  | mcomp a b =>
      simp only [ENode.legs, Option.bind_eq_some_iff] at h
      obtain ⟨x, -, y, hy, h⟩ := h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact henv b (by simp [ENode.bodyRefs]) y hy
      · cases h
  | apply m a =>
      simp only [ENode.legs, Option.bind_eq_some_iff] at h
      obtain ⟨x, -, y, hy, h⟩ := h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact happ m a rfl y hy
      · cases h
  | scalar c a =>
      simp only [ENode.legs] at h
      exact henv a (by simp [ENode.bodyRefs]) _ h
  | placeCup p a k =>
      simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨x, hx, c, hc, -, rfl⟩ := h
      have hxn := henv a (by simp [ENode.bodyRefs]) x hx
      intro it hit
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with (hit | rfl | rfl) | hit
      · exact hxn it (mem_of_splitItems hc it (.inl hit))
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
      · exact hxn it (mem_of_splitItems hc it (.inr hit))
  | rotate a k =>
      simp only [ENode.legs, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, h⟩ := h
      split at h
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨c, hc, -, rfl⟩ := h
        have hxn := henv a (by simp [ENode.bodyRefs]) x hx
        intro it hit
        rcases List.mem_append.mp hit with hit | hit
        · exact hxn it (mem_of_splitItems hc it (.inr hit))
        · exact hxn it (mem_of_splitItems hc it (.inl hit))
      · cases h
  | close a k p =>
      simp only [ENode.legs, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, c, hc, d, hd, h⟩ := h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        have hxn := henv a (by simp [ENode.bodyRefs]) x hx
        intro it hit
        rcases List.mem_append.mp hit with hit | hit
        · exact hxn it (mem_of_splitItems hc it (.inl hit))
        · exact hxn it (mem_of_splitItems hc it (.inr (mem_of_splitItems hd it (.inr hit))))
      · cases h
  | transport p w inv => simp [ENode.isTransport] at hnt'
  | detached t w =>
      simp only [ENode.legs, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨l, hl, -, rfl⟩ := h
      exact (RTree.items_nodeItems t l hl).dualItems
  | bend a k => exact absurd rfl (hnb a k)
  | rotMap tR tL j k =>
      simp only [ENode.legs, Option.bind_eq_some_iff] at h
      obtain ⟨xR, -, xL, -, xJ, hxJ, cJ, hcJ, cR, -, cL, -, cLt, -, cRt, -, h⟩ := h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        have hxn := henv j (by simp [ENode.bodyRefs]) xJ hxJ
        intro it hit
        rcases List.mem_append.mp hit with hit | hit
        · exact hxn it (mem_of_splitItems hcJ it (.inr hit))
        · exact hxn it (mem_of_splitItems hcJ it (.inl hit))
      · cases h

/-- **The target items of the maps of the stored forms are nodes of the program**, at a record that keeps the
invariants of the run and whose expressions have the shape for their targets. -/
theorem Record.mapTgtNodes_of (hi : RunInv K r) (hs : ExprsTgtShape r.exprs) : Record.MapTgtNodes K r := by
  intro fm hfm src tgt hl
  have hnt : ∀ e, r.exprs[fm.map]? = some e → e.isTransport = false := by
    intro e he
    cases ht : e.isTransport
    · rfl
    · have h1 := hs.transports _ e he ht
      obtain ⟨e', he', hm⟩ := List.mem_flatMap.mp h1
      exact absurd (List.mem_flatMap.mpr ⟨e', he', ENode.mem_argRefs_of_sideRefs hm⟩) (hi.mapsFree fm hfm.1).1
  have hn := exprLegs_tgt_nodeItems hi.exprLinear hs fm.map hnt src tgt hl
  obtain ⟨src', tgt', hl', -, -, hin⟩ := hi.typed fm.map (Record.exprLegs_lt hl)
  rw [hl] at hl'
  simp only [Option.some.injEq, Prod.mk.injEq] at hl'
  obtain ⟨rfl, rfl⟩ := hl'
  intro it hit
  obtain ⟨p, b, rfl⟩ := hn it hit
  have := hin _ (List.mem_append_right _ hit)
  simpa [itemIsNode, Item.InProgram] using this

end Targets

end SymPlGH.Paper.Section14Record
