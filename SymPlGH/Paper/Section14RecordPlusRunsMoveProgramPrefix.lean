module

public import SymPlGH.Paper.Section14RecordMoveM2InvExprs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCovered

/-!
# Typing and covering on a prefix of the program

When the expressions of a record refer only to nodes of a prefix `ws` of its program, they have on `ws` the items they
have on the whole program, every item lies on `ws` (`ENode.legs_on`), and the values do not change: a record well
typed over `ws ++ more` is well typed over `ws` (`wellTyped_of_prefix`). Likewise a node covered by the catalogue over
`ws ++ more` is covered over `ws` (`PlusCatalogue.nodeCovered_prefix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

/-! ## The items lie on the prefix -/

theorem Item.inProgram_dual {ws : WordProgram} {it : Item} (h : it.InProgram ws) : it.dual.InProgram ws := by
  cases it <;> exact h

theorem inProgram_of_mem_dualItems {ws : WordProgram} {l : List Item} (hl : ∀ it ∈ l, it.InProgram ws) :
    ∀ it ∈ dualItems l, it.InProgram ws := by
  intro it hit
  simp only [dualItems, List.mem_map, List.mem_reverse] at hit
  obtain ⟨it', h', rfl⟩ := hit
  exact Item.inProgram_dual (hl it' h')

mutual
theorem RTree.items_inProgram {ws : WordProgram} : ∀ (t : RTree) (l : List Item), t.NodesBelow ws.length →
    t.items = some l → ∀ it ∈ l, it.InProgram ws
  | .equality cs, l, hb, h => RForest.items_inProgram cs l hb h
  | .crossing _ p inv c, l, hb, h => by
    simp only [RTree.items, Option.map_eq_some_iff] at h
    obtain ⟨l', hl', rfl⟩ := h
    have ih := RTree.items_inProgram c l' hb.2 hl'
    have hp : p < ws.length := hb.1
    intro it hit
    split at hit <;>
    · simp only [List.mem_cons, List.mem_append, List.cons_append, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | (h | rfl)
      · exact hp
      · exact ih it h
      · exact hp
  | .readout _ _ p _, l, hb, h => by
    simp only [RTree.items, Option.some.injEq] at h
    subst h
    intro it hit
    simp only [List.mem_singleton] at hit
    subst hit
    exact hb
  | .corner _, l, _, h => by simp [RTree.items] at h

theorem RForest.items_inProgram {ws : WordProgram} : ∀ (cs : RForest) (l : List Item), cs.NodesBelow ws.length →
    cs.items = some l → ∀ it ∈ l, it.InProgram ws
  | .nil, l, _, h => by
    simp only [RForest.items, Option.some.injEq] at h
    subst h; simp
  | .cons t rest, l, hb, h => by
    simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb', rfl⟩ := h
    intro it hit
    rcases List.mem_append.mp hit with h | h
    · exact RTree.items_inProgram t a hb.1 ha it h
    · exact RForest.items_inProgram rest b hb.2 hb' it h
end

theorem kitItems_inProgram {ws : WordProgram} {p : ℕ} (hp : p < ws.length) (first : Bool) (w : Word) :
    ∀ it ∈ kitItems ws p first w, it.InProgram ws := by
  intro it hit
  unfold kitItems at hit
  split at hit
  · simp only [List.mem_cons, List.mem_map] at hit
    rcases hit with rfl | ⟨a, -, rfl⟩
    · exact hp
    · trivial
  · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hit
    rcases hit with ⟨a, -, rfl⟩ | rfl
    · trivial
    · exact hp

/-- **The items of a node lie on a program below which its own nodes lie**, when those of the nodes below it do. -/
theorem ENode.legs_on (K : RecordKit) (ws : WordProgram) (env : ℕ → Option (List Item × List Item))
    (henv : ∀ j x, env j = some x → ItemsOn ws x) (e : ENode) (h : e.NodesBelow ws.length)
    {x : List Item × List Item} (hx : e.legs K ws env = some x) : ItemsOn ws x := by
  have on1 : ∀ j y, env j = some y → ∀ it ∈ y.1, it.InProgram ws :=
    fun j y hy it hit => henv j y hy it (List.mem_append_left _ hit)
  have on2 : ∀ j y, env j = some y → ∀ it ∈ y.2, it.InProgram ws :=
    fun j y hy it hit => henv j y hy it (List.mem_append_right _ hit)
  have spl : ∀ {n : ℕ} {l : List Item} {c : List Item × List Item}, splitItems ws n l = some c →
      (∀ it ∈ l, it.InProgram ws) → (∀ it ∈ c.1, it.InProgram ws) ∧ ∀ it ∈ c.2, it.InProgram ws :=
    fun hc hl => ⟨fun it hit => hl it (mem_of_splitItems hc it (Or.inl hit)),
      fun it hit => hl it (mem_of_splitItems hc it (Or.inr hit))⟩
  cases e with
  | fixed t s g =>
    simp only [ENode.legs, Option.some.injEq] at hx
    subst hx
    intro it hit
    simp only [List.mem_append, List.mem_map] at hit
    rcases hit with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact h.1 p hp
    · exact h.2 p hp
  | cup p =>
    simp only [ENode.legs, Option.some.injEq] at hx
    subst hx
    intro it hit
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl <;> exact h
  | juxt a b =>
    simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    intro it hit
    simp only [List.mem_append] at hit
    rcases hit with (hit | hit) | (hit | hit)
    · exact on1 a y hy it hit
    · exact on1 b z hz it hit
    · exact on2 a y hy it hit
    · exact on2 b z hz it hit
  | placeCup p a i =>
    simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, c, hc, rfl⟩ := hx
    obtain ⟨c1, c2⟩ := spl hc (on2 a y hy)
    intro it hit
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with hit | ((hit | hit | hit) | hit)
    · exact on1 a y hy it hit
    · exact c1 it hit
    · subst hit; exact h
    · subst hit; exact h
    · exact c2 it hit
  | rotate a k =>
    simp only [ENode.legs, Option.bind_eq_some_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    split at hx
    · simp only [Option.map_eq_some_iff] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨c1, c2⟩ := spl hc (on2 a y hy)
      intro it hit
      simp only [List.mem_append] at hit
      rcases hit with hit | hit | hit
      · exact on1 a y hy it hit
      · exact c2 it hit
      · exact c1 it hit
    · cases hx
  | close a i p =>
    simp only [ENode.legs, Option.bind_eq_some_iff] at hx
    obtain ⟨y, hy, c, hc, dd, hd, hx⟩ := hx
    split at hx
    · simp only [Option.some.injEq] at hx
      subst hx
      obtain ⟨c1, c2⟩ := spl hc (on2 a y hy)
      obtain ⟨-, d2⟩ := spl hd c2
      intro it hit
      simp only [List.mem_append] at hit
      rcases hit with hit | hit | hit
      · exact on1 a y hy it hit
      · exact c1 it hit
      · exact d2 it hit
    · cases hx
  | apply m a =>
    simp only [ENode.legs, Option.bind_eq_some_iff] at hx
    obtain ⟨y, hy, z, hz, hx⟩ := hx
    split at hx
    · simp only [Option.some.injEq] at hx
      subst hx
      intro it hit
      rcases List.mem_append.mp hit with hit | hit
      · exact on1 a y hy it hit
      · exact on2 m z hz it hit
    · cases hx
  | scalar c a => exact henv a x hx
  | fixedMap t s g =>
    simp only [ENode.legs, Option.some.injEq] at hx
    subst hx
    intro it hit
    simp only [List.mem_append, List.mem_map] at hit
    rcases hit with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact h.1 p hp
    · exact h.2 p hp
  | transport p w inv =>
    simp only [ENode.legs, Option.some.injEq] at hx
    subst hx
    intro it hit
    rcases List.mem_append.mp hit with hit | hit
    · exact kitItems_inProgram h _ _ it hit
    · exact kitItems_inProgram h _ _ it hit
  | detached t w =>
    simp only [ENode.legs, Option.map_eq_some_iff] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    intro it hit
    rcases List.mem_append.mp hit with hit | hit
    · simp only [List.mem_map] at hit
      obtain ⟨a, -, rfl⟩ := hit
      trivial
    · exact inProgram_of_mem_dualItems (RTree.items_inProgram t l h hl) it hit
  | mtensor a b =>
    simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    intro it hit
    simp only [List.mem_append] at hit
    rcases hit with (hit | hit) | (hit | hit)
    · exact on1 a y hy it hit
    · exact on1 b z hz it hit
    · exact on2 a y hy it hit
    · exact on2 b z hz it hit
  | mcomp a b =>
    simp only [ENode.legs, Option.bind_eq_some_iff] at hx
    obtain ⟨y, hy, z, hz, hx⟩ := hx
    split at hx
    · simp only [Option.some.injEq] at hx
      subst hx
      intro it hit
      rcases List.mem_append.mp hit with hit | hit
      · exact on1 a y hy it hit
      · exact on2 b z hz it hit
    · cases hx
  | bend a k =>
    simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, c, hc, rfl⟩ := hx
    obtain ⟨c1, c2⟩ := spl hc (on1 a y hy)
    intro it hit
    simp only [List.mem_append] at hit
    rcases hit with hit | hit | hit
    · exact c2 it hit
    · exact inProgram_of_mem_dualItems c1 it hit
    · exact on2 a y hy it hit
  | ident p =>
    simp only [ENode.legs, Option.some.injEq] at hx
    subst hx
    intro it hit
    simp only [List.mem_append, List.mem_singleton] at hit
    rcases hit with rfl | rfl <;> exact h
  | rotMap tR tL j k =>
    simp only [ENode.legs, Option.bind_eq_some_iff] at hx
    obtain ⟨xR, hR, xL, hL, xJ, hJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, -, cRt, -, hx⟩ := hx
    split at hx
    · simp only [Option.some.injEq] at hx
      subst hx
      obtain ⟨j1, j2⟩ := spl hcJ (on2 j xJ hJ)
      obtain ⟨r1, -⟩ := spl hcR (on1 tR xR hR)
      obtain ⟨l1, -⟩ := spl hc_l (on1 tL xL hL)
      intro it hit
      simp only [List.mem_append] at hit
      rcases hit with (hit | hit) | (hit | hit)
      · exact r1 it hit
      · exact l1 it hit
      · exact j2 it hit
      · exact j1 it hit
    · cases hx

/-! ## Typing on a prefix -/

/-- **On a prefix below which the expressions lie, the items of the nodes are those over the whole program**, and
they lie on the prefix. -/
theorem exprLegs_of_prefix (K : RecordKit) (hK : K.DetachedLocal) {X Y : Record} {more : WordProgram}
    (hp : X.program = Y.program ++ more) (he : X.exprs = Y.exprs) (hB : Backward Y.program)
    (hb : ∀ e ∈ Y.exprs, e.NodesBelow Y.program.length) :
    ∀ i < Y.exprs.length, X.exprLegs K i = Y.exprLegs K i ∧ ∀ x, Y.exprLegs K i = some x → ItemsOn Y.program x := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hiX : i < X.exprs.length := by rw [he]; exact hi
    have hY := exprLegs_eq K Y i hi
    have hX := exprLegs_eq K X i hiX
    have henv : (fun j => if j < i then X.exprLegs K j else none) = fun j => if j < i then Y.exprLegs K j else none := by
      funext j
      split
      · exact (ih j (by assumption) (by omega)).1
      · rfl
    have hon : ∀ j x, (if j < i then Y.exprLegs K j else none) = some x → ItemsOn Y.program x := by
      intro j x hx
      split at hx
      · exact (ih j (by assumption) (by omega)).2 x hx
      · cases hx
    have hel : X.exprs[i] = Y.exprs[i] := by simp only [he]
    have hbi : (Y.exprs[i]).NodesBelow Y.program.length := hb _ (List.getElem_mem hi)
    refine ⟨?_, fun x hx => ?_⟩
    · rw [hX, hY, henv, hel, hp]
      exact ENode.legs_append K hK Y.program more hB _ hon _ hbi
    · rw [hY] at hx
      exact ENode.legs_on K Y.program _ hon _ hbi hx

/-- **A record well typed over an extension of its program is well typed** when its expressions lie below the
program. -/
theorem wellTyped_of_prefix (K : RecordKit) (hK : K.DetachedLocal) {X Y : Record} {more : WordProgram}
    (hp : X.program = Y.program ++ more) (he : X.exprs = Y.exprs) (hB : Backward Y.program)
    (hb : ∀ e ∈ Y.exprs, e.NodesBelow Y.program.length) (hT : X.WellTyped K) : Y.WellTyped K := by
  intro i hi
  obtain ⟨e₁, e₂⟩ := exprLegs_of_prefix K hK hp he hB hb i hi
  obtain ⟨src, tgt, hl, hs, ht, -⟩ := hT i (by rw [he]; exact hi)
  rw [e₁] at hl
  have hon := e₂ _ hl
  have hv : nodeValue K X i = nodeValue K Y i := by
    simp only [nodeValue, hp, he]
    rw [valuesFrom_append K hK Y.program more hB [] Y.exprs hb]
  refine ⟨src, tgt, hl, ?_, ?_, hon⟩
  · rw [← hv, ← hs, hp, itemsWord_append_prog _ _ _ fun it hit => hon it (List.mem_append_left _ hit)]
  · rw [← hv, ← ht, hp, itemsWord_append_prog _ _ _ fun it hit => hon it (List.mem_append_right _ hit)]

/-! ## Covering on a prefix -/

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) {ws ws' : WordProgram}

theorem readoutCovered_prefix (h : Cat.ProgExt ws ws') (s : Bool) (k : ℕ) :
    ∀ (d p : ℕ), p < ws.length → Cat.ReadoutCovered ws' s k d p → Cat.ReadoutCovered ws s k d p
  | 0, p, hp, ⟨h1, h2⟩ => ⟨h1, by rw [← h.word p hp]; exact h2⟩
  | d + 1, p, hp, ⟨x, z, hs, _, hw, hr⟩ => by
      rw [readoutSplit_ext h p hp] at hs
      obtain ⟨hxp, hzp⟩ := readoutSplit_kids_lt h.back p hp hs
      refine ⟨x, z, hs, by omega, ?_, readoutCovered_prefix h s k d z (by omega) hr⟩
      rw [← h.word p hp, ← h.word x (by omega), ← h.word z (by omega)]; exact hw

mutual
theorem treeCovered_prefix (h : Cat.ProgExt ws ws') (s : Bool) :
    ∀ t : RTree, t.NodesBelow ws.length → Cat.TreeCovered ws' s t → Cat.TreeCovered ws s t
  | .equality cs, hb, hc => by
      simp only [TreeCovered] at hc ⊢; exact forestCovered_prefix h s cs hb hc
  | .crossing _ p _ c, hb, hc => by
      simp only [TreeCovered] at hc ⊢; exact ⟨hb.1, treeCovered_prefix h s c hb.2 hc.2⟩
  | .readout _ k p d, hb, hc => by
      simp only [TreeCovered] at hc ⊢; exact ⟨hb, readoutCovered_prefix Cat h s k d p hb hc.2⟩
  | .corner _, _, hc => by simp only [TreeCovered] at hc

theorem forestCovered_prefix (h : Cat.ProgExt ws ws') (s : Bool) :
    ∀ cs : RForest, cs.NodesBelow ws.length → Cat.ForestCovered ws' s cs → Cat.ForestCovered ws s cs
  | .nil, _, hc => by simp only [ForestCovered] at hc
  | .cons t .nil, hb, hc => by
      simp only [ForestCovered] at hc ⊢; exact treeCovered_prefix h s t hb.1 hc
  | .cons t (.cons t' rest), hb, hc => by
      simp only [ForestCovered] at hc ⊢
      exact ⟨hc.1, treeCovered_prefix h s t hb.1 hc.2.1, forestCovered_prefix h s (.cons t' rest) hb.2 hc.2.2⟩
end

/-- **A node covered over an extended program is covered over the program** when its nodes lie below it. -/
theorem nodeCovered_prefix (h : Cat.ProgExt ws ws') (K : RecordKit) (hK : K.DetachedLocal) (e : ENode)
    (hb : e.NodesBelow ws.length) (hc : Cat.NodeCovered ws' K e) : Cat.NodeCovered ws K e := by
  cases e with
  | fixed t s g => simp only [NodeCovered] at hc ⊢; rw [← h.legWord s hb.1, ← h.legWord g hb.2]; exact hc
  | fixedMap t s g => simp only [NodeCovered] at hc ⊢; rw [← h.legWord s hb.1, ← h.legWord g hb.2]; exact hc
  | transport p w inv =>
      simp only [NodeCovered] at hc ⊢
      rw [h.word p hb] at hc
      exact ⟨hb, hc.2⟩
  | detached t w =>
      obtain ⟨more, rfl⟩ := h.more
      simp only [NodeCovered] at hc ⊢
      rw [hK t ws more w h.back hb] at hc
      obtain ⟨m, h1, h2, h3, h4, h5⟩ := hc
      exact ⟨m, h1, h2, h3, h4, treeCovered_prefix Cat ⟨h.flat, ⟨more, rfl⟩, h.back⟩ _ t hb h5⟩
  | cup p => exact hb
  | ident p => exact hb
  | placeCup p _ _ => exact hb
  | close _ _ p => exact hb
  | juxt _ _ => trivial
  | rotate _ _ => trivial
  | apply _ _ => trivial
  | scalar _ _ => trivial
  | mtensor _ _ => trivial
  | mcomp _ _ => trivial
  | bend _ _ => trivial
  | rotMap _ _ _ _ => trivial

end PlusCatalogue

end SymPlGH.Paper.Section14Record
