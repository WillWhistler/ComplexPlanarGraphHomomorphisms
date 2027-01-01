module

public import SymPlGH.Paper.Section14CompositeSourcesFrame

/-!
# The sources of the nodes, constructor by constructor (Section 14.10, Lemma 14.43, 'A port is bounded')

In a record `R` the source of a node is read from the sources of the nodes it is made of: a placed cup, a closing, a
fixed scalar, a map applied to a node and a composite of two maps have the source of the node or the map applied
first; a juxtaposition and a tensor product the sources of both; a rotation and a cup the empty source; a fixed
tensor the nodes of its source; the map `φ_ψ` of a detached tree the wire of its base vector.
`Record.MapW K R n j`: the node `j` of `R` has a source of at most `n` displacement wires (whenever it has items).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable (K : RecordKit) (R : Record)

/-- **The node `j` has a source of at most `n` displacement wires**, whenever it has items. -/
def Record.MapW (n j : ℕ) : Prop := ∀ S T, R.exprLegs K j = some (S, T) → WireSrc K R.program n S

variable {K R}

theorem Record.MapW.mono {n m j : ℕ} (h : Record.MapW K R n j) (hnm : n ≤ m) : Record.MapW K R m j :=
  fun S T e => (h S T e).mono hnm

theorem Record.MapW.srcOK {j : ℕ} (h : Record.MapW K R 4 j) : Record.SrcOK K R j := Or.inr h

/-- The items of the node `j` from those of the earlier nodes. -/
theorem legs_at {j : ℕ} {e : ENode} (he : R.exprs[j]? = some e) :
    R.exprLegs K j = e.legs K R.program fun i => if i < j then R.exprLegs K i else none := by
  rw [exprLegs_eq K R j (lt_of_getElem?_some he), getElem_of_getElem?_some he]

/-- The items of an earlier node, as the environment gives them. -/
theorem env_some {j a : ℕ} {x : List Item × List Item}
    (h : (if a < j then R.exprLegs K a else none) = some x) : R.exprLegs K a = some x := by
  split at h
  · exact h
  · cases h

/-- A source read from an earlier node. -/
theorem mapW_of_env {n j a : ℕ} (ha : Record.MapW K R n a) {S T : List Item}
    (h : (if a < j then R.exprLegs K a else none) = some (S, T)) : WireSrc K R.program n S :=
  ha S T (env_some h)

theorem mapW_of_env' {n j a : ℕ} (ha : Record.MapW K R n a) {x : List Item × List Item}
    (h : (if a < j then R.exprLegs K a else none) = some x) : WireSrc K R.program n x.1 :=
  ha x.1 x.2 (env_some h)

section Unary

variable {n j a : ℕ} (ha : Record.MapW K R n a)
include ha

theorem mapW_placeCup {p i : ℕ} (he : R.exprs[j]? = some (.placeCup p a i)) : Record.MapW K R n j := by
  intro S T hL
  rw [legs_at he] at hL
  simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
  obtain ⟨x, hx, c, -, hc⟩ := hL
  cases hc
  exact mapW_of_env' ha hx

theorem mapW_close {i p : ℕ} (he : R.exprs[j]? = some (.close a i p)) : Record.MapW K R n j := by
  intro S T hL
  rw [legs_at he] at hL
  simp only [ENode.legs, Option.bind_eq_some_iff] at hL
  obtain ⟨x, hx, c, -, d, -, hd⟩ := hL
  split_ifs at hd
  cases hd
  exact mapW_of_env' ha hx

theorem mapW_scalar {c : ℕ} (he : R.exprs[j]? = some (.scalar c a)) : Record.MapW K R n j := by
  intro S T hL
  rw [legs_at he] at hL
  exact mapW_of_env ha hL

theorem mapW_apply {m : ℕ} (he : R.exprs[j]? = some (.apply m a)) : Record.MapW K R n j := by
  intro S T hL
  rw [legs_at he] at hL
  simp only [ENode.legs, Option.bind_eq_some_iff] at hL
  obtain ⟨x, hx, y, -, hy⟩ := hL
  split_ifs at hy
  cases hy
  exact mapW_of_env' ha hx

theorem mapW_mcomp {b : ℕ} (he : R.exprs[j]? = some (.mcomp a b)) : Record.MapW K R n j := by
  intro S T hL
  rw [legs_at he] at hL
  simp only [ENode.legs, Option.bind_eq_some_iff] at hL
  obtain ⟨x, hx, y, -, hy⟩ := hL
  split_ifs at hy
  cases hy
  exact mapW_of_env' ha hx

end Unary

section Binary

variable {n m j a b : ℕ} (ha : Record.MapW K R n a) (hb : Record.MapW K R m b)
include ha hb

theorem mapW_juxt (he : R.exprs[j]? = some (.juxt a b)) : Record.MapW K R (n + m) j := by
  intro S T hL
  rw [legs_at he] at hL
  simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
  obtain ⟨x, hx, y, hy, hxy⟩ := hL
  cases hxy
  exact (mapW_of_env' ha hx).append (mapW_of_env' hb hy)

theorem mapW_mtensor (he : R.exprs[j]? = some (.mtensor a b)) : Record.MapW K R (n + m) j := by
  intro S T hL
  rw [legs_at he] at hL
  simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
  obtain ⟨x, hx, y, hy, hxy⟩ := hL
  cases hxy
  exact (mapW_of_env' ha hx).append (mapW_of_env' hb hy)

end Binary

theorem mapW_rotate {n j a k : ℕ} (he : R.exprs[j]? = some (.rotate a k)) : Record.MapW K R n j := by
  intro S T hL
  rw [legs_at he] at hL
  simp only [ENode.legs, Option.bind_eq_some_iff] at hL
  obtain ⟨x, -, hx⟩ := hL
  split_ifs at hx with h0
  simp only [Option.map_eq_some_iff] at hx
  obtain ⟨c, -, hc⟩ := hx
  cases hc
  rw [h0]; exact wireSrc_nil K _ n

theorem mapW_cup {n j p : ℕ} (he : R.exprs[j]? = some (.cup p)) : Record.MapW K R n j := by
  intro S T hL
  rw [legs_at he] at hL
  simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hL
  rw [← hL.1]; exact wireSrc_nil K _ n

/-- The word of the items of a list of nodes of the program, read forwards. -/
theorem itemsWord_forwardNodes (ws : WordProgram) (s : List ℕ) :
    itemsWord ws (s.map (Item.node · false)) = legWord ws s := by
  unfold itemsWord legWord
  induction s with
  | nil => rfl
  | cons p s ih => simp only [List.map_cons, List.flatMap_cons, ih]; rfl

/-- A list of nodes of the program, each the string of one displacement wire. -/
def WireNodes (K : RecordKit) (ws : WordProgram) (s : List ℕ) : Prop := ∀ p ∈ s, ∃ w, ws.word p = [K.wire w]

theorem wireSrc_nodes {ws : WordProgram} {s : List ℕ} (h : WireNodes K ws s) :
    WireSrc K ws s.length (s.map (Item.node · false)) := by
  rw [WireSrc, itemsWord_forwardNodes]
  induction s with
  | nil => simp [legWord]
  | cons p s ih =>
      obtain ⟨w, hw⟩ := h p (List.mem_cons_self ..)
      obtain ⟨h1, h2⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      simp only [legWord, List.flatMap_cons, hw, List.length_append, List.length_cons] at h1 h2 ⊢
      refine ⟨by simp only [List.length_nil] at h1 ⊢; omega, fun a ha => ?_⟩
      simp only [List.cons_append, List.nil_append, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨w, rfl⟩
      · exact h2 a ha

theorem mapW_fixed {j t : ℕ} {s g : List ℕ} (he : R.exprs[j]? = some (.fixed t s g))
    (hs : WireNodes K R.program s) : Record.MapW K R s.length j := by
  intro S T hL
  rw [legs_at he] at hL
  simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hL
  rw [← hL.1]; exact wireSrc_nodes hs

theorem mapW_fixedMap {j t : ℕ} {s g : List ℕ} (he : R.exprs[j]? = some (.fixedMap t s g))
    (hs : WireNodes K R.program s) : Record.MapW K R s.length j := by
  intro S T hL
  rw [legs_at he] at hL
  simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hL
  rw [← hL.1]; exact wireSrc_nodes hs

/-- **The map `φ_ψ` of a detached tree** has the source of one displacement wire when the kit says so. -/
theorem mapW_detached {j w : ℕ} {t : RTree} (he : R.exprs[j]? = some (.detached t w))
    (hK : ∀ t ws w, (K.detached t ws w).src = [K.wire w]) : Record.MapW K R 1 j := by
  intro S T hL
  rw [legs_at he] at hL
  simp only [ENode.legs, Option.map_eq_some_iff] at hL
  obtain ⟨l, -, hl⟩ := hL
  cases hl
  rw [hK]
  exact wireSrc_of_word (w := [w]) (by simp [itemsWord, Item.word]) (by simp)

end SymPlGH.Paper.Section14Composite
