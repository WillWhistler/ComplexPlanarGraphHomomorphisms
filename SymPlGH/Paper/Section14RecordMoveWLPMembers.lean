module

public import SymPlGH.Paper.Section14RecordMoveWLP
public import SymPlGH.Paper.Section14RecordPushExprs

/-!
# The trees of the record after the move at a doubled leaf (Lemma 14.11)

After the move (`wlpStep`) a tree of the record is the tree of the hub, the tree of a vertex other than the hub and the
leaf, a hanging tree of a stretch on the edge of a surviving dart, or a hanging tree of the leaf
(`mem_leafVertexTrees`, `mem_leafStretch_tree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The readout leaf of (B2) after the move. -/
def wlpReadout (lk : LeafEmission) (r : Record) (d : ℕ) : Option (ℕ × ℕ × ℕ) :=
  (lk.readout r d).map fun x => (r.freshKey, x.1, x.2)

/-- Writing a string only appends to the program. -/
theorem pushAll_ext (ws : WordProgram) : ∀ l : List (ℕ × Bool), ∃ more, (pushAll ws l).2 = ws ++ more
  | [] => ⟨[], by simp [pushAll]⟩
  | x :: xs => by
    obtain ⟨m, hm⟩ := pushAll_ext ws xs
    show ∃ more, (pushNodeS (pushAll ws xs).2 (pushAll ws xs).1 x.1 x.2).2 = ws ++ more
    rcases (pushAll ws xs).1 with _ | P <;> rcases x with ⟨p, _ | _⟩ <;>
      simp [pushNodeS, hm, List.append_assoc]

theorem Record.pushExprs_program' (s : Record) : ∀ es : List ENode, (s.pushExprs es).program = s.program
  | [] => rfl
  | e :: es => by rw [Record.pushExprs, Record.pushExprs_program' _ es]; rfl

section Ext

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- A step of the content only appends to the program and to the expressions. -/
def WlpExt (s s' : Record) : Prop := (∃ mp, s'.program = s.program ++ mp) ∧ ∃ me, s'.exprs = s.exprs ++ me

theorem WlpExt.trans {s₁ s₂ s₃ : Record} (h₁ : WlpExt s₁ s₂) (h₂ : WlpExt s₂ s₃) : WlpExt s₁ s₃ := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h₁
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := h₂
  exact ⟨⟨a ++ c, by rw [hc, ha, List.append_assoc]⟩, ⟨b ++ d, by rw [hd, hb, List.append_assoc]⟩⟩

theorem wlpDualNode_ext (ws : WordProgram) (l : List (ℕ × Bool)) : ∃ more, (wlpDualNode ws l).2 = ws ++ more :=
  pushAll_ext ws (wlpDualPairs l)

theorem wlpRotStep_ext (s : Record) (fm : BVForm) : ∀ l : List (ℕ × Bool), WlpExt s (wlpRotStep ops s fm l).1
  | [] => ⟨⟨[], by simp [wlpRotStep]⟩, ⟨[], by simp [wlpRotStep]⟩⟩
  | x :: l => by
    obtain ⟨m, hm⟩ := wlpDualNode_ext s.program (x :: l)
    exact ⟨⟨m, by rw [wlpRotStep, Record.pushExprs_program']; exact hm⟩, ⟨_, Record.pushExprs_exprs _ _⟩⟩

theorem wlpJuxtStep_ext (s : Record) (f₁ f₂ : BVForm) : WlpExt s (wlpJuxtStep ops s f₁ f₂).1 := by
  dsimp only [wlpJuxtStep]
  exact ⟨⟨_, Record.pushExprs_program' _ _⟩, ⟨_, Record.pushExprs_exprs _ _⟩⟩

theorem wlpCloseStep_ext (s : Record) (fm : BVForm) (pos : ℕ) (U : Option (ℕ × ℕ × Bool)) :
    WlpExt s (wlpCloseStep s fm pos U).1 := by
  rcases U with _ | ⟨k, p, inv⟩
  · exact ⟨⟨[], by simp [wlpCloseStep]⟩, ⟨[], by simp [wlpCloseStep]⟩⟩
  · cases inv
    · exact ⟨⟨[.dual p], Record.pushExprs_program' _ _⟩, ⟨_, Record.pushExprs_exprs _ _⟩⟩
    · exact ⟨⟨[], by rw [List.append_nil]; exact Record.pushExprs_program' _ _⟩, ⟨_, Record.pushExprs_exprs _ _⟩⟩

/-- **The content of the face beyond only appends** to the program with the emitted vector's and to the
expressions with the emitted vector's. -/
theorem wlpContent_ext (lk : LeafEmission) (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool)) (new : List RItem) :
    WlpExt { r with program := r.program ++ lk.prog r d, exprs := r.exprs ++ lk.exprs r d }
      (wlpContent ops lk r d U new).1 := by
  unfold wlpContent
  exact (((wlpRotStep_ext ops _ _ _).trans (wlpJuxtStep_ext ops _ _ _)).trans (wlpCloseStep_ext _ _ _ _)).trans
    (wlpRotStep_ext ops _ _ _)

end Ext

/-- **The fields of the record after the move.** -/
theorem wlpStep_fields {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ}
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen}
    {lk : LeafEmission} {r r' : Record} {d : ℕ} (h : wlpStep ops lk r d = some r') :
    ∃ U cz th, hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th) ∧
      r'.graph = r.graph.leafGraph d ∧
      r'.vertexTrees = r.leafVertexTrees d (hubAfter (wlpReadout lk r d) th) ∧
      r'.stretches = r.leafStretches d ∧ (∃ more, r'.program = r.program ++ lk.prog r d ++ more) ∧ r'.q = r.q := by
  unfold wlpStep at h
  rcases hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) with _ | ⟨U, cz, th⟩
  · simp only [hs] at h; exact absurd h (by simp)
  · simp only [hs, Option.some.injEq] at h
    subst h
    obtain ⟨⟨mp, hmp⟩, -⟩ := wlpContent_ext ops lk r d U
      ((r.leafInterval d).flatMap (fun t => t.2.ritems) ++ readoutItems ((lk.readout r d).map fun x => (r.freshKey, x.1, x.2)))
    exact ⟨U, cz, th, rfl, rfl, rfl, rfl, ⟨mp, hmp⟩, rfl⟩

theorem mem_leafVertexTrees {r : Record} {d : ℕ} {hub : RTree} {v : ℕ × RTree}
    (hv : v ∈ r.leafVertexTrees d hub) :
    v = (r.graph.leafRank d (r.graph.leafKi d), hub) ∨
      ∃ w ∈ r.vertexTrees, w.1 ≠ d ∧ w.1 ≠ r.graph.leafR₂ d ∧ v = (r.graph.leafRank d w.1, w.2) := by
  unfold Record.leafVertexTrees at hv
  rcases List.mem_cons.mp hv with h | h
  · exact .inl h
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    obtain ⟨hw₁, hw₂⟩ := List.mem_filter.mp hw
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hw₂
    exact .inr ⟨w, hw₁, hw₂.1, hw₂.2, rfl⟩

theorem mem_leafStretches {r : Record} {d : ℕ} {s : ℕ × List (Bool × RTree)} (hs : s ∈ r.leafStretches d) :
    ∃ i, i < r.graph.count ∧ r.graph.leafKeep d i = true ∧ r.graph.shadedAt i = true ∧
      s.1 = r.graph.leafRank d i ∧
      s.2 = (if i = r.graph.R (r.graph.leafKi d) then r.stretchAt i ++ r.leafInterval d else r.stretchAt i) := by
  unfold Record.leafStretches at hs
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hi₁, hi₂⟩ := List.mem_filter.mp hi
  rw [Bool.and_eq_true] at hi₂
  exact ⟨i, List.mem_range.mp hi₁, hi₂.1, hi₂.2, rfl, rfl⟩

/-- **A hanging tree after the move** is a hanging tree of a stretch on the edge of a surviving dart, or a hanging
tree of the leaf. -/
theorem mem_leafStretch_tree {r : Record} {d : ℕ} {s : ℕ × List (Bool × RTree)} (hs : s ∈ r.leafStretches d)
    {t : Bool × RTree} (ht : t ∈ s.2) :
    (∃ i, i < r.graph.count ∧ r.graph.leafKeep d i = true ∧ t ∈ r.stretchAt i) ∨ t ∈ r.leafInterval d := by
  obtain ⟨i, hi, hk, -, -, e⟩ := mem_leafStretches hs
  rw [e] at ht
  split at ht
  · rcases List.mem_append.mp ht with h | h
    · exact .inl ⟨i, hi, hk, h⟩
    · exact .inr h
  · exact .inl ⟨i, hi, hk, ht⟩

end SymPlGH.Paper.Section14Record
