module

public import SymPlGH.Paper.Section14RecordNodesNormRec

/-!
# The nodes written by the steps of the unshaded doubled leaf (Lemma 14.39 (b))

The rotation of the node of a form by the letters of a list of items writes the string of the dual of their nodes
(`wlpRotStep`, `pushAll`): every node it writes reads, through its children, the dual of an interval of the list
(`wlpRotStep_nodes`). The juxtaposition writes letters only (`wlpJuxtStep_nodes`). The closing along `U` writes at most
the dual of the node of `U` (`wlpCloseStep_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **Letters written are neither concatenations nor duals.** -/
theorem nodesFrom_letters {ws : WordProgram} {N : ℕ} {P : List (ℕ × Bool) → Prop} (m : WordProgram)
    (hm : ∀ x ∈ m, (∀ a b, x ≠ .cat a b) ∧ ∀ a, x ≠ .dual a) :
    NodesFrom (ws ++ m) N ws.length (ws ++ m).length P := by
  intro q hq hq' hcd
  exfalso
  have hi : q - ws.length < m.length := by simp at hq'; omega
  have hget : (ws ++ m).getD q .empty = m[q - ws.length] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hq, List.getElem?_eq_getElem hi]; rfl
  have hmem := hm _ (List.getElem_mem hi)
  rcases hcd with ⟨a, b, h⟩ | ⟨a, h⟩
  · exact hmem.1 a b (hget ▸ h)
  · exact hmem.2 a (hget ▸ h)

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The rotation of a form by the letters of the items `l`** writes its program after the one before, and every
node it writes reads, through its children, the dual of an interval of `l`. -/
theorem wlpRotStep_nodes (s : Record) (fm : BVForm) (l : List (ℕ × Bool)) {N : ℕ} (hN : N ≤ s.program.length) :
    s.program <+: (wlpRotStep ops s fm l).1.program ∧
      NodesFrom (wlpRotStep ops s fm l).1.program N s.program.length (wlpRotStep ops s fm l).1.program.length
        (fun L => wlpDualPairs L <:+: l) := by
  cases l with
  | nil => exact ⟨List.prefix_refl _, NodesFrom.empty le_rfl⟩
  | cons x l =>
    have hp : (wlpRotStep ops s fm (x :: l)).1.program = (pushAll s.program (wlpDualPairs (x :: l))).2 := by
      simp only [wlpRotStep, Record.pushExprs_program, wlpDualNode]
    rw [hp]
    refine ⟨pushAll_prefix_w _ _, ((pushAll_nodes s.program hN _).2).mono fun L h => ?_⟩
    exact infix_wlpDualPairs h

/-- **The juxtaposition of two forms writes letters only.** -/
theorem wlpJuxtStep_nodes (s : Record) (f₁ f₂ : BVForm) {N : ℕ} {P : List (ℕ × Bool) → Prop} :
    s.program <+: (wlpJuxtStep ops s f₁ f₂).1.program ∧
      NodesFrom (wlpJuxtStep ops s f₁ f₂).1.program N s.program.length (wlpJuxtStep ops s f₁ f₂).1.program.length P := by
  simp only [wlpJuxtStep, Record.pushExprs_program]
  refine ⟨List.prefix_append _ _, nodesFrom_letters _ fun x hx => ?_⟩
  simp only [wlpWireNodes, List.mem_map] at hx
  obtain ⟨b, -, rfl⟩ := hx
  exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩

/-- **The closing along `U` writes at most the dual of the node of `U`.** -/
theorem wlpCloseStep_nodes (s : Record) (fm : BVForm) (pos : ℕ) (U : Option (ℕ × ℕ × Bool)) {N : ℕ} :
    s.program <+: (wlpCloseStep s fm pos U).1.program ∧
      NodesFrom (wlpCloseStep s fm pos U).1.program N s.program.length (wlpCloseStep s fm pos U).1.program.length
        (fun L => ∃ y ∈ U, L = [(y.2.1, true)]) := by
  rcases U with _ | ⟨k, p, inv⟩
  · exact ⟨List.prefix_refl _, NodesFrom.empty le_rfl⟩
  · cases inv
    · simp only [wlpCloseStep, Record.pushExprs_program, Bool.false_eq_true, ↓reduceIte]
      refine ⟨List.prefix_append _ _, fun q hq hq' _ => ?_⟩
      have : q = s.program.length := by simp at hq'; omega
      subst this
      refine ⟨[(p, true)], .inr ⟨p, [(p, false)], by simp [List.getD_eq_getElem?_getD], .atom p, ?_⟩,
        ⟨(k, p, false), rfl, rfl⟩⟩
      simp [wlpDualPairs]
    · simp only [wlpCloseStep, Record.pushExprs_program, ↓reduceIte]
      exact ⟨List.prefix_refl _, NodesFrom.empty le_rfl⟩

/-- **The content of the face beyond after the move writes every node for the items it rotates or closes**: the
program after the emitted vector grows, and every node written reads, through its children, the dual of an interval
of the items before the far side of `U`, the dual of the node of `U`, or the dual of an interval of the new items and
the items after `U`. -/
theorem wlpContent_nodes (lk : LeafEmission) (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool)) (new : List RItem)
    {N : ℕ} (hN : N ≤ (r.program ++ lk.prog r d).length) :
    r.program ++ lk.prog r d <+: (wlpContent ops lk r d U new).1.program ∧
      NodesFrom (wlpContent ops lk r d U new).1.program N (r.program ++ lk.prog r d).length
        (wlpContent ops lk r d U new).1.program.length
        (fun L => wlpDualPairs L <:+: (r.wlpPre d).map r.wlpItemPair ∨ (∃ y ∈ U, L = [(y.2.1, true)]) ∨
          wlpDualPairs L <:+: (new ++ r.wlpSuf d U).map r.wlpItemPair) := by
  unfold wlpContent
  simp only
  set s₀ : Record := { r with program := r.program ++ lk.prog r d, exprs := r.exprs ++ lk.exprs r d }
  set x₁ := wlpRotStep ops s₀ ((r.forms.find? fun h => decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2)).getD
    ⟨(r.faceWith (r.graph.leafKi d)).2.2, none, none, 0⟩) ((r.wlpPre d).map r.wlpItemPair)
  set x₂ := wlpJuxtStep ops x₁.1 ((lk.forms r d).getLastD ⟨s₀.exprs.length - 1, none, none, 0⟩) x₁.2
  set x₃ := wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) U
  set x₄ := wlpRotStep ops x₃.1 x₃.2 ((new ++ r.wlpSuf d U).map r.wlpItemPair)
  have hs₀ : s₀.program = r.program ++ lk.prog r d := rfl
  obtain ⟨p₁, n₁⟩ := wlpRotStep_nodes ops s₀ _ ((r.wlpPre d).map r.wlpItemPair) (N := N) (by rw [hs₀]; exact hN)
  have hN₁ : N ≤ x₁.1.program.length := le_trans (by rw [hs₀]; exact hN) p₁.length_le
  obtain ⟨p₂, n₂⟩ := wlpJuxtStep_nodes ops x₁.1 ((lk.forms r d).getLastD ⟨s₀.exprs.length - 1, none, none, 0⟩) x₁.2
    (N := N) (P := fun L => wlpDualPairs L <:+: (r.wlpPre d).map r.wlpItemPair ∨ (∃ y ∈ U, L = [(y.2.1, true)]) ∨
      wlpDualPairs L <:+: (new ++ r.wlpSuf d U).map r.wlpItemPair)
  have hN₂ : N ≤ x₂.1.program.length := le_trans hN₁ p₂.length_le
  obtain ⟨p₃, n₃⟩ := wlpCloseStep_nodes x₂.1 x₂.2 (itemsLetters s₀.program new) U (N := N)
  have hN₃ : N ≤ x₃.1.program.length := le_trans hN₂ p₃.length_le
  obtain ⟨p₄, n₄⟩ := wlpRotStep_nodes ops x₃.1 x₃.2 ((new ++ r.wlpSuf d U).map r.wlpItemPair) hN₃
  refine ⟨hs₀ ▸ p₁.trans (p₂.trans (p₃.trans p₄)), ?_⟩
  rw [← hs₀]
  refine NodesFrom.append (mid := x₃.1.program.length) (NodesFrom.append (mid := x₂.1.program.length)
    (NodesFrom.append (mid := x₁.1.program.length) ?_ ?_) ?_) ?_
  · exact ((n₁.mono fun L h => .inl h).of_prefix (p₂.trans (p₃.trans p₄)) le_rfl)
  · exact n₂.of_prefix (p₃.trans p₄) le_rfl
  · exact ((n₃.mono fun L h => .inr (.inl h)).of_prefix p₄ le_rfl)
  · exact n₄.mono fun L h => .inr (.inr h)

end SymPlGH.Paper.Section14Record
