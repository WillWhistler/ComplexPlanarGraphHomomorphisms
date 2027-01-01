module

public import SymPlGH.Paper.Section14RecordNodesWBVisit
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRootClose

/-!
# The nodes written by the merge of the unshaded bigon (Lemma 14.39 (b))

The content of the merged face is written in five steps (`Record.mgContent`): rotations by the items `U S` of the face
beyond, by the items of the disk before the near side of `P`, and by the items `V`, each writing the dual string of its
items (`Record.rotBy_nodes`); the juxtaposition writes letters only; the closing writes at most the dual of the node
of the far side `S`. The merge itself writes nothing (`Record.mgBase`), and the closing of the dead root at most the
dual of the node of the root crossing (`mergeCloseRoot_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem Record.itemPair_eq_wlpItemPair (r : Record) : r.itemPair = r.wlpItemPair := by
  funext it; rcases it with ⟨k, _ | _ | _, p⟩ <;> rfl

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **A rotation across the dual string of the items `l`** writes every node for the dual of an interval of `l`. -/
theorem Record.rotBy_nodes (r : Record) (fi : ℕ) (l : List (ℕ × Bool)) {N : ℕ} (hN : N ≤ r.program.length) :
    r.program <+: (r.rotBy ops fi l).program ∧
      NodesFrom (r.rotBy ops fi l).program N r.program.length (r.rotBy ops fi l).program.length
        (fun L => wlpDualPairs L <:+: l) := by
  have hpa := pushAll_nodes r.program hN (Record.dualPairs l)
  have hpp := pushAll_prefix_w r.program (Record.dualPairs l)
  unfold Record.rotBy
  split
  · next p ws he =>
    rw [Record.rotFace_program]
    rw [he] at hpa hpp
    refine ⟨hpp, hpa.2.mono fun L h => infix_wlpDualPairs h⟩
  · exact ⟨List.prefix_refl _, NodesFrom.empty le_rfl⟩

/-- **The juxtaposition of two contents writes letters only.** -/
theorem Record.mgJuxt_nodes (r : Record) (fB fD : ℕ) {N : ℕ} {P : List (ℕ × Bool) → Prop} :
    r.program <+: (r.mgJuxt ops fB fD).program ∧
      NodesFrom (r.mgJuxt ops fB fD).program N r.program.length (r.mgJuxt ops fB fD).program.length P := by
  unfold Record.mgJuxt
  split
  · simp only [Record.pushExprs_program]
    refine ⟨List.prefix_append _ _, nodesFrom_letters _ fun x hx => ?_⟩
    simp only [mgWireNodes, List.mem_map] at hx
    obtain ⟨b, -, rfl⟩ := hx
    exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  · exact ⟨List.prefix_refl _, NodesFrom.empty le_rfl⟩

/-- **The closing against the crossing of the node `p`** writes at most the dual of `p`. -/
theorem Record.mgClose_nodes (r : Record) (fi pos p : ℕ) (inv : Bool) {N : ℕ} (hN : N ≤ r.program.length) :
    r.program <+: (r.mgClose fi pos p inv).program ∧
      NodesFrom (r.mgClose fi pos p inv).program N r.program.length (r.mgClose fi pos p inv).program.length
        (fun L => L = [(p, true)]) := by
  have key : ∀ r₀ : Record, (r₀ = r ∨ r₀ = { r with program := r.program ++ [.dual p] }) →
      (r.mgClose fi pos p inv).program = r₀.program → r.program <+: r₀.program ∧
        NodesFrom r₀.program N r.program.length r₀.program.length (fun L => L = [(p, true)]) := by
    rintro r₀ (rfl | rfl) -
    · exact ⟨List.prefix_refl _, NodesFrom.empty le_rfl⟩
    · refine ⟨List.prefix_append _ _, fun q hq hq' _ => ?_⟩
      have : q = r.program.length := by simp at hq'; omega
      subst this
      exact ⟨[(p, true)], .inr ⟨p, [(p, false)], by simp [List.getD_eq_getElem?_getD], .atom p,
        by rw [wlpDualPairs_single]; rfl⟩, rfl⟩
  set r₀ : Record := if inv then { r with program := r.program ++ [.dual p] } else r with hr₀
  have hprog : (r.mgClose fi pos p inv).program = r₀.program := by
    unfold Record.mgClose
    simp only [← hr₀]
    split
    · simp [Record.setForm, Record.setContent, Record.pushExprs_program]
    · rfl
  have h₀ : r₀ = r ∨ r₀ = { r with program := r.program ++ [.dual p] } := by
    cases inv
    · exact .inl rfl
    · exact .inr rfl
  rw [hprog]
  exact key r₀ h₀ hprog

/-- **The nodes of the merge**: every node the content of the merged face writes reads the dual of an interval of the
items `U S`, of the items of the disk before `P`, or of the items `V`, or is the dual of the node of `S`. -/
def MergeNodesTgt (r : Record) (i : ℕ) (vis : Bool) (L : List (ℕ × Bool)) : Prop :=
  wlpDualPairs L <:+: (r.mgU i ++ r.mgS i vis).map r.itemPair ∨ wlpDualPairs L <:+: (r.mgDiskPre i vis).map r.itemPair ∨
    (∃ it ∈ r.mgS i vis, L = [(it.node, true)]) ∨ wlpDualPairs L <:+: (r.mgV i vis).map r.itemPair

theorem Record.mgContent_nodes (r : Record) (i : ℕ) (vis : Bool) {N : ℕ} (hN : N ≤ r.program.length) :
    r.program <+: (r.mgContent i vis ops).program ∧
      NodesFrom (r.mgContent i vis ops).program N r.program.length (r.mgContent i vis ops).program.length
        (MergeNodesTgt r i vis) := by
  unfold Record.mgContent
  simp only
  set r₁ := r.rotBy ops (r.faceIdx (r.graph.mgKz i)) ((r.mgU i ++ r.mgS i vis).map r.itemPair)
  set r₂ := r₁.rotBy ops (r.faceIdx i) ((r.mgDiskPre i vis).map r.itemPair)
  set r₃ := r₂.mgJuxt ops (r.faceIdx (r.graph.mgKz i)) (r.faceIdx i)
  obtain ⟨p₁, n₁⟩ := r.rotBy_nodes ops (r.faceIdx (r.graph.mgKz i)) ((r.mgU i ++ r.mgS i vis).map r.itemPair) hN
  obtain ⟨p₂, n₂⟩ := r₁.rotBy_nodes ops (r.faceIdx i) ((r.mgDiskPre i vis).map r.itemPair)
    (le_trans hN p₁.length_le)
  obtain ⟨p₃, n₃⟩ := r₂.mgJuxt_nodes ops (r.faceIdx (r.graph.mgKz i)) (r.faceIdx i) (N := N)
    (P := MergeNodesTgt r i vis)
  have m₃ : r.program <+: r₃.program ∧ NodesFrom r₃.program N r.program.length r₃.program.length
      (MergeNodesTgt r i vis) :=
    ⟨p₁.trans (p₂.trans p₃), NodesFrom.append (mid := r₂.program.length)
      (NodesFrom.append (mid := r₁.program.length) ((n₁.mono fun L h => .inl h).of_prefix (p₂.trans p₃) le_rfl)
        ((n₂.mono fun L h => .inr (.inl h)).of_prefix p₃ le_rfl)) n₃⟩
  have hN₃ : N ≤ r₃.program.length := le_trans hN m₃.1.length_le
  have m₄ : ∀ r₄ : Record, (r₄ = r₃ ∨ ∃ it ∈ r.mgS i vis, ∃ pos inv,
      r₄ = r₃.mgClose (r.faceIdx (r.graph.mgKz i)) pos it.node inv) →
      r.program <+: r₄.program ∧ NodesFrom r₄.program N r.program.length r₄.program.length (MergeNodesTgt r i vis) := by
    rintro r₄ (rfl | ⟨it, hit, pos, inv, rfl⟩)
    · exact m₃
    · obtain ⟨p₄, n₄⟩ := r₃.mgClose_nodes (r.faceIdx (r.graph.mgKz i)) pos it.node inv hN₃
      exact ⟨m₃.1.trans p₄, NodesFrom.append (m₃.2.of_prefix p₄ le_rfl)
        (n₄.mono fun L h => .inr (.inr (.inl ⟨it, hit, h⟩)))⟩
  have hsel := m₄ (match r.mgS i vis with
    | [it] => r₃.mgClose (r.faceIdx (r.graph.mgKz i))
        (itemsString r.program ((r.mgV i vis ++ r.mgU i).map r.itemPair)).length it.node (r.itemInv it)
    | _ => r₃) (by
      split
      · next it h => exact .inr ⟨it, by rw [h]; exact List.mem_singleton_self _, _, _, rfl⟩
      · exact .inl rfl)
  obtain ⟨p₅, n₅⟩ := Record.rotBy_nodes ops (match r.mgS i vis with
    | [it] => r₃.mgClose (r.faceIdx (r.graph.mgKz i))
        (itemsString r.program ((r.mgV i vis ++ r.mgU i).map r.itemPair)).length it.node (r.itemInv it)
    | _ => r₃) (r.faceIdx (r.graph.mgKz i)) ((r.mgV i vis).map r.itemPair) (N := N) (le_trans hN hsel.1.length_le)
  exact ⟨hsel.1.trans p₅, NodesFrom.append (hsel.2.of_prefix p₅ le_rfl)
    (n₅.mono fun L h => .inr (.inr (.inr h)))⟩

/-- **The merge on records writes what the content of the merged face writes.** -/
theorem Record.mergeOp_nodes (r : Record) (i : ℕ) (vis : Bool) {N : ℕ} (hN : N ≤ r.program.length) :
    r.program <+: (r.mergeOp i vis ops).program ∧
      NodesFrom (r.mergeOp i vis ops).program N r.program.length (r.mergeOp i vis ops).program.length
        (MergeNodesTgt r i vis) :=
  r.mgContent_nodes ops i vis hN

/-- **The closing of the dead root** writes at most the dual of the node of the root crossing. -/
theorem Record.rootCloseOp_nodes (r : Record) (fi pos v : ℕ) (ρ : ℕ × ℕ × Bool) {N : ℕ}
    (hN : N ≤ r.program.length) :
    r.program <+: (r.rootCloseOp fi pos v ρ).program ∧
      NodesFrom (r.rootCloseOp fi pos v ρ).program N r.program.length (r.rootCloseOp fi pos v ρ).program.length
        (fun L => L = [(ρ.2.1, true)]) :=
  r.mgClose_nodes fi pos ρ.2.1 (!ρ.2.2) hN

/-- **The merge with the dead root closed** writes every node for the items of the merge or the root crossing. -/
theorem Record.mergeCloseRoot_nodes (r : Record) (i : ℕ) (vis : Bool) {N : ℕ} (hN : N ≤ r.program.length) :
    r.program <+: (r.mergeCloseRoot ops i vis).program ∧
      NodesFrom (r.mergeCloseRoot ops i vis).program N r.program.length (r.mergeCloseRoot ops i vis).program.length
        (fun L => MergeNodesTgt r i vis L ∨ ∃ ρ, r.mgRoot i vis = some ρ ∧ L = [(ρ.2.1, true)]) := by
  obtain ⟨p₁, n₁⟩ := r.mergeOp_nodes ops i vis hN
  have base : r.program <+: (r.mergeOp i vis ops).program ∧
      NodesFrom (r.mergeOp i vis ops).program N r.program.length (r.mergeOp i vis ops).program.length
        (fun L => MergeNodesTgt r i vis L ∨ ∃ ρ, r.mgRoot i vis = some ρ ∧ L = [(ρ.2.1, true)]) :=
    ⟨p₁, n₁.mono fun L h => .inl h⟩
  unfold Record.mergeCloseRoot
  split
  · next ρ hρ =>
    split
    · obtain ⟨p₂, n₂⟩ := (r.mergeOp i vis ops).rootCloseOp_nodes _ _ _
        (ρ.1, ρ.2.1, r.itemInv ⟨ρ.1, some true, ρ.2.1⟩) (le_trans hN p₁.length_le)
      exact ⟨p₁.trans p₂, NodesFrom.append ((n₁.mono fun L h => .inl h).of_prefix p₂ le_rfl)
        (n₂.mono fun L h => .inr ⟨ρ, hρ, h⟩)⟩
    · exact base
  · exact base

end SymPlGH.Paper.Section14Record
