module

public import SymPlGH.Paper.Section14RecordMoveWLPInvStart
public import SymPlGH.Paper.Section14RecordMoveWLPContentSteps

/-!
# The program and the expressions after the move at an unshaded doubled leaf refer below (proof of Lemma 14.23)

The steps that write the content of the face beyond (`wlpContent`) keep the program referring backwards and the
expressions referring to the program (`WlpGood`, `wlpContent_good`), when the items they read are nodes of the
program. The items read are those of the face beyond, of the stretches, of the hanging trees of the leaf and the
readout leaf of (B2), and the string `U` of the hub: nodes of the program of the record (or, for the readout leaf, of
the program with the emitted vector). So after the move the program refers backwards and the expressions refer to the
program (`wlpStep_good`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem lookup_mem_of_some {β : Type} {l : List (ℕ × β)} {i : ℕ} {b : β} (h : l.lookup i = some b) : (i, b) ∈ l := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp h
  rw [e]; simp

variable {K : RecordKit} {letters : List ℕ} {r : Record}

/-- The items of a stretch are nodes of the program. -/
theorem stretchAt_items_lt (hI : StageInv K letters r) (i : ℕ) :
    ∀ it ∈ (r.stretchAt i).flatMap (fun t => t.2.ritems), it.node < r.program.length := by
  intro it hit
  unfold Record.stretchAt at hit
  rcases hl : r.stretches.lookup i with _ | l
  · rw [hl] at hit; simp at hit
  · rw [hl, Option.getD_some] at hit
    obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hit
    have hm := lookup_mem_of_some hl
    have hT : t.2 ∈ r.rtrees := List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(i, l), hm, List.mem_map.mpr ⟨t, ht, rfl⟩⟩)
    exact RTree.node_lt_of_ritems t.2 (hI.treesBelow t.2 hT) it hit

theorem stretchItems_lt (hI : StageInv K letters r) (i : ℕ) :
    ∀ it ∈ r.stretchItems i, it.node < r.program.length :=
  stretchAt_items_lt hI i

/-- The items of the tree of a vertex are nodes of the program. -/
theorem vertexTreeAt_items_lt (hI : StageInv K letters r) (i : ℕ) :
    ∀ it ∈ (r.vertexTreeAt i).ritems, it.node < r.program.length := by
  intro it hit
  unfold Record.vertexTreeAt at hit
  rcases hl : r.vertexTrees.lookup i with _ | t
  · rw [hl] at hit; simp [RTree.ritems, RForest.ritems] at hit
  · rw [hl, Option.getD_some] at hit
    have hT : t ∈ r.rtrees := List.mem_append_left _ (List.mem_map.mpr ⟨(i, t), lookup_mem_of_some hl, rfl⟩)
    exact RTree.node_lt_of_ritems t (hI.treesBelow t hT) it hit

/-- The items of the hanging trees of the leaf are nodes of the program. -/
theorem leafInterval_items_lt (hI : StageInv K letters r) (d : ℕ) :
    ∀ it ∈ (r.leafInterval d).flatMap (fun t => t.2.ritems), it.node < r.program.length := by
  intro it hit
  unfold Record.leafInterval at hit
  rw [List.flatMap_append, List.flatMap_cons, List.mem_append, List.mem_append] at hit
  rcases hit with hit | hit | hit
  · exact stretchAt_items_lt hI _ it hit
  · exact vertexTreeAt_items_lt hI d it hit
  · exact stretchAt_items_lt hI _ it hit

/-- The string `U` of the hub is a node of the program. -/
theorem hubSplit_U_lt (hI : StageInv K letters r) {i : ℕ} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt i) = some (U, cz, th)) :
    ∀ k p inv, U = some (k, p, inv) → p < r.program.length := by
  intro k p inv hU
  subst hU
  have := (hubSplit_keys_items hs).2.2
  exact vertexTreeAt_items_lt hI i ⟨k, some false, p⟩ (by rw [this]; simp [leafNear])

/-- The items of the face of a dart are nodes of the program. -/
theorem faceWith_items_lt (hI : StageInv K letters r) {i : ℕ} (hf : r.faceWith i ∈ r.faces) :
    ∀ it ∈ (r.faceWith i).2.1.flatten, it.node < r.program.length := fun it hit =>
  allItems_node_lt hI it (List.mem_flatMap.mpr ⟨_, hf, hit⟩)

/-- **The items before the far side of `U` are nodes of the program.** -/
theorem wlpPre_lt (hI : StageInv K letters r) {d : ℕ} (hf : r.faceWith (r.graph.leafKi d) ∈ r.faces) :
    ∀ it ∈ r.wlpPre d, it.node < r.program.length := by
  intro it hit
  unfold Record.wlpPre at hit
  rcases List.mem_append.mp hit with hit | hit
  · refine faceWith_items_lt hI hf it ?_
    rw [List.mem_flatten] at hit ⊢
    obtain ⟨l, hl, hit⟩ := hit
    exact ⟨l, List.mem_of_mem_drop (List.mem_reverse.mp hl), hit⟩
  · exact stretchItems_lt hI _ it hit

/-- **The items after the far side of `U` are nodes of the program.** -/
theorem wlpSuf_lt (hI : StageInv K letters r) {d : ℕ} (hf : r.faceWith (r.graph.leafKi d) ∈ r.faces)
    (U : Option (ℕ × ℕ × Bool)) : ∀ it ∈ r.wlpSuf d U, it.node < r.program.length := by
  intro it hit
  unfold Record.wlpSuf at hit
  refine faceWith_items_lt hI hf it ?_
  rcases List.mem_append.mp hit with hit | hit
  · have hit' := List.mem_of_mem_drop (List.mem_of_mem_drop hit)
    rw [List.mem_flatten]
    set e := (r.faceWith (r.graph.leafKi d)).2.1
    set j := (r.faceWith (r.graph.leafKi d)).1.idxOf (r.graph.leafKi d)
    by_cases hj : j < e.length
    · rw [List.getD_eq_getElem _ _ hj] at hit'
      exact ⟨e[j], List.getElem_mem hj, hit'⟩
    · rw [List.getD_eq_default _ _ (by omega)] at hit'
      simp at hit'
  · rw [List.mem_flatten] at hit ⊢
    obtain ⟨l, hl, hit⟩ := hit
    exact ⟨l, List.mem_of_mem_take (List.mem_reverse.mp hl), hit⟩

section Content

variable {Kt : SymPlGH.Decision.Even.Open.OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (hK : K.DetachedLocal)

include hK in
/-- **The steps of the content of the face beyond keep the program and the expressions referring below**, when the
items they read are nodes of the program. -/
theorem wlpContent_good (lk : LeafEmission) (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool)) (new : List RItem)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hlkB : Backward (r.program ++ lk.prog r d))
    (hlkE : ∀ e ∈ lk.exprs r d, e.NodesBelow (r.program ++ lk.prog r d).length)
    (hρ : (r.wlpFρ d).node < r.exprs.length)
    (hE : (r.wlpFE lk d).node < (r.exprs ++ lk.exprs r d).length)
    (hpre : ∀ it ∈ r.wlpPre d, it.node < r.program.length)
    (hsuf : ∀ it ∈ new ++ r.wlpSuf d U, it.node < (r.program ++ lk.prog r d).length)
    (hU : ∀ k p inv, U = some (k, p, inv) → p < r.program.length) :
    WlpGood (wlpContent ops lk r d U new).1 := by
  set s₀ : Record := r.wlpS₀ lk d
  have hg₀ : WlpGood s₀ := by
    refine ⟨hlkB, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact wlpNodesBelow_le (show r.program.length ≤ (r.program ++ lk.prog r d).length by simp) e (hbelow e he)
    · exact hlkE e he
  have hs₀l : s₀.exprs.length = r.exprs.length + (lk.exprs r d).length := by simp [s₀]
  have hE' : (r.wlpFE lk d).node < s₀.exprs.length := by rw [hs₀l]; simpa using hE
  obtain ⟨g₁, l₁, -, n₁, -⟩ := wlpRotStep_val ops hK hg₀ (r.wlpFρ d) (by rw [hs₀l]; omega)
    ((r.wlpPre d).map r.wlpItemPair) fun x hx => by
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
      have := hpre it hit
      show it.node < (r.program ++ lk.prog r d).length
      simp only [List.length_append]; omega
  set x₁ := wlpRotStep ops s₀ (r.wlpFρ d) ((r.wlpPre d).map r.wlpItemPair)
  obtain ⟨g₂, -, -, n₂, -⟩ := wlpJuxtStep_val ops hK g₁ (r.wlpFE lk d) x₁.2 (by omega) n₁
  set x₂ := wlpJuxtStep ops x₁.1 (r.wlpFE lk d) x₁.2
  have hext₂ : ∃ m, x₂.1.program = r.program ++ m := by
    obtain ⟨⟨a, ha⟩, -⟩ := (wlpRotStep_ext ops s₀ (r.wlpFρ d) _).trans (wlpJuxtStep_ext ops x₁.1 (r.wlpFE lk d) x₁.2)
    exact ⟨lk.prog r d ++ a, by rw [ha]; simp [s₀, List.append_assoc]⟩
  obtain ⟨m₂, hm₂⟩ := hext₂
  obtain ⟨g₃, -, -, n₃, -⟩ := wlpCloseStep_val hK g₂ x₂.2 n₂ (itemsLetters s₀.program new) U
    fun k p inv hk => by have := hU k p inv hk; rw [hm₂, List.length_append]; omega
  set x₃ := wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) U
  have hext₃ : ∃ m, x₃.1.program = (r.program ++ lk.prog r d) ++ m := by
    obtain ⟨⟨a, ha⟩, -⟩ := ((wlpRotStep_ext ops s₀ (r.wlpFρ d) _).trans
      (wlpJuxtStep_ext ops x₁.1 (r.wlpFE lk d) x₁.2)).trans
      (wlpCloseStep_ext x₂.1 x₂.2 (itemsLetters s₀.program new) U)
    exact ⟨a, ha⟩
  obtain ⟨m₃, hm₃⟩ := hext₃
  exact (wlpRotStep_val ops hK g₃ x₃.2 n₃ ((new ++ r.wlpSuf d U).map r.wlpItemPair) fun x hx => by
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    have := hsuf it hit
    show it.node < _
    rw [hm₃, List.length_append]; omega).1

end Content

variable {Kt : SymPlGH.Decision.Even.Open.OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r' : Record} {d : ℕ}

/-- **The new items and the items after the far side of `U` are nodes of the program with the emitted vector.** -/
theorem wlpNewSuf_lt (hI : StageInv K letters r) (hF : LeafFaces r d (r.leafU d))
    (hro : ∀ x, lk.readout r d = some x → x.2 < (r.program ++ lk.prog r d).length) (U : Option (ℕ × ℕ × Bool)) :
    ∀ it ∈ r.wlpNew lk d ++ r.wlpSuf d U, it.node < (r.program ++ lk.prog r d).length := by
  have hlen : r.program.length ≤ (r.program ++ lk.prog r d).length := by simp
  intro it hit
  rcases List.mem_append.mp hit with hit | hit
  · unfold Record.wlpNew at hit
    rcases List.mem_append.mp hit with hit | hit
    · have := leafInterval_items_lt hI d it hit; omega
    · unfold wlpReadout at hit
      rcases hx : lk.readout r d with _ | ⟨k, p⟩
      · rw [hx] at hit; simp [readoutItems] at hit
      · rw [hx] at hit
        simp only [Option.map_some, readoutItems, List.mem_singleton] at hit
        subst hit
        exact hro _ hx
  · have := wlpSuf_lt hI hF.beyond.1 U it hit; omega

/-- **After the move the program refers backwards and the expressions refer to the program**, from the invariants
between the stages, the shape of the faces, the forms of the contents, the program of the emitted vector referring
backwards with its expressions below it, its references, and the readout node of (B2) in its program. -/
theorem wlpStep_good (hK : K.DetachedLocal) (hI : StageInv K letters r) (hF : LeafFaces r d (r.leafU d))
    (hP : LeafForms r d) (hl : LeafRefsLaw lk r d) (hlkB : Backward (r.program ++ lk.prog r d))
    (hlkE : ∀ e ∈ lk.exprs r d, e.NodesBelow (r.program ++ lk.prog r d).length)
    (hro : ∀ x, lk.readout r d = some x → x.2 < (r.program ++ lk.prog r d).length)
    (h : wlpStep ops lk r d = some r') :
    Backward r'.program ∧ ∀ e ∈ r'.exprs, e.NodesBelow r'.program.length := by
  obtain ⟨U, cz, th, hs, -, -, -, -, hprog, hexprs, -⟩ := wlpStep_all h
  have hY := hF.beyond.1
  have hg := wlpContent_good ops hK lk r d U (r.wlpNew lk d) hI.exprsBelow hlkB hlkE
    (fρ_lt hI hP).1
    (by have := (wlpS₀_fE_free hI hF hP hl).1; simpa [wlpS₀_exprs] using this)
    (wlpPre_lt hI hY)
    (wlpNewSuf_lt hI hF hro U)
    (hubSplit_U_lt hI hs)
  rw [hprog, hexprs]
  exact hg

end SymPlGH.Paper.Section14Record
