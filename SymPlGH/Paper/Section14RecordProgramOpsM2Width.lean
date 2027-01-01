module

public import SymPlGH.Paper.Section14RecordProgramOpsM2Spec

/-!
# The width after the contraction (proof of Lemma 14.23)

The contraction (`m2Op`) keeps the faces, writes at most one form, and writes one node of positive width (the snake
`rotMap` of the rotation); its dart code has five lists of one entry for each surviving dart (`m2Op_graph_width`).
The other parts of the width of the new record are bounded by `|G|` on a record of the run (`width_parts_le`). So
the width grows by at most `400 (|G| + 1)²` when the new record is a record of the run (`m2Op_width_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## The stages -/

theorem exprWidth_append (r : Record) (l : List ENode) :
    (l.map ENode.width).sum + r.exprWidth = ({ r with exprs := r.exprs ++ l } : Record).exprWidth := by
  simp [Record.exprWidth, List.map_append, List.sum_append, Nat.add_comm]

theorem rotateNodes_width (ops : KitFormOps K Kt letters bank Gen) (r : Record) (f : BVForm) (p k : ℕ) :
    ((rotateNodes ops r f p k).map ENode.width).sum = 1 := by
  simp only [rotateNodes, rotSideNode]
  cases f.right <;> cases f.left <;> simp [ENode.width]

/-- **The rotation of a content** keeps the dart code, the faces and the forms, and writes width one at most. -/
theorem rotFace_parts (ops : KitFormOps K Kt letters bank Gen) (r : Record) (fi p k : ℕ) :
    (r.rotFace ops fi p k).graph = r.graph ∧ (r.rotFace ops fi p k).faces.length = r.faces.length ∧
      (r.rotFace ops fi p k).forms.length = r.forms.length ∧
      (r.rotFace ops fi p k).exprWidth ≤ r.exprWidth + 1 := by
  unfold Record.rotFace
  split
  · exact ⟨rfl, rfl, rfl, by omega⟩
  · next fm _ =>
      have hw := rotateNodes_width ops r fm p k
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [Record.setForm, Record.setContent, Record.pushExprs_eq]
      · simp [Record.setForm, Record.setContent, Record.pushExprs_eq]
      · simp [Record.setForm, Record.setContent, Record.pushExprs_eq]
      · have := exprWidth_append r (rotateNodes ops r fm p k)
        simp only [Record.setForm, Record.setContent, Record.pushExprs_eq] at this ⊢
        unfold Record.exprWidth at this ⊢
        simp only at this ⊢
        omega

theorem m2RotStage_parts (ops : KitFormOps K Kt letters bank Gen) (r : Record) (d : ℕ) :
    (m2RotStage ops r d).graph = r.graph ∧ (m2RotStage ops r d).faces.length = r.faces.length ∧
      (m2RotStage ops r d).forms.length = r.forms.length ∧
      (m2RotStage ops r d).exprWidth ≤ r.exprWidth + 1 := by
  unfold m2RotStage
  split_ifs
  · exact rotFace_parts ops _ _ _ _
  · exact ⟨rfl, rfl, rfl, by omega⟩

theorem cupChain_width (ws : WordProgram) (ps : List ℕ) (a i n : ℕ) :
    ((cupChain ws ps a i n).map ENode.width).sum = 0 := by
  rw [cupChain_eq]
  simp [List.map_map, Function.comp_def, ENode.width]

/-- **The contraction with its cups**: the dart code after the contraction, the faces kept, at most one more form,
no more width. -/
theorem m2Core_parts (r r' : Record) (d : ℕ) (h : m2Core r d = some r') :
    r'.graph = r.graph.m2Code (r.m2z d) ∧ r'.faces.length = r.faces.length ∧ r'.forms.length ≤ r.forms.length + 1 ∧
      r'.exprWidth = r.exprWidth := by
  unfold m2Core at h
  simp only [Option.some.injEq] at h
  subst h
  refine ⟨rfl, by simp, ?_, ?_⟩
  · dsimp only
    split_ifs
    · omega
    · simp only [List.length_append, List.length_singleton]
      have := List.length_filter_le (fun fm : BVForm => decide (fm.node ≠ ((r.faces.find? fun f => decide
        (r.graph.m2ra (r.m2z d) ∈ f.1)).getD ([], [], 0)).2.2)) r.forms
      omega
  · unfold Record.exprWidth
    simp only [List.map_append, List.sum_append, cupChain_width]
    omega

theorem m2CloseStage_parts (dead : Bool) (top pos y : ℕ) (r : Record) :
    (m2CloseStage dead top pos y r).graph = r.graph ∧ (m2CloseStage dead top pos y r).faces.length = r.faces.length ∧
      (m2CloseStage dead top pos y r).forms.length = r.forms.length ∧
      (m2CloseStage dead top pos y r).exprWidth = r.exprWidth := by
  unfold m2CloseStage
  cases dead
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨rfl, by simp, by simp, ?_⟩
    simp [Record.exprWidth, ENode.width]

/-- **The parts of the contraction**: its dart code is that of the contraction, it keeps the faces, writes at most
one form and width one at most. -/
theorem m2Op_parts (ops : KitFormOps K Kt letters bank Gen) (r r' : Record) (d : ℕ) (h : m2Op ops r d = some r') :
    r'.graph = r.graph.m2Code (r.m2z d) ∧ r'.faces.length = r.faces.length ∧ r'.forms.length ≤ r.forms.length + 1 ∧
      r'.exprWidth ≤ r.exprWidth + 1 := by
  unfold m2Op at h
  dsimp only at h
  rcases hc : m2Core (m2RotStage ops r d) d with _ | r₂
  · rw [hc] at h; exact absurd h (by simp)
  · rw [hc, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨g₁, f₁, m₁, w₁⟩ := m2RotStage_parts ops r d
    obtain ⟨g₂, f₂, m₂, w₂⟩ := m2Core_parts _ _ d hc
    obtain ⟨g₃, f₃, m₃, w₃⟩ := m2CloseStage_parts ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
      ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₂
    have hz : (m2RotStage ops r d).m2z d = r.m2z d := by unfold Record.m2z; rw [g₁]
    refine ⟨by rw [g₃, g₂, g₁, hz], by rw [f₃, f₂, f₁], by omega, by omega⟩

/-- The dart code after the contraction has five lists of one entry for each surviving dart. -/
theorem m2Code_width (c : DartCode) (z : ℕ) : (c.m2Code z).width = 5 * (c.m2Code z).count := by
  simp [DartCode.m2Code, DartCode.restrict, DartCode.width]
  omega

/-! ## The parts bounded on a record of the run -/

theorem nodup_length_le {l : List ℕ} {n : ℕ} (hd : l.Nodup) (hl : ∀ i ∈ l, i < n) : l.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hd]
  calc l.toFinset.card ≤ (Finset.range n).card :=
        Finset.card_le_card fun i hi => Finset.mem_range.2 (hl i (List.mem_toFinset.1 hi))
    _ = n := Finset.card_range n

theorem RTree.one_le_nodes (t : RTree) : 1 ≤ t.nodes := by
  cases t <;> simp [RTree.nodes]

theorem hangingTrees_le (r : Record) : r.hangingTrees ≤ r.treeNodes := by
  unfold Record.hangingTrees Record.treeNodes
  have : ∀ l : List (Bool × RTree), l.length ≤ (l.map fun t => t.2.nodes).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => have := RTree.one_le_nodes a.2; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have h2 : (r.stretches.map fun s => s.2.length).sum ≤
      (r.stretches.map fun s => (s.2.map fun t => t.2.nodes).sum).sum := List.sum_le_sum fun s _ => this s.2
  omega

theorem faceDarts_eq_flatMap (r : Record) : r.faceDarts = (r.faces.flatMap Prod.fst).length := by
  simp [Record.faceDarts, List.length_flatMap]

theorem faceEntries_eq (r : Record) (h : ∀ f ∈ r.faces, f.2.1.length = f.1.length) : r.faceEntries = r.faceDarts := by
  unfold Record.faceEntries Record.faceDarts
  congr 1
  exact List.map_congr_left h

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The parts of the width bounded by `|G|` on a record of the run.** -/
theorem width_parts_le {x : Input D} {r : Record} (h : Holds D K Kt letters decs PM x r) :
    r.vertexTrees.length + r.treeNodes + r.stretches.length + r.hangingTrees + r.faceDarts + r.faceEntries +
      r.items ≤ 38 * gsize D x ∧ r.graph.count ≤ 2 * gsize D x := by
  obtain ⟨hI, -, hl, hce, -, -, -, hcr, hrd, -⟩ := h
  have hv : 0 < vertices D x := vertices_pos x
  have hT := Record.treeNodes_lt hI.normal hcr hce hrd hv
  have hit := Record.items_le_ten hI.normal hI.keyed hl
  have hs : r.stretches.length ≤ r.graph.count := by
    have := nodup_length_le hI.stretchesKeyed.1 fun i hi => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hi
      exact hI.stretchesKeyed.2 s hs
    simpa using this
  have hf : r.faceDarts ≤ r.graph.count := by
    rw [faceDarts_eq_flatMap]
    exact nodup_length_le hI.facesNodup.1 fun i hi => by
      obtain ⟨f, hf, hif⟩ := List.mem_flatMap.1 hi
      exact hI.facesNodup.2.1 f hf i hif
  have he := faceEntries_eq r hI.facesNodup.2.2
  have hh := hangingTrees_le r
  have hg : gsize D x = vertices D x + edges D x := rfl
  constructor <;> omega

end Run

/-! ## The width -/

section Size

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The width after the contraction**, when the new record is a record of the run with the counts of a move. -/
theorem m2Op_width_le (ops : KitFormOps K Kt letters bank Gen) {x : Input D} {r r' : Record} {d : ℕ}
    (h : m2Op ops r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hp : r'.programNodes ≤ r.programNodes + 83 * gsize D x + 32)
    (he : r'.exprNodes ≤ r.exprNodes + 7 * (36 * gsize D x + 20)) :
    r'.width ≤ r.width + 400 * (gsize D x + 1) ^ 2 := by
  obtain ⟨hg, hf, hm, hw⟩ := m2Op_parts ops r r' d h
  obtain ⟨hparts, hc⟩ := width_parts_le hH'
  have hgw : r'.graph.width = 5 * r'.graph.count := by rw [hg]; exact m2Code_width _ _
  have hsq : gsize D x + 1 ≤ (gsize D x + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  unfold Record.width at *
  nlinarith

end Size

end SymPlGH.Paper.Section14Record
