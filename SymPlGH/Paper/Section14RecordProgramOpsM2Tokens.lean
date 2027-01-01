module

public import SymPlGH.Paper.Section14RecordProgramOpsM2Width
public import SymPlGH.Paper.Section14RecordProgramOpsNormRun

/-!
# The numbers written by the contraction: the tools (proof of Lemma 14.23)

The tokens of a record are those of its eight fields (`tokens_allLe_iff`), a list contributing its length and the
tokens of its members (`allLe_listCode`). The numbers of a tree bound its tokens with its length (`payload_of_code`),
re-rooting adds the bound of the keys to the numbers (`rerootIn_payload`) and does not add nodes
(`rerootIn_nodes_le`); the normal form keeps the bounds of its fold (`norm_bounds`); the closing and a rotation of a
content write numbers below their arguments and the bounds of the kit (`m2CloseStage_allLe`, `rotFace_allLe`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Bounds of lists of tokens -/

/-- Every token of a list is at most `X`. -/
def AllLe (X : ℕ) (l : List ℕ) : Prop := ∀ y ∈ l, y ≤ X

theorem AllLe.mono {X Y : ℕ} {l : List ℕ} (h : AllLe X l) (hXY : X ≤ Y) : AllLe Y l := fun y hy => (h y hy).trans hXY

@[simp] theorem allLe_append {X : ℕ} {a b : List ℕ} : AllLe X (a ++ b) ↔ AllLe X a ∧ AllLe X b := by
  simp only [AllLe, List.mem_append, or_imp, forall_and]

@[simp] theorem allLe_cons {X y : ℕ} {l : List ℕ} : AllLe X (y :: l) ↔ y ≤ X ∧ AllLe X l := by
  simp [AllLe]

@[simp] theorem allLe_nil {X : ℕ} : AllLe X [] := by simp [AllLe]

@[simp] theorem allLe_natCode {X y : ℕ} : AllLe X (natCode y) ↔ y ≤ X := by simp [natCode]

theorem allLe_boolCode {X : ℕ} (hX : 1 ≤ X) (b : Bool) : AllLe X (boolCode b) := by
  cases b <;> simp [boolCode] <;> omega

@[simp] theorem allLe_pairCode {α β : Type} {X : ℕ} (f : α → List ℕ) (g : β → List ℕ) (p : α × β) :
    AllLe X (pairCode f g p) ↔ AllLe X (f p.1) ∧ AllLe X (g p.2) := by simp [pairCode]

theorem allLe_listCode {α : Type} {X : ℕ} (f : α → List ℕ) (l : List α) :
    AllLe X (listCode f l) ↔ l.length ≤ X ∧ ∀ a ∈ l, AllLe X (f a) := by
  rw [listCode, allLe_cons]
  simp only [AllLe, List.mem_flatMap]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun a ha y hy => h2 y ⟨a, ha, hy⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun y ⟨a, ha, hy⟩ => h2 a ha y hy⟩

theorem allLe_optCode {α : Type} {X : ℕ} (hX : 1 ≤ X) (f : α → List ℕ) (o : Option α) (h : ∀ a ∈ o, AllLe X (f a)) :
    AllLe X (optCode f o) := by
  cases o with
  | none => simp [optCode]
  | some a => simp only [optCode, allLe_cons]; exact ⟨hX, h a rfl⟩

/-- **The tokens of a record are those of its fields.** -/
theorem tokens_allLe_iff (X : ℕ) (r : Record) : AllLe X r.tokens ↔
    AllLe X r.graph.code ∧ AllLe X (listCode (pairCode natCode RTree.code) r.vertexTrees) ∧
    AllLe X (listCode (pairCode natCode (listCode (pairCode boolCode RTree.code))) r.stretches) ∧
    AllLe X (listCode (pairCode (listCode natCode) (pairCode (listCode (listCode RItem.code)) natCode)) r.faces) ∧
    AllLe X (listCode wordNodeCode r.program) ∧ AllLe X (listCode ENode.code r.exprs) ∧
    AllLe X (listCode BVForm.code r.forms) ∧ r.q ≤ X := by
  simp only [Record.tokens, Record.fields, recordFieldsCode, allLe_pairCode, allLe_natCode]

/-! ## Trees -/

mutual
theorem payload_of_code {P : ℕ} : ∀ t : RTree, AllLe P t.code → t.Payload P
  | .equality cs, h => payload_forest_of_code cs (by simp only [RTree.code, allLe_cons] at h; exact h.2.2)
  | .crossing key p inv c, h => by
      simp only [RTree.code, allLe_cons] at h
      exact ⟨h.2.1, h.2.2.1, payload_of_code c h.2.2.2.2⟩
  | .readout key k p d, h => by
      simp only [RTree.code, allLe_cons, allLe_nil, and_true] at h
      exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  | .corner c, h => by simp only [RTree.code, allLe_cons, allLe_nil, and_true] at h; exact h.2

theorem payload_forest_of_code {P : ℕ} : ∀ cs : RForest, AllLe P cs.code → cs.Payload P
  | .nil, _ => trivial
  | .cons t rest, h => by
      simp only [RForest.code, allLe_append] at h
      exact ⟨payload_of_code t h.1, payload_forest_of_code rest h.2⟩
end

theorem allLe_code_of_payload {P : ℕ} {t : RTree} (h : t.Payload P) : AllLe (P + 5 * t.nodes + 3) t.code := by
  intro y hy
  have := h.tokens y hy
  have := RTree.code_length_le t
  omega

theorem RForest.trees_payload {P : ℕ} : ∀ cs : RForest, cs.Payload P → ∀ t ∈ cs.trees, t.Payload P
  | .nil, _ => by simp [RForest.trees]
  | .cons t rest, h => by
      intro u hu
      simp only [RForest.trees, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact h.1
      · exact RForest.trees_payload rest h.2 u hu

mutual
/-- **Re-rooting adds the bound of the keys to the numbers.** -/
theorem rerootIn_payload {P b k : ℕ} : ∀ (t H : RTree), t.Payload P → H.Payload (b + P) →
    (t.rerootIn b k H).Payload (b + P)
  | .equality cs, H, ht, hH => by rw [RTree.rerootIn]; exact rerootIn_forest_payload cs H [] ht hH (by simp)
  | .crossing key p inv c, H, ht, hH => by
      rw [RTree.rerootIn]
      exact rerootIn_payload c _ ht.2.2 ⟨by have := ht.1; omega, by have := ht.2.1; omega, hH⟩
  | .readout _ _ _ _, H, _, hH => by rw [RTree.rerootIn]; exact hH
  | .corner _, H, _, hH => by rw [RTree.rerootIn]; exact hH

theorem rerootIn_forest_payload {P b k : ℕ} : ∀ (cs : RForest) (H : RTree) (pre : List RTree), cs.Payload P →
    H.Payload (b + P) → (∀ t ∈ pre, t.Payload P) → (RForest.rerootIn b k cs H pre).Payload (b + P)
  | .nil, H, _, _, hH, _ => by rw [RForest.rerootIn]; exact hH
  | .cons t rest, H, pre, hc, hH, hpre => by
      rw [RForest.rerootIn]
      split_ifs
      · refine rerootIn_payload t _ hc.1 (RForest.payload_ofTrees fun u hu => ?_)
        simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hu
        rcases hu with hu | rfl | hu
        · exact (RForest.trees_payload rest hc.2 u hu).mono (by omega)
        · exact hH
        · exact (hpre u hu).mono (by omega)
      · exact rerootIn_forest_payload rest H (t :: pre) hc.2 hH (by
          intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with rfl | hu
          · exact hc.1
          · exact hpre u hu)
end

theorem RForest.nodes_ofTrees' : ∀ ts : List RTree, (RForest.ofTrees ts).nodes = (ts.map RTree.nodes).sum
  | [] => rfl
  | t :: ts => by simp [RForest.ofTrees, RForest.nodes, RForest.nodes_ofTrees' ts]

theorem RForest.nodes_trees' : ∀ cs : RForest, (cs.trees.map RTree.nodes).sum = cs.nodes
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.nodes, RForest.nodes_trees' rest]

mutual
/-- **Re-rooting adds no node.** -/
theorem rerootIn_nodes_le (b k : ℕ) : ∀ (t H : RTree), (t.rerootIn b k H).nodes ≤ t.nodes + H.nodes
  | .equality cs, H => by
      have := rerootIn_forest_nodes_le b k cs H []
      simp only [RTree.rerootIn, RTree.nodes, List.map_nil, List.sum_nil] at this ⊢; omega
  | .crossing key p inv c, H => by
      have := rerootIn_nodes_le b k c (.crossing (b + key) p (!inv) H)
      simp only [RTree.rerootIn, RTree.nodes] at this ⊢; omega
  | .readout _ _ _ _, H => by simp only [RTree.rerootIn, RTree.nodes]; omega
  | .corner _, H => by simp only [RTree.rerootIn, RTree.nodes]; omega

theorem rerootIn_forest_nodes_le (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree),
    (RForest.rerootIn b k cs H pre).nodes ≤ cs.nodes + H.nodes + (pre.map RTree.nodes).sum + 1
  | .nil, H, _ => by simp only [RForest.rerootIn]; omega
  | .cons t rest, H, pre => by
      rw [RForest.rerootIn]
      split_ifs
      · have h1 := rerootIn_nodes_le b k t (.equality (RForest.ofTrees (rest.trees ++ H :: pre.reverse)))
        have h2 := RForest.nodes_ofTrees' (rest.trees ++ H :: pre.reverse)
        have h3 := RForest.nodes_trees' rest
        simp only [RTree.nodes, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_reverse,
          List.sum_reverse] at h1 h2
        simp only [RForest.nodes]
        omega
      · have := rerootIn_forest_nodes_le b k rest H (t :: pre)
        simp only [List.map_cons, List.sum_cons] at this
        simp only [RForest.nodes]
        omega
end

/-! ## The normal form -/

/-- **The normal form keeps the bounds of its fold**: after `3 |code|` rules, the tree has its numbers at most
`normP`, the program grows by nodes of numbers at most `normP` and the fresh key by at most the rules. -/
theorem norm_bounds (t : RTree) (ws₀ : WordProgram) (k₀ M : ℕ) (hM : 1 ≤ M) (htok : AllLe M t.code) :
    NormQV ws₀ k₀ M (3 * t.code.length) (((t.norm (ws₀, k₀)).1, (t.norm (ws₀, k₀)).1.spliceOne),
      (t.norm (ws₀, k₀)).2.2) ∧ NormQS ws₀ k₀ M (3 * t.code.length) (t.norm (ws₀, k₀)).2.1 := by
  have G := normGood ws₀ k₀ M
  have hinv0 : FoldAlg.Inv (NormQV ws₀ k₀ M) (NormQS ws₀ k₀ M) normμ 10 M t.code.length 0
      ((t.code, [], none, (ws₀, k₀)) : FoldAlg.FSt NormV NormS) :=
    ⟨htok, by simp, by simp, ⟨[], by simp, by simp, by simp, by simp⟩, by simp [FoldAlg.foldWeight],
      by simp [FoldAlg.totalμ]⟩
  have h := FoldAlg.inv_iterate G hM hinv0 (3 * t.code.length)
  rw [normAlg.foldStep_iterate t _ _ (by have := RTree.nodes_le_code_length t; omega),
    FoldAlg.tree_norm normAlg_isNorm] at h
  exact ⟨h.2.2.1 _ rfl, h.2.2.2.1⟩

/-! ## Forms, nodes and the closing -/

theorem bvform_allLe {X : ℕ} (hX : 1 ≤ X) (fm : BVForm) (h1 : fm.node ≤ X) (h2 : ∀ N ∈ fm.right, N ≤ X)
    (h3 : ∀ N ∈ fm.left, N ≤ X) (h4 : fm.map ≤ X) : AllLe X fm.code := by
  simp only [BVForm.code, allLe_pairCode, allLe_natCode]
  exact ⟨h1, allLe_optCode hX _ _ fun a ha => by simpa using h2 a ha,
    allLe_optCode hX _ _ fun a ha => by simpa using h3 a ha, h4⟩

theorem bvform_of_allLe {X : ℕ} {fm : BVForm} (h : AllLe X fm.code) :
    fm.node ≤ X ∧ (∀ N ∈ fm.right, N ≤ X) ∧ (∀ N ∈ fm.left, N ≤ X) ∧ fm.map ≤ X := by
  rcases fm with ⟨n, _ | R, _ | L, m⟩ <;>
    simp only [BVForm.code, allLe_pairCode, allLe_natCode, optCode, allLe_cons, allLe_nil, and_true] at h <;>
    simp only [Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, Option.some.injEq, forall_eq',
      true_and, and_true] <;> omega

/-- The tokens of a node of an expression with a tag, at most four numbers of at most `X` and no lists or tree. -/
theorem enode_allLe {X : ℕ} (hX : 4 ≤ X) (e : ENode) (h : AllLe X e.fields.2.1) (hn : e.fields.2.1.length ≤ 4)
    (hs : e.fields.2.2.1 = []) (hg : e.fields.2.2.2.1 = []) (ht : e.fields.2.2.2.2 = none) (htag : e.fields.1 ≤ 15) :
    AllLe (X + 15) e.code := by
  simp only [ENode.code, Function.comp_apply, enodeFieldsCode, allLe_pairCode, allLe_natCode]
  rw [hs, hg, ht]
  refine ⟨by omega, (allLe_listCode _ _).2 ⟨by omega, fun y hy => by simpa using (h y hy).trans (by omega)⟩,
    (allLe_listCode _ _).2 ⟨by simp, by simp⟩, (allLe_listCode _ _).2 ⟨by simp, by simp⟩,
    by simp [optCode]⟩

/-- **The closing writes numbers below the content, the letter and the node of the string.** -/
theorem m2CloseStage_allLe {Y : ℕ} (hY : 4 ≤ Y) (dead : Bool) (top pos y : ℕ) (r : Record) (h : AllLe Y r.tokens) :
    AllLe (Y + top + pos + y + 20) (m2CloseStage dead top pos y r).tokens := by
  unfold m2CloseStage
  cases dead
  · exact h.mono (by omega)
  · dsimp only
    rw [tokens_allLe_iff] at h ⊢
    obtain ⟨hg, hv, hs, hf, hp, he, hb, hq⟩ := h
    rw [allLe_listCode] at hf hp he hb
    have hfm : AllLe (Y + top) ((r.forms.find? fun fm => fm.node == top).getD ⟨top, none, none, top⟩).code := by
      rcases hfind : r.forms.find? (fun fm => fm.node == top) with _ | fm
      · simp only [hfind, Option.getD_none]
        exact bvform_allLe (by omega) _ (show top ≤ Y + top by omega) (fun N hN => by simp at hN)
          (fun N hN => by simp at hN) (show top ≤ Y + top by omega)
      · simp only [hfind, Option.getD_some]
        exact (hb.2 fm (List.mem_of_find?_eq_some hfind)).mono (by omega)
    obtain ⟨fn, fR, fL, fM⟩ := bvform_of_allLe hfm
    refine ⟨hg.mono (by omega), hv.mono (by omega), hs.mono (by omega), ?_, ?_, ?_, ?_, show r.q ≤ _ by omega⟩
    · rw [allLe_listCode]
      refine ⟨by simp; omega, fun f hf' => ?_⟩
      obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf'
      have := hf.2 f₀ hf₀
      split_ifs
      · simp only [allLe_pairCode, allLe_natCode] at this ⊢
        exact ⟨this.1.mono (by omega), this.2.1.mono (by omega), by omega⟩
      · exact this.mono (by omega)
    · rw [allLe_listCode]
      refine ⟨by simp; omega, fun w hw => ?_⟩
      rcases List.mem_append.1 hw with hw | hw
      · exact (hp.2 w hw).mono (by omega)
      · simp only [List.mem_singleton] at hw; subst hw
        simp [wordNodeCode, wordNodeFields]; omega
    · rw [allLe_listCode]
      refine ⟨by simp; omega, fun e he' => ?_⟩
      rcases List.mem_append.1 he' with he' | he'
      · exact (he.2 e he').mono (by omega)
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he'
        rcases he' with rfl | rfl
        · exact (enode_allLe (X := Y + top + pos + y + 5) (by omega) _
            (by simp only [ENode.fields, allLe_cons, allLe_nil, and_true]; omega) (by simp [ENode.fields]) rfl rfl rfl
            (by simp [ENode.fields])).mono (by omega)
        · exact (enode_allLe (X := Y + top + pos + y + 5) (by omega) _
            (by simp only [ENode.fields, allLe_cons, allLe_nil, and_true]; omega) (by simp [ENode.fields]) rfl rfl rfl
            (by simp [ENode.fields])).mono (by omega)
    · rw [allLe_listCode]
      refine ⟨by simp; omega, fun g hg' => ?_⟩
      obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg'
      split_ifs
      · exact bvform_allLe (by omega) _ (by simp; omega) (fun N hN => by simp at hN; have := fR N hN; omega)
          (fun N hN => by simp at hN; have := fL N hN; omega) (by simp; omega)
      · exact (hb.2 g₀ hg₀).mono (by omega)

/-! ## The rotation of a content -/

theorem mem_modify_or {α : Type} (g : α → α) (l : List α) (i : ℕ) (a : α) (h : a ∈ l.modify i g) :
    a ∈ l ∨ ∃ b ∈ l, a = g b := by
  rw [← map_enum_eq_modify] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  have hx2 : x.2 ∈ l := by
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem hx
    simp only [List.getElem_mapIdx] at e
    rw [← e]; exact List.getElem_mem _
  split_ifs
  · exact Or.inr ⟨x.2, hx2, rfl⟩
  · exact Or.inl hx2

section Rot

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem rotateNodes_allLe (ops : KitFormOps K Kt letters bank Gen) {Wb : ℕ} (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb)
    (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb) {Y : ℕ} (hY : 4 ≤ Y) (r : Record) (fm : BVForm) (p k : ℕ)
    (hn : r.exprs.length ≤ Y) (hf : AllLe Y fm.code) :
    ∀ e ∈ rotateNodes ops r fm p k, AllLe (Y + p + k + Wb + 20) e.code := by
  obtain ⟨fn, -, -, fM⟩ := bvform_of_allLe hf
  intro e he
  simp only [rotateNodes, List.mem_cons, List.mem_nil_iff, or_false] at he
  have side : ∀ (s : Bool) (o : Option ℕ),
      AllLe (Y + p + k + Wb + 20) (rotSideNode ops s (r.program.word p) p o).code := by
    intro s o
    cases o with
    | none =>
        exact (enode_allLe (X := Y + p + k + Wb + 5) (by omega) _
          (by simp [ENode.fields, rotSideNode, AllLe]; omega) (by simp [ENode.fields, rotSideNode])
          (by simp [ENode.fields, rotSideNode]) (by simp [ENode.fields, rotSideNode])
          (by simp [ENode.fields, rotSideNode]) (by simp [ENode.fields, rotSideNode])).mono (by omega)
    | some b =>
        have := hW s (r.program.word p) b
        refine (enode_allLe (X := Y + p + k + Wb + 5) (by omega) _ ?_ (by simp [ENode.fields, rotSideNode])
          (by simp [ENode.fields, rotSideNode]) (by simp [ENode.fields, rotSideNode])
          (by simp [ENode.fields, rotSideNode]) (by simp [ENode.fields, rotSideNode])).mono (by omega)
        simp only [rotSideNode, ENode.fields, allLe_cons, allLe_nil, and_true]
        refine ⟨by omega, by omega, ?_⟩
        cases ops.rotInv <;> simp <;> omega
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact side _ _
  · exact side _ _
  · exact (enode_allLe (X := Y + p + k + Wb + 5) (by omega) _ (by simp [ENode.fields, AllLe]; omega)
      (by simp [ENode.fields]) rfl rfl rfl (by simp [ENode.fields])).mono (by omega)
  · have := hR fm.right fm.left (r.program.word p)
    exact (enode_allLe (X := Y + p + k + Wb + 5) (by omega) _ (by simp [ENode.fields, AllLe]; omega)
      (by simp [ENode.fields]) rfl rfl rfl (by simp [ENode.fields])).mono (by omega)
  · exact (enode_allLe (X := Y + p + k + Wb + 5) (by omega) _ (by simp [ENode.fields, AllLe]; omega)
      (by simp [ENode.fields]) rfl rfl rfl (by simp [ENode.fields])).mono (by omega)

/-- **A rotation of a content writes numbers below the node, the letters and the bounds of the kit.** -/
theorem rotFace_allLe (ops : KitFormOps K Kt letters bank Gen) {Wb : ℕ} (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb)
    (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb) {Y : ℕ} (hY : 4 ≤ Y) (r : Record) (fi p k : ℕ) (h : AllLe Y r.tokens) :
    AllLe (Y + p + k + Wb + 20) (r.rotFace ops fi p k).tokens := by
  unfold Record.rotFace
  split
  · exact h.mono (by omega)
  · next fm hfm =>
      rw [tokens_allLe_iff] at h ⊢
      obtain ⟨hg, hv, hs, hf, hp, he, hb, hq⟩ := h
      rw [allLe_listCode] at hf he hb
      have hfm' : AllLe Y fm.code := hb.2 fm (List.mem_of_find?_eq_some hfm)
      obtain ⟨fn, fR, fL, fM⟩ := bvform_of_allLe hfm'
      have hR' := rotateNodes_allLe ops hW hR hY r fm p k he.1 hfm'
      simp only [Record.setForm, Record.setContent, Record.pushExprs_eq]
      refine ⟨hg.mono (by omega), hv.mono (by omega), hs.mono (by omega), ?_, hp.mono (by omega), ?_, ?_, by omega⟩
      · rw [allLe_listCode]
        refine ⟨by simp; omega, fun f hf' => ?_⟩
        rcases mem_modify_or _ _ _ _ hf' with hf₀ | ⟨f₀, hf₀, rfl⟩
        · exact (hf.2 f hf₀).mono (by omega)
        · have := hf.2 f₀ hf₀
          simp only [allLe_pairCode, allLe_natCode] at this ⊢
          exact ⟨this.1.mono (by omega), this.2.1.mono (by omega), by omega⟩
      · rw [allLe_listCode]
        refine ⟨by simp [rotateNodes]; omega, fun e he' => ?_⟩
        rcases List.mem_append.1 he' with he' | he'
        · exact (he.2 e he').mono (by omega)
        · exact hR' e he'
      · rw [allLe_listCode]
        refine ⟨by simp; omega, fun g hg' => ?_⟩
        obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg'
        split_ifs
        · exact bvform_allLe (by omega) _ (by simp [rotateForm]; omega)
            (fun N hN => by
              simp only [rotateForm, Option.mem_def, Option.map_eq_some_iff] at hN
              obtain ⟨b, -, rfl⟩ := hN; have := hW true (r.program.word p) b; omega)
            (fun N hN => by
              simp only [rotateForm, Option.mem_def, Option.map_eq_some_iff] at hN
              obtain ⟨b, -, rfl⟩ := hN; have := hW false (r.program.word p) b; omega)
            (by simp [rotateForm]; omega)
        · exact (hb.2 g₀ hg₀).mono (by omega)

/-- A node appended to the program, of numbers at most `Z`. -/
theorem pushWord_allLe {Y Z : ℕ} (hY : 4 ≤ Y) (r : Record) (n : WordNode ℕ ℕ) (hn : AllLe Z (wordNodeCode n))
    (h : AllLe Y r.tokens) : AllLe (Y + Z + 4) (r.pushWord n).tokens := by
  rw [tokens_allLe_iff] at h ⊢
  obtain ⟨hg, hv, hs, hf, hp, he, hb, hq⟩ := h
  rw [allLe_listCode] at hp
  refine ⟨hg.mono (by omega), hv.mono (by omega), hs.mono (by omega), hf.mono (by omega), ?_, he.mono (by omega),
    hb.mono (by omega), by simp [Record.pushWord]; omega⟩
  rw [allLe_listCode]
  refine ⟨by simp [Record.pushWord]; omega, fun w hw => ?_⟩
  simp only [Record.pushWord, List.mem_append, List.mem_singleton] at hw
  rcases hw with hw | rfl
  · exact (hp.2 w hw).mono (by omega)
  · exact hn.mono (by omega)

theorem map_modify_fixed {α β : Type} (g : α → α) (h : α → β) (hg : ∀ a, h (g a) = h a) (l : List α) (i : ℕ) :
    (l.modify i g).map h = l.map h := by
  apply List.ext_getElem (by simp)
  intro n h₁ h₂
  simp only [List.getElem_map, List.getElem_modify]
  split_ifs <;> simp [hg]

/-- **The width of a rotated content**: five more expressions, one more of width. -/
theorem rotFace_width (ops : KitFormOps K Kt letters bank Gen) (r : Record) (fi p k : ℕ) :
    (r.rotFace ops fi p k).width ≤ r.width + 6 := by
  unfold Record.rotFace
  split
  · omega
  · next fm _ =>
      have hw := rotateNodes_width ops r fm p k
      have hl : (rotateNodes ops r fm p k).length = 5 := rfl
      simp only [Record.setForm, Record.setContent, Record.pushExprs_eq, Record.width, Record.faceDarts,
        Record.faceEntries, Record.items, Record.programNodes, Record.exprNodes, Record.exprWidth, Record.treeNodes,
        Record.hangingTrees, List.length_map, List.length_append, List.map_append, List.sum_append,
        List.length_modify]
      rw [map_modify_fixed (fun f : List ℕ × List (List RItem) × ℕ => (f.1, f.2.1, r.exprs.length + 4))
          (fun f => f.1.length) (fun _ => rfl),
        map_modify_fixed (fun f : List ℕ × List (List RItem) × ℕ => (f.1, f.2.1, r.exprs.length + 4))
          (fun f => f.2.1.length) (fun _ => rfl),
        map_modify_fixed (fun f : List ℕ × List (List RItem) × ℕ => (f.1, f.2.1, r.exprs.length + 4))
          (fun f => f.2.1.flatten.length) (fun _ => rfl)]
      omega

/-- The width of a record with one more node of the program. -/
theorem pushWord_width (r : Record) (n : WordNode ℕ ℕ) : (r.pushWord n).width = r.width + 1 := by
  simp [Record.pushWord, Record.width, Record.programNodes, Record.treeNodes, Record.hangingTrees, Record.faceDarts,
    Record.faceEntries, Record.items, Record.exprNodes, Record.exprWidth]
  omega

end Rot

end SymPlGH.Paper.Section14Record
