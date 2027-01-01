module

public import SymPlGH.Paper.Section14RecordMoveWLPRunInvExprs

/-!
# The record with the emitted vector, and the references after the move (proof of Lemma 14.23)

The move at an unshaded doubled leaf at `d` (`wlpStep`) first writes the program and the expressions of the emitted
vector of (B5) after those of the record (`Record.wlpS₀`). The emitted vector is made from the stored form of the
content of the bigon (`Record.wlpFB`): its nodes refer to earlier nodes, each at most once as an argument and at most
once as a map, among the old nodes only to the node and the map of the form of the bigon, never as a map; and its form
consists of new nodes or of those of the form of the bigon, distinct and referred to by none of its nodes
(`LeafRefsLaw`).

With the invariants between the stages and a form for the content of every face, the record with the emitted vector
then refers backwards and linearly, the forms of the old content of the face beyond and of the emitted vector are free
and apart, and the contents of the other faces are free and apart from them. So the expressions after the move refer
backwards and linearly, and the contents of the faces are free (`wlpStep_refs_of_stage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The stored form of the content of the bigon. -/
abbrev Record.wlpFB (r : Record) (d : ℕ) : BVForm :=
  (r.forms.find? fun h => decide (h.node = (r.faceWith d).2.2)).getD ⟨(r.faceWith d).2.2, none, none, 0⟩

/-- **The references of the emitted vector** (B5) at the doubled leaf at `d` of a record: its nodes refer to earlier
nodes, each at most once as an argument and at most once as a map; the old nodes they refer to are the node and the
map of the form of the bigon, and the maps they apply are new nodes; the form of the emitted vector has new nodes or
those of the form of the bigon, distinct and referred to by no node of the emitted vector as an argument. -/
structure LeafRefsLaw (lk : LeafEmission) (r : Record) (d : ℕ) : Prop where
  back : ∀ (j : ℕ) (hj : j < (lk.exprs r d).length), ∀ c ∈ ((lk.exprs r d)[j]).refs, c < r.exprs.length + j
  argNodup : ((lk.exprs r d).flatMap ENode.argRefs).Nodup
  mapNodup : ((lk.exprs r d).flatMap ENode.mapRefs).Nodup
  old : ∀ c ∈ (lk.exprs r d).flatMap ENode.refs, c < r.exprs.length →
    c = (r.wlpFB d).node ∨ c = (r.wlpFB d).map
  mapNew : ∀ c ∈ (lk.exprs r d).flatMap ENode.mapRefs, r.exprs.length ≤ c
  formNode : (r.wlpFE lk d).node = (r.wlpFB d).node ∨
    (r.exprs.length ≤ (r.wlpFE lk d).node ∧ (r.wlpFE lk d).node < r.exprs.length + (lk.exprs r d).length)
  formMap : (r.wlpFE lk d).map = (r.wlpFB d).map ∨
    (r.exprs.length ≤ (r.wlpFE lk d).map ∧ (r.wlpFE lk d).map < r.exprs.length + (lk.exprs r d).length)
  formNe : (r.wlpFE lk d).node ≠ (r.wlpFE lk d).map
  formFree : (r.wlpFE lk d).node ∉ (lk.exprs r d).flatMap ENode.argRefs ∧
    (r.wlpFE lk d).map ∉ (lk.exprs r d).flatMap ENode.argRefs

/-- **The items of the emitted vector** (B5) at the doubled leaf at `d` of a record, read on the record with the
emitted vector: every node of the emitted vector has source and target items, on the program, that spell the strings
of its value; and the target of the emitted vector (the node of its form) has the items of the new items of the face
beyond (one block for each, spelling its string), then items spelling the string of the near side of `U`. -/
structure LeafLegsLaw (K : RecordKit) (lk : LeafEmission) (r : Record) (d : ℕ) : Prop where
  typed : ∀ i, r.exprs.length ≤ i → i < (r.wlpS₀ lk d).exprs.length → ∃ src tgt,
    (r.wlpS₀ lk d).exprLegs K i = some (src, tgt) ∧
    itemsWord (r.wlpS₀ lk d).program src = (nodeValue K (r.wlpS₀ lk d) i).src ∧
    itemsWord (r.wlpS₀ lk d).program tgt = (nodeValue K (r.wlpS₀ lk d) i).tgt ∧
    ∀ it ∈ src ++ tgt, it.InProgram (r.wlpS₀ lk d).program
  legs : ∃ (Ns : List (List Item)) (UI : List Item),
    (r.wlpS₀ lk d).exprLegs K (r.wlpFE lk d).node = some ([], Ns.flatten ++ UI) ∧
    List.Forall₂ (fun (it : RItem) (l : List Item) => itemsWord (r.wlpS₀ lk d).program l = (r.wlpS₀ lk d).itemWord it)
      (r.leafNew lk d) Ns ∧
    itemsWord (r.wlpS₀ lk d).program UI = (leafNear (r.leafU d)).flatMap (r.wlpS₀ lk d).itemWord

/-- **The nodes below the emitted vector** (B5) at the doubled leaf at `d` of a record: below its node, and below its
map, no node is visited twice, and every node visited is a new node or lies below the content of the bigon or below
the map of its form (below that map only, for the map of the emitted vector). -/
structure LeafBelowLaw (lk : LeafEmission) (r : Record) (d : ℕ) : Prop where
  nodeNodup : ((r.wlpS₀ lk d).below ((r.wlpS₀ lk d).exprs.length + 1) (r.wlpFE lk d).node).Nodup
  nodeSub : ∀ x ∈ (r.wlpS₀ lk d).below ((r.wlpS₀ lk d).exprs.length + 1) (r.wlpFE lk d).node,
    r.exprs.length ≤ x ∨ x ∈ r.below (r.exprs.length + 1) (r.wlpFB d).node ∨
      x ∈ r.below (r.exprs.length + 1) (r.wlpFB d).map
  mapNodup : ((r.wlpS₀ lk d).below ((r.wlpS₀ lk d).exprs.length + 1) (r.wlpFE lk d).map).Nodup
  mapSub : ∀ x ∈ (r.wlpS₀ lk d).below ((r.wlpS₀ lk d).exprs.length + 1) (r.wlpFE lk d).map,
    r.exprs.length ≤ x ∨ x ∈ r.below (r.exprs.length + 1) (r.wlpFB d).map

/-- **The map of the form of the emitted vector** (B5) has the target items of its node. -/
structure LeafMapLegs (K : RecordKit) (lk : LeafEmission) (r : Record) (d : ℕ) : Prop where
  map : ∀ T, (r.wlpS₀ lk d).exprLegs K (r.wlpFE lk d).node = some ([], T) →
    ∃ S, (r.wlpS₀ lk d).exprLegs K (r.wlpFE lk d).map = some (S, T)

/-- **The form of the emitted vector** (B5) is sound on the record with the emitted vector, and its map is generated. -/
structure LeafFormLaw (K : RecordKit) (Kt : SymPlGH.Decision.Even.Open.OpenKit) (Gen : NVal → Prop) (lk : LeafEmission)
    (r : Record) (d : ℕ) : Prop where
  sound : (r.wlpS₀ lk d).FormSoundAt K Kt (r.wlpFE lk d)
  gen : Gen (nodeValue K (r.wlpS₀ lk d) (r.wlpFE lk d).map)

theorem mapRefs_sub (e : ENode) : ∀ c ∈ e.mapRefs, c ∈ e.refs := by
  intro c hc
  cases e <;> simp_all [ENode.mapRefs, ENode.refs]

theorem allMapRefs_lt {s : Record} (hB : s.ExprsBackward) {c : ℕ} (hc : c ∈ s.exprs.flatMap ENode.mapRefs) :
    c < s.exprs.length := by
  obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
  exact allRefs_lt hB (List.mem_flatMap.mpr ⟨e, he, mapRefs_sub e c hc⟩)

/-- A stored form of a node is found by its node. -/
theorem find_form_node (forms : List BVForm) (ρ : ℕ) (h : ∃ f ∈ forms, f.node = ρ) :
    (forms.find? fun g => decide (g.node = ρ)).getD ⟨ρ, none, none, 0⟩ ∈ forms ∧
      ((forms.find? fun g => decide (g.node = ρ)).getD ⟨ρ, none, none, 0⟩).node = ρ := by
  rcases hf : forms.find? (fun g => decide (g.node = ρ)) with _ | g
  · obtain ⟨f, hf₁, hf₂⟩ := h
    exact absurd (List.find?_eq_none.mp hf f hf₁) (by simp [hf₂])
  · have h₁ := List.find?_some hf
    simp only [hf, Option.getD_some]
    exact ⟨List.mem_of_find?_eq_some hf, by simpa using h₁⟩

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ}

/-- The content of a face is a node of the expressions. -/
theorem face_content_lt {K : RecordKit} {r : Record} (hc : r.ContentItems K) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) : f.2.2 < r.exprs.length := by
  obtain ⟨its, h, -⟩ := hc f hf
  exact exprLegs_lt_of_some h

theorem wlpS₀_exprs (lk : LeafEmission) (r : Record) (d : ℕ) :
    (r.wlpS₀ lk d).exprs = r.exprs ++ lk.exprs r d := rfl

/-- The forms of the bigon and of the face beyond in a record whose faces have forms. -/
structure LeafForms (r : Record) (d : ℕ) : Prop where
  bigonMem : r.wlpFB d ∈ r.forms
  bigonNode : (r.wlpFB d).node = (r.faceWith d).2.2
  beyondMem : r.wlpFρ d ∈ r.forms
  beyondNode : (r.wlpFρ d).node = (r.faceWith (r.graph.leafKi d)).2.2

theorem leafForms_of (hFS : ∀ face ∈ r.faces, ∃ f ∈ r.forms, f.node = face.2.2)
    (hF : LeafFaces r d (r.leafU d)) : LeafForms r d :=
  ⟨(find_form_node r.forms _ (hFS _ hF.bigon.1)).1, (find_form_node r.forms _ (hFS _ hF.bigon.1)).2,
    (find_form_node r.forms _ (hFS _ hF.beyond.1)).1, (find_form_node r.forms _ (hFS _ hF.beyond.1)).2⟩

/-- Two members of a list with the same image under a map with distinct images are equal. -/
theorem eq_of_nodup_map {α β : Type} {g : α → β} {l : List α} (h : (l.map g).Nodup) {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) (e : g a = g b) : a = b :=
  List.inj_on_of_nodup_map h ha hb e

/-- A node of the record is referred to by the emitted vector only when it is the node or the map of the form of
the bigon. -/
theorem lk_refs_old (hl : LeafRefsLaw lk r d) {c : ℕ} (hc : c < r.exprs.length) (hn : c ≠ (r.wlpFB d).node)
    (hm : c ≠ (r.wlpFB d).map) : c ∉ (lk.exprs r d).flatMap ENode.refs := fun h =>
  (hl.old c h hc).elim hn hm

theorem allRefs_wlpS₀ : (r.wlpS₀ lk d).allRefs = r.allRefs ++ (lk.exprs r d).flatMap ENode.refs := by
  unfold Record.allRefs; rw [wlpS₀_exprs, List.flatMap_append]

theorem allArgRefs_wlpS₀ :
    (r.wlpS₀ lk d).allArgRefs = r.allArgRefs ++ (lk.exprs r d).flatMap ENode.argRefs := by
  unfold Record.allArgRefs; rw [wlpS₀_exprs, List.flatMap_append]

section Facts

variable (hI : StageInv K letters r) (hF : LeafFaces r d (r.leafU d)) (hP : LeafForms r d)
include hI hF hP

omit hP in
/-- The content of the bigon and that of the face beyond differ. -/
theorem bigon_ne_beyond : (r.faceWith d).2.2 ≠ (r.faceWith (r.graph.leafKi d)).2.2 := by
  intro e
  have := eq_of_nodup_map hI.contentsFree.1 hF.bigon.1 hF.beyond.1 e
  exact hF.beyond.2.2 (this ▸ hF.bigon.2)

theorem fb_node_free : (r.wlpFB d).node ∉ r.allRefs := by
  rw [hP.bigonNode]; exact hI.contentsFree.2 _ hF.bigon.1

omit hF in
theorem fb_map_free : (r.wlpFB d).map ∉ r.allArgRefs := (hI.mapsFree _ hP.bigonMem).1

omit hF in
theorem fb_lt : (r.wlpFB d).node < r.exprs.length ∧ (r.wlpFB d).map < r.exprs.length := by
  obtain ⟨src, tgt, h₁, h₂⟩ := hI.formItems _ hP.bigonMem
  exact ⟨exprLegs_lt_of_some h₁, exprLegs_lt_of_some h₂⟩

omit hF in
theorem fρ_lt : (r.wlpFρ d).node < r.exprs.length ∧ (r.wlpFρ d).map < r.exprs.length := by
  obtain ⟨src, tgt, h₁, h₂⟩ := hI.formItems _ hP.beyondMem
  exact ⟨exprLegs_lt_of_some h₁, exprLegs_lt_of_some h₂⟩

/-- A node of the face beyond's form is neither node nor map of the form of the bigon. -/
theorem fρ_apart_fb : (r.wlpFρ d).node ≠ (r.wlpFB d).node ∧ (r.wlpFρ d).node ≠ (r.wlpFB d).map ∧
    (r.wlpFρ d).map ≠ (r.wlpFB d).node ∧ (r.wlpFρ d).map ≠ (r.wlpFB d).map := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hP.beyondNode, hP.bigonNode]; exact (bigon_ne_beyond hI hF).symm
  · rw [hP.beyondNode]; exact fun e => (hI.mapsFree _ hP.bigonMem).2.2 _ hF.beyond.1 e.symm
  · rw [hP.bigonNode]; exact (hI.mapsFree _ hP.beyondMem).2.2 _ hF.bigon.1
  · intro e
    have := eq_of_nodup_map hI.formsNodup.2 hP.beyondMem hP.bigonMem e
    have h₂ := congrArg BVForm.node this
    rw [hP.beyondNode, hP.bigonNode] at h₂
    exact bigon_ne_beyond hI hF h₂.symm

omit hF hP in
/-- **The record with the emitted vector refers backwards.** -/
theorem wlpS₀_backward (hl : LeafRefsLaw lk r d) : (r.wlpS₀ lk d).ExprsBackward := by
  intro i hi c hc
  have hB := hI.exprBackward
  rw [wlpS₀_exprs, List.length_append] at hi
  by_cases hold : i < r.exprs.length
  · have e : (r.wlpS₀ lk d).exprs[i]'(by rw [wlpS₀_exprs, List.length_append]; omega) = r.exprs[i] := by
      simp [List.getElem_append_left hold]
    rw [e] at hc
    exact hB i hold c hc
  · have hi' : i - r.exprs.length < (lk.exprs r d).length := by omega
    have e : (r.wlpS₀ lk d).exprs[i]'(by rw [wlpS₀_exprs, List.length_append]; omega) =
        (lk.exprs r d)[i - r.exprs.length] := by
      simp [List.getElem_append_right (by omega : r.exprs.length ≤ i)]
    rw [e] at hc
    have := hl.back _ hi' c hc
    omega

/-- The argument references of the emitted vector are not those of the record. -/
theorem lk_arg_fresh (hl : LeafRefsLaw lk r d) :
    ∀ c ∈ (lk.exprs r d).flatMap ENode.argRefs, c ∉ r.allArgRefs := by
  intro c hc hcr
  have hlt := allArgRefs_lt hI.exprBackward hcr
  obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp hc
  rcases hl.old c (List.mem_flatMap.mpr ⟨e, he, argRefs_sub e c hce⟩) hlt with h | h
  · exact fb_node_free hI hF hP (h ▸ List.mem_flatMap.mpr
      (by obtain ⟨e', he', hc'⟩ := List.mem_flatMap.mp hcr; exact ⟨e', he', argRefs_sub e' c hc'⟩))
  · exact fb_map_free hI hP (h ▸ hcr)

/-- **The record with the emitted vector refers linearly.** -/
theorem wlpS₀_linear (hl : LeafRefsLaw lk r d) : (r.wlpS₀ lk d).ExprsLinear := by
  intro j
  have hL := hI.exprLinear j
  rw [wlpS₀_exprs, List.flatMap_append, List.flatMap_append, List.count_append, List.count_append]
  constructor
  · by_cases hj : j ∈ (lk.exprs r d).flatMap ENode.argRefs
    · have h0 : (r.exprs.flatMap ENode.argRefs).count j = 0 := List.count_eq_zero.mpr (lk_arg_fresh hI hF hP hl j hj)
      have h1 := List.nodup_iff_count_le_one.mp hl.argNodup j
      omega
    · have h0 : ((lk.exprs r d).flatMap ENode.argRefs).count j = 0 := List.count_eq_zero.mpr hj
      omega
  · by_cases hj : j ∈ (lk.exprs r d).flatMap ENode.mapRefs
    · have h0 : (r.exprs.flatMap ENode.mapRefs).count j = 0 := List.count_eq_zero.mpr fun hj' => by
        have := allMapRefs_lt hI.exprBackward hj'
        have := hl.mapNew j hj
        omega
      have h1 := List.nodup_iff_count_le_one.mp hl.mapNodup j
      omega
    · have h0 : ((lk.exprs r d).flatMap ENode.mapRefs).count j = 0 := List.count_eq_zero.mpr hj
      omega

/-- **The form of the old content of the face beyond is free** in the record with the emitted vector. -/
theorem wlpS₀_fρ_free (hl : LeafRefsLaw lk r d) : (r.wlpS₀ lk d).FreeForm (r.wlpFρ d) := by
  obtain ⟨hn, hm⟩ := fρ_lt hI hP
  obtain ⟨a₁, a₂, a₃, a₄⟩ := fρ_apart_fb hI hF hP
  have hlen : r.exprs.length ≤ (r.wlpS₀ lk d).exprs.length := by rw [wlpS₀_exprs, List.length_append]; omega
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · rw [hP.beyondNode]; exact fun e => (hI.mapsFree _ hP.beyondMem).2.2 _ hF.beyond.1 e.symm
  · rw [allArgRefs_wlpS₀, List.mem_append, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hP.beyondNode] at h
      exact hI.contentsFree.2 _ hF.beyond.1 (by
        obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp h; exact List.mem_flatMap.mpr ⟨e, he, argRefs_sub e _ hc⟩)
    · obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp h
      exact lk_refs_old hl hn a₁ a₂ (List.mem_flatMap.mpr ⟨e, he, argRefs_sub e _ hc⟩)
  · rw [allArgRefs_wlpS₀, List.mem_append, not_or]
    refine ⟨(hI.mapsFree _ hP.beyondMem).1, fun h => ?_⟩
    obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp h
    exact lk_refs_old hl hm a₃ a₄ (List.mem_flatMap.mpr ⟨e, he, argRefs_sub e _ hc⟩)

/-- **The form of the emitted vector is free** in the record with the emitted vector. -/
theorem wlpS₀_fE_free (hl : LeafRefsLaw lk r d) : (r.wlpS₀ lk d).FreeForm (r.wlpFE lk d) := by
  obtain ⟨bn, bm⟩ := fb_lt hI hP
  have hlen : (r.wlpS₀ lk d).exprs.length = r.exprs.length + (lk.exprs r d).length := by
    rw [wlpS₀_exprs, List.length_append]
  refine ⟨?_, ?_, hl.formNe, ?_, ?_⟩
  · rcases hl.formNode with h | h <;> [rw [h]; skip] <;> omega
  · rcases hl.formMap with h | h <;> [rw [h]; skip] <;> omega
  · rw [allArgRefs_wlpS₀, List.mem_append, not_or]
    refine ⟨fun h => ?_, hl.formFree.1⟩
    rcases hl.formNode with e | e
    · rw [e] at h
      exact fb_node_free hI hF hP (by
        obtain ⟨x, hx, hc⟩ := List.mem_flatMap.mp h; exact List.mem_flatMap.mpr ⟨x, hx, argRefs_sub x _ hc⟩)
    · have := allArgRefs_lt hI.exprBackward h; omega
  · rw [allArgRefs_wlpS₀, List.mem_append, not_or]
    refine ⟨fun h => ?_, hl.formFree.2⟩
    rcases hl.formMap with e | e
    · rw [e] at h; exact fb_map_free hI hP h
    · have := allArgRefs_lt hI.exprBackward h; omega

/-- **The forms of the emitted vector and of the old content of the face beyond are apart.** -/
theorem wlpS₀_apart (hl : LeafRefsLaw lk r d) :
    (r.wlpFE lk d).node ≠ (r.wlpFρ d).node ∧ (r.wlpFE lk d).node ≠ (r.wlpFρ d).map ∧
      (r.wlpFE lk d).map ≠ (r.wlpFρ d).node ∧ (r.wlpFE lk d).map ≠ (r.wlpFρ d).map := by
  obtain ⟨hn, hm⟩ := fρ_lt hI hP
  obtain ⟨a₁, a₂, a₃, a₄⟩ := fρ_apart_fb hI hF hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hl.formNode with e | e
    · rw [e]; exact Ne.symm a₁
    · omega
  · rcases hl.formNode with e | e
    · rw [e]; exact Ne.symm a₃
    · omega
  · rcases hl.formMap with e | e
    · rw [e]; exact Ne.symm a₂
    · omega
  · rcases hl.formMap with e | e
    · rw [e]; exact Ne.symm a₄
    · omega

/-- **The contents of the other faces are free and apart** from the forms of the content of the face beyond and of
the emitted vector. -/
theorem wlpS₀_contents (hl : LeafRefsLaw lk r d) :
    ∀ f ∈ r.faces, d ∉ f.1 → r.graph.leafKi d ∉ f.1 → f.2.2 < (r.wlpS₀ lk d).exprs.length ∧
      f.2.2 ∉ (r.wlpS₀ lk d).allRefs ∧
      f.2.2 ∉ [(r.wlpFρ d).node, (r.wlpFρ d).map, (r.wlpFE lk d).node, (r.wlpFE lk d).map] := by
  intro f hf hd hk
  have hlt : f.2.2 < r.exprs.length := face_content_lt hI.contentItems hf
  have hlen : (r.wlpS₀ lk d).exprs.length = r.exprs.length + (lk.exprs r d).length := by
    rw [wlpS₀_exprs, List.length_append]
  have nB : f.2.2 ≠ (r.wlpFB d).node := by
    rw [hP.bigonNode]; intro e
    have := eq_of_nodup_map hI.contentsFree.1 hf hF.bigon.1 e
    exact hd (this ▸ hF.bigon.2)
  have nBm : f.2.2 ≠ (r.wlpFB d).map := fun e => (hI.mapsFree _ hP.bigonMem).2.2 _ hf e.symm
  refine ⟨by omega, ?_, ?_⟩
  · rw [allRefs_wlpS₀, List.mem_append, not_or]
    exact ⟨hI.contentsFree.2 _ hf, lk_refs_old hl hlt nB nBm⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hP.beyondNode]; intro e
      have := eq_of_nodup_map hI.contentsFree.1 hf hF.beyond.1 e
      exact hk (this ▸ hF.beyond.2.1)
    · exact fun e => (hI.mapsFree _ hP.beyondMem).2.2 _ hf e.symm
    · rcases hl.formNode with e | e
      · rw [e]; exact nB
      · omega
    · rcases hl.formMap with e | e
      · rw [e]; exact nBm
      · omega

/-- **The references after the move**, from the invariants between the stages, the forms of the contents and the
references of the emitted vector: the expressions refer backwards and linearly and the contents are free. -/
theorem wlpStep_refs_of_stage (hl : LeafRefsLaw lk r d) (h : wlpStep ops lk r d = some r') :
    r'.ExprsLinear ∧ r'.ExprsBackward ∧ r'.ContentsFree := by
  obtain ⟨d₁, d₂, d₃, d₄⟩ := wlpS₀_apart hI hF hP hl
  exact wlpStep_refs h hI.facesNodup.1 hF.beyond (wlpS₀_linear hI hF hP hl) (wlpS₀_backward hI hl)
    (wlpS₀_fρ_free hI hF hP hl) (wlpS₀_fE_free hI hF hP hl) d₁ d₂ d₃ d₄ hI.contentsFree.1
    (wlpS₀_contents hI hF hP hl)

end Facts

end SymPlGH.Paper.Section14Record
