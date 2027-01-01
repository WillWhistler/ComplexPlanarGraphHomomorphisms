module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvItems
public import SymPlGH.Paper.Section14RecordExprsRefs

/-!
# The expressions after the pass of a deleted corner (proof of Theorem 14.10, `Clearing`, on records)

The pass appends two chains of placed cups (`cupChain`): the cups of the pieces of the moved stretch on the content
of the face of `k`, and the same cups on the map of the base-vector form of that content; the face of `k` takes the
last cup of the first chain as its content, and the form of the last cups replaces the old form.

From the invariants between the stages at the record before the pass: the record after it extends the old one
(`passRec_extends`); its expressions refer to earlier nodes (`passRec_exprsBackward`), each node at most once
(`passRec_exprsLinear`), to the program (`passRec_exprsBelow`), typecheck at their composites
(`passRec_exprTyped`) and have their fixed tensors at few letters (`passRec_fixedArity`); the contents are free
(`passRec_contentsFree`); every fixed scalar lies below a content or the map of a form (`passRec_scalarsReached`);
the forms stand at distinct nodes with distinct maps, referred to by none and no content
(`passRec_formsNodup`, `passRec_mapsFree`), with their wires in the banks (`passRec_formsInBanks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

/-! ## The face of `k` and its form -/

theorem passCupFace_mem (hface : ∃ f ∈ r.faces, k ∈ f.1) :
    r.passCupFace k ∈ r.faces ∧ k ∈ (r.passCupFace k).1 := by
  obtain ⟨f, hf, hk⟩ := hface
  have hsome : (r.faces.find? fun f => decide (k ∈ f.1)).isSome := by
    rw [List.find?_isSome]; exact ⟨f, hf, by simpa using hk⟩
  obtain ⟨f₀, hf₀⟩ := Option.isSome_iff_exists.mp hsome
  have hm := List.mem_of_find?_eq_some hf₀
  have hp := List.find?_some hf₀
  simp only [Record.passCupFace, hf₀, Option.getD_some]
  exact ⟨hm, by simpa using hp⟩

theorem passForm_mem (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2) :
    r.passForm k ∈ r.forms ∧ (r.passForm k).node = (r.passCupFace k).2.2 := by
  obtain ⟨fm, hfm, hn⟩ := hform
  have hsome : (r.forms.find? fun fm => fm.node == (r.passCupFace k).2.2).isSome := by
    rw [List.find?_isSome]; exact ⟨fm, hfm, by simpa using hn⟩
  obtain ⟨f₀, hf₀⟩ := Option.isSome_iff_exists.mp hsome
  have hm := List.mem_of_find?_eq_some hf₀
  have hp := List.find?_some hf₀
  simp only [Record.passForm, hf₀, Option.getD_some]
  exact ⟨hm, by simpa using hp⟩

/-! ## The new nodes -/

section Chains

variable (hS : StageInv K letters r) (hs : PassSpot r k)

include hS hs in
theorem passRec_extends : r.Extends (r.passRec k) :=
  ⟨by rw [passRec_program hs.fz_ne]; exact (passWs_facts hS hs).1,
    ⟨_, by rw [passRec_exprs hs.fz_ne, List.append_assoc]⟩⟩

include hs in
theorem length_passRec_exprs :
    (r.passRec k).exprs.length = r.exprs.length + (r.passPn k).length + (r.passPn k).length := by
  rw [passRec_exprs hs.fz_ne]; simp [length_cupChain]; omega

include hs in
/-- The node at `n₀ + j` is the `j`-th cup on the content. -/
theorem passRec_getElem_first (j : ℕ) (hj : j < (r.passPn k).length) :
    ∃ hi : r.exprs.length + j < (r.passRec k).exprs.length, (r.passRec k).exprs[r.exprs.length + j] =
      .placeCup ((r.passPn k)[j]) (if j = 0 then (r.passCupFace k).2.2 else r.exprs.length + j - 1)
        (r.passPos k + nodesLetters (r.passRec k).program ((r.passPn k).take j)) := by
  have hl := length_passRec_exprs hs
  refine ⟨by omega, ?_⟩
  have hj' : j < (cupChain (r.passWs k) (r.passPn k) (r.passCupFace k).2.2 (r.passPos k) r.exprs.length).length := by
    rw [length_cupChain]; exact hj
  simp only [passRec_exprs hs.fz_ne]
  rw [List.getElem_append_left (by simp [length_cupChain]; omega), List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [getElem_cupChain _ _ _ _ _ j hj', passRec_program hs.fz_ne]

include hs in
/-- The node at `n₁ + j` is the `j`-th cup on the map of the form. -/
theorem passRec_getElem_second (j : ℕ) (hj : j < (r.passPn k).length) :
    ∃ hi : r.exprs.length + (r.passPn k).length + j < (r.passRec k).exprs.length,
      (r.passRec k).exprs[r.exprs.length + (r.passPn k).length + j] =
      .placeCup ((r.passPn k)[j]) (if j = 0 then (r.passForm k).map else r.exprs.length + (r.passPn k).length + j - 1)
        (r.passPos k + nodesLetters (r.passRec k).program ((r.passPn k).take j)) := by
  have hl := length_passRec_exprs hs
  refine ⟨by omega, ?_⟩
  have hj' : j < (cupChain (r.passWs k) (r.passPn k) (r.passForm k).map (r.passPos k)
      (r.exprs.length + (r.passPn k).length)).length := by
    rw [length_cupChain]; exact hj
  simp only [passRec_exprs hs.fz_ne]
  rw [List.getElem_append_right (by simp [length_cupChain])]
  simp only [List.length_append, length_cupChain, Nat.add_sub_cancel_left]
  rw [getElem_cupChain _ _ _ _ _ j hj', passRec_program hs.fz_ne]

include hs in
/-- A new node of the expressions is a cup of one of the two chains. -/
theorem passRec_new_cases (i : ℕ) (hi : i < (r.passRec k).exprs.length) (hold : r.exprs.length ≤ i) :
    (∃ j, ∃ _ : j < (r.passPn k).length, i = r.exprs.length + j) ∨
      ∃ j, ∃ _ : j < (r.passPn k).length, i = r.exprs.length + (r.passPn k).length + j := by
  have hl := length_passRec_exprs hs
  by_cases h1 : i < r.exprs.length + (r.passPn k).length
  · exact Or.inl ⟨i - r.exprs.length, by omega, by omega⟩
  · exact Or.inr ⟨i - r.exprs.length - (r.passPn k).length, by omega, by omega⟩

include hs in
theorem passPn_ne : r.passPn k ≠ [] := by
  intro h
  have := length_pieceNodes r.program (intervalPieces (r.passFz k))
  rw [show pieceNodes r.program (intervalPieces (r.passFz k)) = r.passPn k from rfl, h] at this
  exact hs.pieces_ne (List.length_eq_zero_iff.mp this.symm)

end Chains

/-! ## The invariants of the expressions -/

section Invariants

variable (hS : StageInv K letters r) (hs : PassSpot r k)
  (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2)

include hS hs in
/-- The content of the face of `k` is a node of the expressions, referred to by none. -/
theorem pass_content_facts : (r.passCupFace k).2.2 < r.exprs.length ∧
    (r.passCupFace k).2.2 ∉ r.exprs.flatMap ENode.refs := by
  obtain ⟨hm, -⟩ := passCupFace_mem hs.face_k
  obtain ⟨its, hl, -⟩ := hS.contentItems _ hm
  exact ⟨lt_of_exprLegs_some hl, hS.contentsFree.2 _ hm⟩

include hS hform in
/-- The map of the form of the content is a node of the expressions, referred to by none, and no content. -/
theorem pass_map_facts : (r.passForm k).map < r.exprs.length ∧
    (r.passForm k).map ∉ r.exprs.flatMap ENode.argRefs ∧ ∀ f ∈ r.faces, (r.passForm k).map ≠ f.2.2 := by
  obtain ⟨hm, -⟩ := passForm_mem hform
  obtain ⟨src, tgt, -, hl⟩ := hS.formItems _ hm
  obtain ⟨h1, -, h2⟩ := hS.mapsFree _ hm
  exact ⟨lt_of_exprLegs_some hl, h1, h2⟩

theorem cupChain_argRefs' (ws : WordProgram) : ∀ (ps : List ℕ) (a i n : ℕ),
    (cupChain ws ps a i n).flatMap ENode.argRefs = (cupChain ws ps a i n).flatMap ENode.refs
  | [], _, _, _ => rfl
  | p :: ps, a, i, n => by
    simp only [cupChain, List.flatMap_cons]
    rw [cupChain_argRefs' ws ps]; rfl

theorem cupChain_mapRefs' (ws : WordProgram) : ∀ (ps : List ℕ) (a i n : ℕ),
    (cupChain ws ps a i n).flatMap ENode.mapRefs = []
  | [], _, _, _ => rfl
  | p :: ps, a, i, n => by
    simp only [cupChain, List.flatMap_cons]
    rw [cupChain_mapRefs' ws ps]; rfl

theorem lt_of_mem_argRefs' {r : Record} (hBk : r.ExprsBackward) {j : ℕ} (hj : j ∈ r.exprs.flatMap ENode.argRefs) :
    j < r.exprs.length :=
  lt_of_mem_refs hBk ((flatMap_sublist_of ENode.argRefs_sublist r.exprs).subset hj)

theorem not_mem_argRefs_of_refs {r : Record} {j : ℕ} (h : j ∉ r.exprs.flatMap ENode.refs) :
    j ∉ r.exprs.flatMap ENode.argRefs := fun h' => h ((flatMap_sublist_of ENode.argRefs_sublist r.exprs).subset h')

include hS hs hform in
/-- **The expressions after the pass refer to earlier nodes.** -/
theorem passRec_exprsBackward : (r.passRec k).ExprsBackward := by
  have hc := (pass_content_facts hS hs).1
  have hm := (pass_map_facts hS hform).1
  refine exprsBackward_extend (passRec_extends hS hs) hS.exprBackward fun i hi hold c hcr => ?_
  rcases passRec_new_cases hs i hi hold with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · obtain ⟨_, he⟩ := passRec_getElem_first hs j hj
    rw [he] at hcr
    simp only [ENode.refs, List.mem_singleton] at hcr
    subst hcr; split <;> omega
  · obtain ⟨_, he⟩ := passRec_getElem_second hs j hj
    rw [he] at hcr
    simp only [ENode.refs, List.mem_singleton] at hcr
    subst hcr; split <;> omega

include hS hs hform in
/-- **Each node of the expressions after the pass is referred to at most once.** -/
theorem passRec_exprsLinear : (r.passRec k).ExprsLinear := by
  obtain ⟨hc, hcf⟩ := pass_content_facts hS hs
  obtain ⟨hm, hmf, hmc⟩ := pass_map_facts hS hform
  have hc0 := (passCupFace_mem hs.face_k).1
  have hcm : (r.passForm k).map ≠ (r.passCupFace k).2.2 := hmc _ hc0
  refine exprsLinear_extend (by rw [passRec_exprs hs.fz_ne, List.append_assoc]) hS.exprLinear ?_ ?_
    (by rw [List.flatMap_append, cupChain_mapRefs', cupChain_mapRefs']; rfl)
  · rw [List.flatMap_append, cupChain_argRefs', cupChain_argRefs', List.nodup_append]
    refine ⟨nodup_refs_cupChain _ _ _ _ _ hc, nodup_refs_cupChain _ _ _ _ _ (by omega), fun a ha b hb hab => ?_⟩
    subst hab
    rcases mem_refs_cupChain _ _ _ _ _ _ ha with h1 | h1 <;>
      rcases mem_refs_cupChain _ _ _ _ _ _ hb with h2 | h2
    · exact hcm (h2.symm.trans h1)
    · omega
    · omega
    · omega
  · intro j hj hold
    rw [List.flatMap_append, cupChain_argRefs', cupChain_argRefs', List.mem_append] at hj
    have hlt := lt_of_mem_argRefs' hS.exprBackward hold
    rcases hj with hj | hj
    · rcases mem_refs_cupChain _ _ _ _ _ _ hj with h1 | h1
      · subst h1; exact not_mem_argRefs_of_refs hcf hold
      · omega
    · rcases mem_refs_cupChain _ _ _ _ _ _ hj with h1 | h1
      · subst h1; exact hmf hold
      · omega

include hS hs in
/-- **The expressions after the pass typecheck at their composites.** -/
theorem passRec_exprTyped (hK : K.DetachedLocal) : (r.passRec k).ExprTyped K := by
  have hO : OldExprs K r := ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩
  refine exprTyped_extend hO (passRec_extends hS hs) hS.exprTyped hS.exprBackward fun i hi hold => ?_
  rcases passRec_new_cases hs i hi hold with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · obtain ⟨_, he⟩ := passRec_getElem_first hs j hj
    simp only [he]
    try exact ⟨_, _, _, rfl⟩
  · obtain ⟨_, he⟩ := passRec_getElem_second hs j hj
    simp only [he]
    try exact ⟨_, _, _, rfl⟩

include hS hs in
/-- **The fixed tensors after the pass stand at few letters.** -/
theorem passRec_fixedArity : ∀ e ∈ (r.passRec k).exprs, match e with
    | .fixed _ s g => (legWord (r.passRec k).program s).length + (legWord (r.passRec k).program g).length ≤ K.arity
    | .fixedMap _ s g => (legWord (r.passRec k).program s).length + (legWord (r.passRec k).program g).length ≤ K.arity
    | _ => True := by
  refine fixedArity_extend (passRec_extends hS hs) hS.exprsBelow hS.fixedArity
    (by rw [passRec_exprs hs.fz_ne, List.append_assoc]) fun e he => ?_
  rw [List.mem_append] at he
  rcases he with he | he <;> obtain ⟨p, b, j, rfl⟩ := mem_cupChain _ _ _ _ _ _ he <;> trivial

include hS hs in
/-- **The expressions after the pass refer to the program.** -/
theorem passRec_exprsBelow : ∀ e ∈ (r.passRec k).exprs, e.NodesBelow (r.passRec k).program.length := by
  have hle := (passRec_extends hS hs).programLength_le
  obtain ⟨-, hpn⟩ := passPn_facts hS hs
  have hmem : ∀ (a i n : ℕ) (e : ENode), e ∈ cupChain (r.passWs k) (r.passPn k) a i n →
      e.NodesBelow (r.passRec k).program.length := by
    intro a i n e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rw [getElem_cupChain, passRec_program hs.fz_ne]
    exact (hpn _ _).1
  intro e he
  rw [passRec_exprs hs.fz_ne, List.mem_append, List.mem_append] at he
  rcases he with (he | he) | he
  · exact ENode.nodesBelow_le hle e (hS.exprsBelow e he)
  · exact hmem _ _ _ e he
  · exact hmem _ _ _ e he

/-! ## The contents and the forms -/

include hS hs hform in
/-- **The contents after the pass are free.** -/
theorem passRec_contentsFree : (r.passRec k).ContentsFree := by
  obtain ⟨hc, hcf⟩ := pass_content_facts hS hs
  obtain ⟨hm, hmf, hmc⟩ := pass_map_facts hS hform
  obtain ⟨hc0, hk0⟩ := passCupFace_mem hs.face_k
  have hpn := passPn_ne hs
  have hL : 0 < (r.passPn k).length := List.length_pos_iff.mpr hpn
  have hcont : ∀ f ∈ r.faces, f.2.2 < r.exprs.length := fun f hf => by
    obtain ⟨its, hl, -⟩ := hS.contentItems f hf
    exact lt_of_exprLegs_some hl
  have e₁ : (r.passRec k).faces.map (fun f => f.2.2) =
      r.faces.map fun f => if decide (k ∈ f.1) then r.exprs.length + ((r.passPn k).length - 1) else f.2.2 := by
    rw [passRec_faces hs.fz_ne, List.map_map]
    refine List.map_congr_left fun f _ => ?_
    simp only [Function.comp_apply, decide_eq_true_eq]
    split <;> simp [cupChainTop_of_ne hpn]
  have hfree := contentsFree_replace r.faces (fun f => f.2.2) (fun f => decide (k ∈ f.1))
    (r.exprs.length + ((r.passPn k).length - 1)) (r.passCupFace k).2.2 (r.exprs.flatMap ENode.refs)
    ((cupChain (r.passWs k) (r.passPn k) (r.passCupFace k).2.2 (r.passPos k) r.exprs.length ++
      cupChain (r.passWs k) (r.passPn k) (r.passForm k).map (r.passPos k)
        (r.exprs.length + (r.passPn k).length)).flatMap ENode.refs)
    hS.contentsFree.1 hS.contentsFree.2 (filter_mem_length_le r.faces Prod.fst k hS.facesNodup.1)
    _ hc0 (by simpa using hk0) rfl (fun f hf => by have := hcont f hf; omega)
    (fun j hj => by have := lt_of_mem_refs hS.exprBackward hj; omega) (fun j hj => by
      rw [List.flatMap_append, List.mem_append] at hj
      rcases hj with hj | hj
      · rcases mem_refs_cupChain _ _ _ _ _ _ hj with e | e
        · exact Or.inl e
        · exact Or.inr ⟨by omega, fun f hf => by have := hcont f hf; omega⟩
      · rcases mem_refs_cupChain _ _ _ _ _ _ hj with e | e
        · exact Or.inr ⟨by omega, fun f hf => by rw [e]; exact (hmc f hf).symm⟩
        · exact Or.inr ⟨by omega, fun f hf => by have := hcont f hf; omega⟩)
  refine ⟨by rw [e₁]; exact hfree.1, fun f' hf' => ?_⟩
  have hmem : f'.2.2 ∈ (r.passRec k).faces.map (fun f => f.2.2) := List.mem_map_of_mem hf'
  rw [e₁, List.mem_map] at hmem
  obtain ⟨f, hf, he⟩ := hmem
  rw [← he, passRec_exprs hs.fz_ne, List.append_assoc, List.flatMap_append]
  exact hfree.2 f hf

include hs in
/-- The forms other than that of the face of `k`, and the new one, after the pass. -/
theorem passRec_mem_forms (fm : BVForm) (hfm : fm ∈ (r.passRec k).forms) :
    (fm ∈ r.forms ∧ fm.node ≠ (r.passCupFace k).2.2) ∨
      fm = ⟨r.exprs.length + ((r.passPn k).length - 1), (r.passForm k).right, (r.passForm k).left,
        r.exprs.length + (r.passPn k).length + ((r.passPn k).length - 1)⟩ := by
  have hpn := passPn_ne hs
  rw [passRec_forms hs.fz_ne, List.mem_append, List.mem_filter, List.mem_singleton,
    cupChainTop_of_ne hpn, cupChainTop_of_ne hpn] at hfm
  rcases hfm with ⟨h1, h2⟩ | h1
  · exact Or.inl ⟨h1, by simpa using h2⟩
  · exact Or.inr h1

/-- The nodes of the forms are nodes of the expressions. -/
theorem form_lt' (hS : StageInv K letters r) {fm : BVForm} (hfm : fm ∈ r.forms) :
    fm.node < r.exprs.length ∧ fm.map < r.exprs.length := by
  obtain ⟨src, tgt, h1, h2⟩ := hS.formItems fm hfm
  exact ⟨lt_of_exprLegs_some h1, lt_of_exprLegs_some h2⟩

include hS hs in
/-- **The forms after the pass stand at distinct nodes and have distinct maps.** -/
theorem passRec_formsNodup : ((r.passRec k).forms.map BVForm.node).Nodup ∧
    ((r.passRec k).forms.map BVForm.map).Nodup := by
  have hpn := passPn_ne hs
  rw [passRec_forms hs.fz_ne, List.map_append, List.map_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨(hS.formsNodup.1.sublist (List.filter_sublist.map _)), List.nodup_singleton _,
    fun a ha b hb hab => ?_⟩, ⟨(hS.formsNodup.2.sublist (List.filter_sublist.map _)), List.nodup_singleton _,
    fun a ha b hb hab => ?_⟩⟩
  · simp only [List.mem_map, List.mem_filter] at ha
    obtain ⟨fm, ⟨hfm, -⟩, rfl⟩ := ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    have := (form_lt' hS hfm).1
    rw [hab, hb, cupChainTop_of_ne hpn] at this
    omega
  · simp only [List.mem_map, List.mem_filter] at ha
    obtain ⟨fm, ⟨hfm, -⟩, rfl⟩ := ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    have := (form_lt' hS hfm).2
    rw [hab, hb, cupChainTop_of_ne hpn] at this
    omega

include hS hs hform in
/-- **The maps of the forms after the pass are referred to by no node and are no content of a face.** -/
theorem passRec_mapsFree : ∀ fm ∈ (r.passRec k).forms, fm.map ∉ (r.passRec k).exprs.flatMap ENode.argRefs ∧
    (fm.map ∈ (r.passRec k).exprs.flatMap ENode.mapRefs →
      ∃ b, (r.passRec k).exprs[fm.node]? = some (.apply fm.map b)) ∧
    ∀ f ∈ (r.passRec k).faces, fm.map ≠ f.2.2 := by
  obtain ⟨hc, hcf⟩ := pass_content_facts hS hs
  obtain ⟨hm, hmf, hmc⟩ := pass_map_facts hS hform
  obtain ⟨hc0, -⟩ := passCupFace_mem hs.face_k
  obtain ⟨hfm0, hfn0⟩ := passForm_mem hform
  have hpn := passPn_ne hs
  have hL : 0 < (r.passPn k).length := List.length_pos_iff.mpr hpn
  have hcont : ∀ f ∈ r.faces, f.2.2 < r.exprs.length := fun f hf => by
    obtain ⟨its, hl, -⟩ := hS.contentItems f hf
    exact lt_of_exprLegs_some hl
  have hfaces : ∀ f' ∈ (r.passRec k).faces, ∃ f ∈ r.faces, f'.2.2 =
      if k ∈ f.1 then cupChainTop (r.passPn k) f.2.2 r.exprs.length else f.2.2 := by
    intro f' hf'
    rw [passRec_faces hs.fz_ne] at hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    exact ⟨f, hf, rfl⟩
  have hmr : ∀ j ∈ r.exprs.flatMap ENode.mapRefs, j < r.exprs.length := fun j hj =>
    lt_of_mem_refs hS.exprBackward ((flatMap_sublist_of ENode.mapRefs_sublist r.exprs).subset hj)
  have hex : ∀ i, i < r.exprs.length → (r.passRec k).exprs[i]? = r.exprs[i]? := by
    intro i hi
    rw [passRec_exprs hs.fz_ne, List.append_assoc, List.getElem?_append_left hi]
  intro fm hfm
  rcases passRec_mem_forms hs fm hfm with ⟨h1, h2⟩ | rfl
  · obtain ⟨n1, n1', n2⟩ := hS.mapsFree fm h1
    have hl := (form_lt' hS h1)
    have hne : fm.map ≠ (r.passForm k).map := by
      intro e
      have hpos := List.inj_on_of_nodup_map hS.formsNodup.2 h1 hfm0 e
      exact h2 (by rw [hpos, hfn0])
    refine ⟨?_, fun hj => ?_, fun f' hf' => ?_⟩
    · rw [passRec_exprs hs.fz_ne, List.flatMap_append, List.flatMap_append, cupChain_argRefs', cupChain_argRefs']
      simp only [List.mem_append, not_or]
      refine ⟨⟨n1, fun hj => ?_⟩, fun hj => ?_⟩
      · rcases mem_refs_cupChain _ _ _ _ _ _ hj with e | e
        · exact n2 _ hc0 e
        · omega
      · rcases mem_refs_cupChain _ _ _ _ _ _ hj with e | e
        · exact hne e
        · omega
    · rw [passRec_exprs hs.fz_ne, List.flatMap_append, List.flatMap_append, cupChain_mapRefs', cupChain_mapRefs',
        List.append_nil, List.append_nil] at hj
      obtain ⟨b, hb⟩ := n1' hj
      exact ⟨b, by rw [hex _ hl.1, hb]⟩
    · obtain ⟨f, hf, he⟩ := hfaces f' hf'
      rw [he]
      split
      · rw [cupChainTop_of_ne hpn]; omega
      · exact n2 f hf
  · refine ⟨?_, fun hj => ?_, fun f' hf' => ?_⟩
    · rw [passRec_exprs hs.fz_ne, List.flatMap_append, List.flatMap_append, cupChain_argRefs', cupChain_argRefs']
      simp only [List.mem_append, not_or]
      refine ⟨⟨fun hj => ?_, fun hj => ?_⟩, fun hj => ?_⟩
      · have := lt_of_mem_argRefs' hS.exprBackward hj; omega
      · rcases mem_refs_cupChain _ _ _ _ _ _ hj with e | e <;> omega
      · rcases mem_refs_cupChain _ _ _ _ _ _ hj with e | e <;> omega
    · exfalso
      rw [passRec_exprs hs.fz_ne, List.flatMap_append, List.flatMap_append, cupChain_mapRefs', cupChain_mapRefs',
        List.append_nil, List.append_nil] at hj
      have := hmr _ hj
      revert this
      simp only [not_lt]
      omega
    · obtain ⟨f, hf, he⟩ := hfaces f' hf'
      show _ ≠ f'.2.2
      rw [he]
      dsimp only
      split
      · rw [cupChainTop_of_ne hpn]; omega
      · have := hcont f hf; omega

include hS hs hform in
/-- **The displacement wires of the forms after the pass lie in the banks.** -/
theorem passRec_formsInBanks : ∀ fm ∈ (r.passRec k).forms, (∀ N, fm.right = some N → K.bank true (K.wire N)) ∧
    ∀ N, fm.left = some N → K.bank false (K.wire N) := by
  obtain ⟨hfm0, -⟩ := passForm_mem hform
  intro fm hfm
  rcases passRec_mem_forms hs fm hfm with ⟨h1, -⟩ | rfl
  · exact hS.formsInBanks fm h1
  · exact ⟨fun N hN => (hS.formsInBanks _ hfm0).1 N hN, fun N hN => (hS.formsInBanks _ hfm0).2 N hN⟩

/-! ## The fixed scalars -/

include hs in
/-- **The `j`-th cup of the chain on the content lies above the content.** -/
theorem passRec_below_chain (F : ℕ) :
    ∀ j, j < (r.passPn k).length → ∀ x ∈ (r.passRec k).below F (r.passCupFace k).2.2,
      x ∈ (r.passRec k).below (F + j + 1) (r.exprs.length + j)
  | 0, hj, x, hx => by
    obtain ⟨hi, he⟩ := passRec_getElem_first hs 0 hj
    simp only [Nat.add_zero] at hi he
    show x ∈ (r.passRec k).below (F + 1) r.exprs.length
    rw [Record.below.eq_2 (r.passRec k) r.exprs.length F]
    simp only [List.mem_cons, List.mem_flatMap]
    refine Or.inr ⟨(r.passCupFace k).2.2, ?_, hx⟩
    rw [List.getD_eq_getElem _ _ hi, he]
    simp [ENode.refs]
  | j + 1, hj, x, hx => by
    have ih := passRec_below_chain F j (by omega) x hx
    obtain ⟨hi, he⟩ := passRec_getElem_first hs (j + 1) hj
    rw [show F + (j + 1) + 1 = F + j + 1 + 1 by omega,
      Record.below.eq_2 (r.passRec k) (r.exprs.length + (j + 1)) (F + j + 1)]
    simp only [List.mem_cons, List.mem_flatMap]
    refine Or.inr ⟨r.exprs.length + j, ?_, ih⟩
    rw [List.getD_eq_getElem _ _ hi, he]
    simp only [ENode.refs, List.mem_singleton]
    simp

include hs in
/-- **The `j`-th cup of the chain on the map lies above the map.** -/
theorem passRec_below_chain₂ (F : ℕ) :
    ∀ j, j < (r.passPn k).length → ∀ x ∈ (r.passRec k).below F (r.passForm k).map,
      x ∈ (r.passRec k).below (F + j + 1) (r.exprs.length + (r.passPn k).length + j)
  | 0, hj, x, hx => by
    obtain ⟨hi, he⟩ := passRec_getElem_second hs 0 hj
    simp only [Nat.add_zero] at hi he
    show x ∈ (r.passRec k).below (F + 1) (r.exprs.length + (r.passPn k).length)
    rw [Record.below.eq_2 (r.passRec k) _ F]
    simp only [List.mem_cons, List.mem_flatMap]
    refine Or.inr ⟨(r.passForm k).map, ?_, hx⟩
    rw [List.getD_eq_getElem _ _ hi, he]
    simp [ENode.refs]
  | j + 1, hj, x, hx => by
    have ih := passRec_below_chain₂ F j (by omega) x hx
    obtain ⟨hi, he⟩ := passRec_getElem_second hs (j + 1) hj
    rw [show F + (j + 1) + 1 = F + j + 1 + 1 by omega,
      Record.below.eq_2 (r.passRec k) (r.exprs.length + (r.passPn k).length + (j + 1)) (F + j + 1)]
    simp only [List.mem_cons, List.mem_flatMap]
    refine Or.inr ⟨r.exprs.length + (r.passPn k).length + j, ?_, ih⟩
    rw [List.getD_eq_getElem _ _ hi, he]
    simp only [ENode.refs, List.mem_singleton]
    simp

end Invariants

end SymPlGH.Paper.Section14Record
