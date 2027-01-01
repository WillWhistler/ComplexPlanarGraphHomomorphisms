module

public import SymPlGH.Paper.Section14RecordMoveM2InvRunTyped
public import SymPlGH.Paper.Section14RecordMoveM2InvRunFaces

/-!
# The base-vector forms after the contraction (Lemma 14.8 on records, proof of Lemma 14.23)

The form of the content of the face of `ra` gives way to the form of the last cups of the two chains: its node is
the new content, its map the last cup on the old map, with the old displacement wires. So the target items of each
node and its map agree (`m2Core_formItems`), the maps of the forms are referred to by no node and are no content
(`m2Core_mapsFree`), the forms stand at distinct nodes with distinct maps (`m2Core_formsNodup`), and their displacement
wires lie in the banks (`m2Core_formsInBanks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {r r' : Record} {d : ℕ}

theorem cupChainTop_of_ne {ps : List ℕ} (h : ps ≠ []) (a n : ℕ) : cupChainTop ps a n = n + (ps.length - 1) := by
  have : 0 < ps.length := List.length_pos_iff.mpr h
  simp [cupChainTop, h]; omega

/-- The forms other than that of the face of `ra`, and the new one, after the contraction. -/
theorem m2Core_mem_forms (h : m2Core r d = some r') (hpn : r.m2Pn d ≠ []) (fm : BVForm) (hfm : fm ∈ r'.forms) :
    (fm ∈ r.forms ∧ fm.node ≠ (r.m2CupFace d).2.2) ∨
      fm = ⟨r.exprs.length + ((r.m2Pn d).length - 1), (r.m2Form d).right, (r.m2Form d).left,
        r.exprs.length + (r.m2Pn d).length + ((r.m2Pn d).length - 1)⟩ := by
  rw [m2Core_forms h, ite_eq_right_of_eq_false _ _ (eq_false hpn), List.mem_append, List.mem_filter, List.mem_singleton,
    cupChainTop_of_ne hpn, cupChainTop_of_ne hpn] at hfm
  rcases hfm with ⟨h1, h2⟩ | h1
  · exact Or.inl ⟨h1, by simpa using h2⟩
  · exact Or.inr h1

variable (hI : RunInvCore K r) (h : m2Core r d = some r') (hface : ∃ f ∈ r.faces, r.m2Ra d ∈ f.1)
  (hform : ∃ fm ∈ r.forms, fm.node = (r.m2CupFace d).2.2)
  (hcut : ∀ tgt, r.exprLegs K (r.m2CupFace d).2.2 = some ([], tgt) →
    ∃ s, splitItems r.program (r.m2Pos d) tgt = some s)

/-- The nodes of the forms are nodes of the expressions. -/
theorem form_lt (hI : RunInvCore K r) {fm : BVForm} (hfm : fm ∈ r.forms) :
    fm.node < r.exprs.length ∧ fm.map < r.exprs.length := by
  obtain ⟨src, tgt, h1, h2⟩ := hI.formItems fm hfm
  exact ⟨lt_of_exprLegs_some h1, lt_of_exprLegs_some h2⟩

include hI h hface hform hcut in
/-- **The node of each form and its map have the same target items after the contraction.** -/
theorem m2Core_formItems (hK : K.DetachedLocal) (hne : ∀ p < r'.program.length, r'.program.word p ≠ []) :
    ∀ fm ∈ r'.forms, ∃ src tgt, r'.exprLegs K fm.node = some ([], tgt) ∧ r'.exprLegs K fm.map = some (src, tgt) := by
  have hO : OldExprs K r := ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩
  have hE := m2Core_extends h
  have hold : ∀ fm ∈ r.forms, ∃ src tgt, r'.exprLegs K fm.node = some ([], tgt) ∧
      r'.exprLegs K fm.map = some (src, tgt) := by
    intro fm hfm
    obtain ⟨src, tgt, h1, h2⟩ := hI.formItems fm hfm
    obtain ⟨l1, l2⟩ := form_lt hI hfm
    refine ⟨src, tgt, ?_, ?_⟩
    · rw [exprLegs_extend hO.detached hE hO.backward hO.below (itemsOn_of_wellTyped hO.typed) _ l1, h1]
    · rw [exprLegs_extend hO.detached hE hO.backward hO.below (itemsOn_of_wellTyped hO.typed) _ l2, h2]
  by_cases hpn : r.m2Pn d = []
  · rw [m2Core_forms h, ite_eq_left_of_eq_true _ _ (eq_true hpn)]; exact hold
  · intro fm hfm
    rcases m2Core_mem_forms h hpn fm hfm with ⟨h1, -⟩ | rfl
    · exact hold fm h1
    · obtain ⟨srcm, tgt, s, -, -, -, hch⟩ := m2_chains_typed hI h hface hform hcut hK hne
      have hL : (r.m2Pn d).length - 1 < (r.m2Pn d).length := by
        have := List.length_pos_iff.mpr hpn; omega
      exact ⟨srcm, _, (hch _ hL).1.1, (hch _ hL).2.1⟩

include hI h hface hform in
/-- **The forms after the contraction stand at distinct nodes.** -/
theorem m2Core_formsNodup_nodes : (r'.forms.map BVForm.node).Nodup := by
  by_cases hpn : r.m2Pn d = []
  · rw [m2Core_forms h, ite_eq_left_of_eq_true _ _ (eq_true hpn)]; exact hI.formsNodup.1
  · rw [m2Core_forms h, ite_eq_right_of_eq_false _ _ (eq_false hpn), List.map_append, List.nodup_append]
    refine ⟨(hI.formsNodup.1.sublist (List.filter_sublist.map _)), List.nodup_singleton _, fun a ha b hb hab => ?_⟩
    simp only [List.mem_map, List.mem_filter] at ha
    obtain ⟨fm, ⟨hfm, -⟩, rfl⟩ := ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    have := (form_lt hI hfm).1
    rw [hab, hb, cupChainTop_of_ne hpn] at this
    omega

include hI h hface hform in
/-- **The forms after the contraction have distinct maps.** -/
theorem m2Core_formsNodup_maps : (r'.forms.map BVForm.map).Nodup := by
  by_cases hpn : r.m2Pn d = []
  · rw [m2Core_forms h, ite_eq_left_of_eq_true _ _ (eq_true hpn)]; exact hI.formsNodup.2
  · rw [m2Core_forms h, ite_eq_right_of_eq_false _ _ (eq_false hpn), List.map_append, List.nodup_append]
    refine ⟨(hI.formsNodup.2.sublist (List.filter_sublist.map _)), List.nodup_singleton _, fun a ha b hb hab => ?_⟩
    simp only [List.mem_map, List.mem_filter] at ha
    obtain ⟨fm, ⟨hfm, -⟩, rfl⟩ := ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    have := (form_lt hI hfm).2
    rw [hab, hb, cupChainTop_of_ne hpn] at this
    omega

theorem mapRefs_sub_refs (e : ENode) : ∀ c ∈ e.mapRefs, c ∈ e.refs := by
  intro c hc
  cases e <;> simp_all [ENode.mapRefs, ENode.refs]

include hI h hface hform in
/-- **The maps of the forms after the contraction are referred to by no node as an argument, as a map only by the
node of their form, and are no content of a face.** -/
theorem m2Core_mapsFree : ∀ fm ∈ r'.forms, fm.map ∉ r'.exprs.flatMap ENode.argRefs ∧
    (fm.map ∈ r'.exprs.flatMap ENode.mapRefs → ∃ b, r'.exprs[fm.node]? = some (.apply fm.map b)) ∧
    ∀ f ∈ r'.faces, fm.map ≠ f.2.2 := by
  obtain ⟨hc, hcf⟩ := m2_content_facts hI hface
  obtain ⟨hm, hmf, hmc⟩ := m2_map_facts hI hface hform
  obtain ⟨hc0, -⟩ := m2CupFace_mem hface
  obtain ⟨hfm0, hfn0⟩ := m2Form_mem hform
  have hcont : ∀ f ∈ r.faces, f.2.2 < r.exprs.length := fun f hf => by
    obtain ⟨its, hl⟩ := hI.contentLegs f hf
    exact lt_of_exprLegs_some hl
  have hfaces : ∀ f' ∈ r'.faces, ∃ f ∈ r.faces, f'.2.2 =
      if r.m2Ra d ∈ f.1 then cupChainTop (r.m2Pn d) f.2.2 r.exprs.length else f.2.2 := by
    intro f' hf'
    have hmem : f'.2.2 ∈ r'.faces.map (fun f => f.2.2) := List.mem_map_of_mem hf'
    rw [m2Core_contents h, List.mem_map] at hmem
    obtain ⟨f, hf, he⟩ := hmem
    exact ⟨f, hf, he.symm⟩
  have hex := m2Core_exprs h
  have hmapR : r'.exprs.flatMap ENode.mapRefs = r.exprs.flatMap ENode.mapRefs := by
    rw [hex, List.flatMap_append, List.flatMap_append, mapRefs_cupChain, mapRefs_cupChain]; simp
  have hold_lt : ∀ j ∈ r.exprs.flatMap ENode.mapRefs, j < r.exprs.length := by
    intro j hj
    obtain ⟨e, he, hje⟩ := List.mem_flatMap.mp hj
    exact lt_of_mem_refs hI.exprBackward (List.mem_flatMap.mpr ⟨e, he, mapRefs_sub_refs e j hje⟩)
  have hargR : r'.exprs.flatMap ENode.argRefs = r.exprs.flatMap ENode.argRefs ++
      ((cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2CupFace d).2.2 (r.m2Pos d) r.exprs.length).flatMap ENode.refs ++
        (cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2Form d).map (r.m2Pos d)
          (r.exprs.length + (r.m2Pn d).length)).flatMap ENode.refs) := by
    rw [hex, List.flatMap_append, List.flatMap_append, argRefs_cupChain, argRefs_cupChain, List.append_assoc]
  rw [hargR, hmapR]
  by_cases hpn : r.m2Pn d = []
  · simp only [hpn, cupChain, List.flatMap_nil, List.append_nil]
    rw [m2Core_forms h, ite_eq_left_of_eq_true _ _ (eq_true hpn)]
    intro fm hfm
    obtain ⟨n1, n2, n3⟩ := hI.mapsFree fm hfm
    refine ⟨n1, fun hj => ?_, fun f' hf' => ?_⟩
    · obtain ⟨b, hb⟩ := n2 hj
      have hn := (form_lt hI hfm).1
      refine ⟨b, ?_⟩
      rw [hex, List.getElem?_append_left (by rw [List.length_append]; omega), List.getElem?_append_left hn]
      exact hb
    · obtain ⟨f, hf, he⟩ := hfaces f' hf'
      rw [he]; split <;> simp [cupChainTop, hpn, n3 f hf]
  · intro fm hfm
    have hL : 0 < (r.m2Pn d).length := List.length_pos_iff.mpr hpn
    rcases m2Core_mem_forms h hpn fm hfm with ⟨h1, h2⟩ | rfl
    · obtain ⟨n1, n2, n3⟩ := hI.mapsFree fm h1
      obtain ⟨hn, hl⟩ := form_lt hI h1
      have hne : fm.map ≠ (r.m2Form d).map := by
        intro e
        have hpos := List.inj_on_of_nodup_map hI.formsNodup.2 h1 hfm0 e
        exact h2 (by rw [hpos, hfn0])
      refine ⟨?_, fun hj => ?_, fun f' hf' => ?_⟩
      · simp only [List.mem_append, not_or]
        refine ⟨n1, fun hj => ?_, fun hj => ?_⟩
        · rcases mem_refs_cupChain _ _ _ _ _ _ hj with e | e
          · exact n3 _ hc0 e
          · omega
        · rcases mem_refs_cupChain _ _ _ _ _ _ hj with e | e
          · exact hne e
          · omega
      · obtain ⟨b, hb⟩ := n2 hj
        refine ⟨b, ?_⟩
        rw [hex, List.getElem?_append_left (by rw [List.length_append]; omega), List.getElem?_append_left hn]
        exact hb
      · obtain ⟨f, hf, he⟩ := hfaces f' hf'
        rw [he]
        split
        · rw [cupChainTop_of_ne hpn]; omega
        · exact n3 f hf
    · refine ⟨?_, fun hj => ?_, fun f' hf' => ?_⟩
      · simp only [List.mem_append, not_or]
        refine ⟨fun hj => ?_, fun hj => ?_, fun hj => ?_⟩
        · have := lt_of_mem_argRefs hI.exprBackward hj; omega
        · rcases mem_refs_cupChain _ _ _ _ _ _ hj with e | e <;> omega
        · rcases mem_refs_cupChain _ _ _ _ _ _ hj with e | e <;> omega
      · have := hold_lt _ hj; simp only at this; omega
      · obtain ⟨f, hf, he⟩ := hfaces f' hf'
        show _ ≠ f'.2.2
        rw [he]
        dsimp only
        split
        · rw [cupChainTop_of_ne hpn]; omega
        · have := hcont f hf; omega

include hI h hform in
/-- **The displacement wires of the forms after the contraction lie in the banks.** -/
theorem m2Core_formsInBanks : ∀ fm ∈ r'.forms, (∀ N, fm.right = some N → K.bank true (K.wire N)) ∧
    ∀ N, fm.left = some N → K.bank false (K.wire N) := by
  obtain ⟨hfm0, -⟩ := m2Form_mem hform
  by_cases hpn : r.m2Pn d = []
  · rw [m2Core_forms h, ite_eq_left_of_eq_true _ _ (eq_true hpn)]; exact hI.formsInBanks
  · intro fm hfm
    rcases m2Core_mem_forms h hpn fm hfm with ⟨h1, -⟩ | rfl
    · exact hI.formsInBanks fm h1
    · exact ⟨fun N hN => (hI.formsInBanks _ hfm0).1 N hN, fun N hN => (hI.formsInBanks _ hfm0).2 N hN⟩

end SymPlGH.Paper.Section14Record
