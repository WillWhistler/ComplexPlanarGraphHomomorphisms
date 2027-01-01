module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafCupFaces
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageGProg
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageStart

/-!
# Steps of the pipeline of the shaded doubled leaf on the scratch record (proof of Lemma 14.23, `Boxes`)

The invariants of the expressions and forms through the contents (`Record.GState`) and the words of a content
(`Record.FaceW`) do not depend on the order of the stored forms when the forms are of distinct nodes
(`Record.GState.of_forms_perm`, `Record.FaceW.of_forms_perm`). The rotations of the pipeline by a list of items are
the rotations of the content of the face of the scratch record (`slRotItems_scratch`); the cups depend only on their
letters, nodes and passages (`slCupChain_snd`); and the box of a closed tree whose normal form has no legs, put as a
new first face, keeps the invariants, its content reading nothing (`Record.GState.unitFace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## The order of the forms -/

/-- **The invariants through the contents pass to a record with the same program, expressions and contents and
the forms in another order.** -/
theorem Record.GState.congr_perm {s s' : Record} (hg : s.GState K Kt letters bank Gen) (hp : s'.program = s.program)
    (he : s'.exprs = s.exprs) (hf : s'.forms.Perm s.forms)
    (hc : s'.faces.map (fun f => f.2.2) = s.faces.map (fun f => f.2.2)) : s'.GState K Kt letters bank Gen := by
  have hmem : ∀ f ∈ s'.faces, ∃ f₀ ∈ s.faces, f.2.2 = f₀.2.2 := by
    intro f hf'
    have : f.2.2 ∈ s.faces.map (fun f => f.2.2) := by rw [← hc]; exact List.mem_map.mpr ⟨f, hf', rfl⟩
    obtain ⟨f₀, h₀, e⟩ := List.mem_map.mp this
    exact ⟨f₀, h₀, e.symm⟩
  have hbe := below_congr_e he
  have hv := nodeValue_eq_of K hp he
  refine ⟨oldExprs_congr_pe hp he hg.old, exprTyped_congr_pe hp he hg.exprTyped, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show s'.ExprsBackward ↔ s.ExprsBackward by unfold Record.ExprsBackward; rw [he]]; exact hg.exprBackward
  · rw [hp]; exact hg.ne
  · rw [hp]; exact hg.on
  · unfold Record.ExprsLinear; rw [he]; exact hg.linear
  · refine ⟨by rw [hc]; exact hg.contentsFree.1, fun f hf' => ?_⟩
    obtain ⟨f₀, h₀, e⟩ := hmem f hf'
    rw [e, he]; exact hg.contentsFree.2 f₀ h₀
  · intro fm hfm
    obtain ⟨a, b, c⟩ := hg.mapsFree fm (hf.subset hfm)
    refine ⟨by rw [he]; exact a, by rw [he]; exact b, fun f hf' => ?_⟩
    obtain ⟨f₀, h₀, e⟩ := hmem f hf'
    rw [e]; exact c f₀ h₀
  · exact ⟨(hf.map _).nodup_iff.mpr hg.formsNodup.1, (hf.map _).nodup_iff.mpr hg.formsNodup.2⟩
  · refine ⟨fun h hh => ?_, fun f hf' => ?_⟩
    · rw [he]; exact hg.below.forms h (hf.subset hh)
    · obtain ⟨f₀, h₀, e⟩ := hmem f hf'
      rw [e, he]; exact hg.below.faces f₀ h₀
  · intro fm hfm
    obtain ⟨src, tgt, h₁, h₂⟩ := hg.formItems fm (hf.subset hfm)
    exact ⟨src, tgt, by rw [exprLegs_eq_of K hp he]; exact h₁, by rw [exprLegs_eq_of K hp he]; exact h₂⟩
  · intro fm hfm; exact (hg.sound fm (hf.subset hfm)).of_eq hp he
  · intro fm hfm; exact hg.banks fm (hf.subset hfm)
  · intro fm hfm; rw [hv]; exact hg.gen fm (hf.subset hfm)
  · intro f hf'
    obtain ⟨f₀, h₀, e⟩ := hmem f hf'
    obtain ⟨g, hg', hn⟩ := hg.hasForm f₀ h₀
    exact ⟨g, hf.symm.subset hg', by rw [e, hn]⟩
  · obtain ⟨b₁, b₂, b₃⟩ := hg.belowSep
    unfold Record.BelowSep
    rw [hbe, he, hc]
    refine ⟨b₁, ((hf.map _).flatMap_right _).nodup_iff.mpr b₂, fun f hf' fm hfm hne x hx hx' => ?_⟩
    obtain ⟨f₀, h₀, e⟩ := hmem f hf'
    rw [e] at hne hx
    exact b₃ f₀ h₀ fm (hf.subset hfm) hne x hx hx'
  · rw [hp, he]; exact hg.fixedArity

/-- **The invariants through the contents do not depend on the order of the forms.** -/
theorem Record.GState.of_forms_perm {s : Record} (hg : s.GState K Kt letters bank Gen) {fs : List BVForm}
    (hp : fs.Perm s.forms) : ({ s with forms := fs } : Record).GState K Kt letters bank Gen :=
  hg.congr_perm rfl rfl hp rfl

/-- The form found for a node does not depend on the order of the forms, when the forms are of distinct nodes. -/
theorem Record.formOfNode_perm {s : Record} {fs : List BVForm} (hp : fs.Perm s.forms)
    (hnd : (s.forms.map BVForm.node).Nodup) (n : ℕ) :
    ({ s with forms := fs } : Record).formOfNode n = s.formOfNode n := by
  have hnd' : (fs.map BVForm.node).Nodup := (hp.map _).nodup_iff.mpr hnd
  cases h : s.formOfNode n with
  | some g =>
    obtain ⟨hg, hgn⟩ := Record.formOfNode_mem_node h
    rw [← hgn]
    exact Record.FaceAt.formOfNode_of_mem (r := { s with forms := fs }) hnd' (hp.symm.subset hg)
  | none =>
    unfold Record.formOfNode at h ⊢
    rw [List.find?_eq_none] at h ⊢
    exact fun g hg => h g (hp.subset hg)

/-- **The words of a content do not depend on the order of the forms.** -/
theorem Record.FaceW.of_forms_perm {s : Record} {fi : ℕ} {W : List Word} (h : s.FaceW K fi W) {fs : List BVForm}
    (hp : fs.Perm s.forms) (hnd : (s.forms.map BVForm.node).Nodup) :
    ({ s with forms := fs } : Record).FaceW K fi W := by
  obtain ⟨fm, hfo, S, G, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fm, ?_, S, G, h₁, h₂, h₃, h₄⟩
  show ({ s with forms := fs } : Record).formOfNode (s.contentOf fi) = some fm
  rw [Record.formOfNode_perm hp hnd]; exact hfo

/-! ## The rotations and the cups of the pipeline -/

theorem slRotItem_node (ops : KitFormOps K Kt letters bank Gen) (x : ℕ × Bool) (rf : Record × BVForm) :
    (slRotItem ops x rf).2.node = rf.1.exprs.length + 4 := by
  unfold slRotItem rotateForm; rfl

theorem slRotItem_exprs (ops : KitFormOps K Kt letters bank Gen) (x : ℕ × Bool) (rf : Record × BVForm) :
    ∃ new : List ENode, (slRotItem ops x rf).1.exprs = rf.1.exprs ++ new := by
  unfold slRotItem
  exact ⟨_, Record.pushExprs_exprs _ _⟩

/-- **The rotations by a list of items are the rotations of the content of the face `iW` of the scratch record.** -/
theorem slRotItems_scratch (ops : KitFormOps K Kt letters bank Gen) {F : List (List ℕ × List (List RItem) × ℕ)}
    {iW : ℕ} {forms₀ : List BVForm} (hW : iW < F.length) :
    ∀ (xs : List (ℕ × Bool)) (rf : Record × BVForm), (∀ g ∈ forms₀, g.node ≠ rf.2.node) →
      (∀ g ∈ forms₀, g.node < rf.1.exprs.length) →
      Record.slScratch F iW forms₀ (slRotItems ops xs rf) =
        Record.rotItems ops iW (xs.map fun x => Item.node x.1 x.2) (Record.slScratch F iW forms₀ rf)
  | [], rf, _, _ => rfl
  | x :: xs, rf, hn, hlt => by
    have h₁ := slRotItem_scratch ops hW hn x
    have hn' : ∀ g ∈ forms₀, g.node ≠ (slRotItem ops x rf).2.node := fun g hg => by
      rw [slRotItem_node]; have := hlt g hg; omega
    have hlt' : ∀ g ∈ forms₀, g.node < (slRotItem ops x rf).1.exprs.length := fun g hg => by
      obtain ⟨new, hnew⟩ := slRotItem_exprs ops x rf
      rw [hnew, List.length_append]; have := hlt g hg; omega
    show Record.slScratch F iW forms₀ (slRotItems ops xs (slRotItem ops x rf)) =
      Record.rotItems ops iW (xs.map fun x => Item.node x.1 x.2)
        ((Record.slScratch F iW forms₀ rf).rotItemFace ops iW (.node x.1 x.2))
    rw [slRotItems_scratch ops hW xs _ hn' hlt', h₁]

/-- **The cups depend only on their letters, nodes and passages.** -/
theorem slCupChain_snd (ws ws' : WordProgram) :
    ∀ (l l' : List (ℕ × ℕ × ℕ × Bool)), l.map Prod.snd = l'.map Prod.snd → ∀ rf : Record × BVForm,
      slCupChain ws l rf = slCupChain ws' l' rf
  | [], [], _, _ => rfl
  | (_, k, p, inv) :: l, (_, k', p', inv') :: l', h, rf => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, h⟩ := h
    simp only [slCupChain]
    exact slCupChain_snd ws ws' l l' h _

/-! ## The box of a closed tree with no legs as a face -/

/-- The record with the box of a closed tree with no legs as its first face. -/
def Record.slUnitFace (ops : KitFormOps K Kt letters bank Gen) (s : Record) : Record :=
  let rb := slUnitBox ops s
  { rb.1 with faces := ([], [], rb.2.node) :: s.faces, forms := s.forms ++ [rb.2] }

/-- The record with the box of a closed tree with no legs as its first face is the scratch record of the box over the
faces with a new first face. -/
theorem slUnitFace_eq_scratch (ops : KitFormOps K Kt letters bank Gen) (s : Record)
    (x : List ℕ × List (List RItem) × ℕ) (hx : x.1 = [] ∧ x.2.1 = []) :
    Record.slUnitFace ops s = Record.slScratch (x :: s.faces) 0 s.forms (slUnitBox ops s) := by
  obtain ⟨a, b, c⟩ := x
  simp only at hx
  obtain ⟨rfl, rfl⟩ := hx
  unfold Record.slUnitFace Record.slScratch
  simp only [List.modify_zero_cons]

/-- **The box of a closed tree with no legs as a new first face keeps the invariants of the expressions and forms**,
and its content reads nothing. -/
theorem Record.GState.unitFace {s : Record} (hg : s.GState K Kt letters bank Gen)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen) :
    (Record.slUnitFace ops s).GState K Kt letters bank Gen ∧ (Record.slUnitFace ops s).FaceW K 0 [] := by
  set n := s.exprs.length with hn
  set rb := slUnitBox ops s with hrb
  set s' := Record.slUnitFace ops s with hs'
  obtain ⟨hP, hext, hv, hvt⟩ := slUnitBox_spec ops M hg.old.backward hg.old.below hg.on hg.ne (r := s)
  set e₀ : ENode := .fixed ops.unitTag [] []
  set e₁ : ENode := .scalar ops.qConst n
  set e₂ : ENode := .fixed ops.unitTag [] []
  set e₃ : ENode := .scalar ops.qConst (n + 2)
  have hrb1 : rb.1 = s.pushExprs [e₀, e₁, e₂, e₃] := rfl
  have hrbf : rb.2 = ⟨n + 3, none, none, n + 1⟩ := rfl
  have hprog : s'.program = s.program := by
    show (s.pushExprs [e₀, e₁, e₂, e₃]).program = _
    rw [Record.pushExprs_program]
  have hexprs : s'.exprs = s.exprs ++ [e₀, e₁, e₂, e₃] := by
    show (s.pushExprs [e₀, e₁, e₂, e₃]).exprs = _
    rw [Record.pushExprs_exprs]
  have hfaces : s'.faces = ([], [], n + 3) :: s.faces := rfl
  have hforms : s'.forms = s.forms ++ [⟨n + 3, none, none, n + 1⟩] := rfl
  have hE : s.Extends s' := ⟨⟨[], by rw [hprog, List.append_nil]⟩, ⟨_, hexprs⟩⟩
  have hlen : s'.exprs.length = n + 4 := by rw [hexprs]; simp [hn]
  have hval : ∀ i, nodeValue K s' i = nodeValue K rb.1 i := fun i => nodeValue_eq_of K rfl rfl i
  have hkeep : ∀ i < n, nodeValue K s' i = nodeValue K s i := keep_of_extends hg.old.detached hE hg.old.backward
    hg.old.below
  have hL : ∀ i, s'.exprLegs K i = rb.1.exprLegs K i := fun i => exprLegs_eq_of K rfl rfl i
  -- the items of the new nodes
  have L₀ : rb.1.exprLegs K n = some ([], []) := by
    have := exprLegs_pushExprs_mid K s [] e₀ [e₁, e₂, e₃]
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    rw [hrb1, this]; rfl
  have L₁ : rb.1.exprLegs K (n + 1) = some ([], []) := by
    have := exprLegs_pushExprs_mid K s [e₀] e₁ [e₂, e₃]
    simp only [List.singleton_append, List.length_singleton] at this
    rw [hrb1, this]
    simp only [e₁, ENode.legs]
    rw [← exprLegs_pushExprs_prefix K s [e₀] [e₁, e₂, e₃] (i := n) (by simp [hn])]
    rw [show s.pushExprs ([e₀] ++ [e₁, e₂, e₃]) = rb.1 from rfl, L₀]
  have L₂ : rb.1.exprLegs K (n + 2) = some ([], []) := by
    have := exprLegs_pushExprs_mid K s [e₀, e₁] e₂ [e₃]
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at this
    rw [hrb1, show n + 2 = n + (0 + 1 + 1) by omega, this]; rfl
  have L₃ : rb.1.exprLegs K (n + 3) = some ([], []) := by
    have := exprLegs_pushExprs_mid K s [e₀, e₁, e₂] e₃ []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at this
    rw [hrb1, show n + 3 = n + (0 + 1 + 1 + 1) by omega, this]
    simp only [e₃, ENode.legs]
    rw [← exprLegs_pushExprs_prefix K s [e₀, e₁, e₂] [e₃] (i := n + 2) (by simp [hn]),
      show s.pushExprs ([e₀, e₁, e₂] ++ [e₃]) = rb.1 from rfl, L₂]
  -- the values of the new nodes
  have V₀ : ∀ j, j = 0 ∨ j = 2 → nodeValue K rb.1 (n + j) = K.fixedVal ops.unitTag [] [] := by
    intro j hj
    rcases hj with rfl | rfl
    · have := nodeValue_pushExprs_mid K s [] e₀ [e₁, e₂, e₃]
      simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
      rw [Nat.add_zero, hrb1, this]; rfl
    · have := nodeValue_pushExprs_mid K s [e₀, e₁] e₂ [e₃]
      simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at this
      rw [hrb1, show n + 2 = n + (0 + 1 + 1) by omega, this]; rfl
  have V₁ : nodeValue K rb.1 (n + 1) = slUnitVal K ops := by
    have := nodeValue_pushExprs_mid K s [e₀] e₁ [e₂, e₃]
    simp only [List.singleton_append, List.length_singleton] at this
    rw [hrb1, this]
    simp only [e₁, ENode.value, slUnitVal]
    congr 1
    have := (nodeValue_pushExprs_prefix K s [e₀] [e₁, e₂, e₃] (i := n) (by simp [hn])).symm.trans (V₀ 0 (.inl rfl))
    simpa using this
  have V₃ : nodeValue K rb.1 (n + 3) = slUnitVal K ops := hv
  have hfv : (K.fixedVal ops.unitTag [] []).src = [] ∧ (K.fixedVal ops.unitTag [] []).tgt = [] := by
    simp [RecordKit.fixedVal]
  have huv : (slUnitVal K ops).src = [] ∧ (slUnitVal K ops).tgt = [] := by
    simp [slUnitVal, NVal.smul, RecordKit.fixedVal]
  -- well typed
  have hT : s'.WellTyped K := by
    refine wellTyped_extend hg.old hE fun i hi₁ hi₂ => ?_
    rw [hlen] at hi₂
    have : i = n ∨ i = n + 1 ∨ i = n + 2 ∨ i = n + 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · refine ⟨[], [], by rw [hL]; exact L₀, ?_, ?_, by simp⟩
      · rw [hval, show n = n + 0 by rfl, V₀ 0 (.inl rfl), hfv.1]; rfl
      · rw [hval, show n = n + 0 by rfl, V₀ 0 (.inl rfl), hfv.2]; rfl
    · refine ⟨[], [], by rw [hL]; exact L₁, ?_, ?_, by simp⟩
      · rw [hval, V₁, huv.1]; rfl
      · rw [hval, V₁, huv.2]; rfl
    · refine ⟨[], [], by rw [hL]; exact L₂, ?_, ?_, by simp⟩
      · rw [hval, V₀ 2 (.inr rfl), hfv.1]; rfl
      · rw [hval, V₀ 2 (.inr rfl), hfv.2]; rfl
    · refine ⟨[], [], by rw [hL]; exact L₃, ?_, ?_, by simp⟩
      · rw [hval, V₃, huv.1]; rfl
      · rw [hval, V₃, huv.2]; rfl
  -- the new nodes
  have hget : ∀ j (hj : j < 4), s'.exprs[n + j]'(by rw [hlen]; omega) = [e₀, e₁, e₂, e₃][j] := by
    intro j hj
    simp only [hexprs]
    rw [List.getElem_append_right (by simp [hn])]
    congr 1; simp [hn]
  have hold : ∀ i (hi : i < n), s'.exprs[i]'(by rw [hlen]; omega) = s.exprs[i] := fun i hi => hE.getElem i hi
  have oldRefs : ∀ x ∈ s.exprs.flatMap ENode.refs, x < n := by
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact lt_trans (hg.exprBackward i hi x hx) hi
  have argSub := ENode.argRefs_sub_sl
  have mapSub := ENode.mapRefs_sub_sl
  have oldArg : ∀ x ∈ s.exprs.flatMap ENode.argRefs, x < n := fun x hx => by
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    exact oldRefs x (List.mem_flatMap.mpr ⟨e, he, argSub e x hx⟩)
  have oldMap : ∀ x ∈ s.exprs.flatMap ENode.mapRefs, x < n := fun x hx => by
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    exact oldRefs x (List.mem_flatMap.mpr ⟨e, he, mapSub e x hx⟩)
  have newRefs : [e₀, e₁, e₂, e₃].flatMap ENode.refs = [n, n + 2] := rfl
  have newArg : [e₀, e₁, e₂, e₃].flatMap ENode.argRefs = [n, n + 2] := rfl
  have newMap : [e₀, e₁, e₂, e₃].flatMap ENode.mapRefs = [] := rfl
  have hRefs : s'.exprs.flatMap ENode.refs = s.exprs.flatMap ENode.refs ++ [n, n + 2] := by
    rw [hexprs, List.flatMap_append, newRefs]
  have hArg : s'.exprs.flatMap ENode.argRefs = s.exprs.flatMap ENode.argRefs ++ [n, n + 2] := by
    rw [hexprs, List.flatMap_append, newArg]
  have hMap : s'.exprs.flatMap ENode.mapRefs = s.exprs.flatMap ENode.mapRefs := by
    rw [hexprs, List.flatMap_append, newMap, List.append_nil]
  have hBk : s'.ExprsBackward := by
    intro i hi c hc
    rw [hlen] at hi
    by_cases hi' : i < n
    · rw [hold i hi'] at hc; exact hg.exprBackward i hi' c hc
    · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
      have hj : j < 4 := by omega
      rw [hget j hj] at hc
      interval_cases j <;> simp [e₀, e₁, e₂, e₃, ENode.refs] at hc <;> omega
  have hFc : ∀ f ∈ s.faces, f.2.2 < n := hg.below.faces
  have hFm : ∀ h ∈ s.forms, h.node < n ∧ h.map < n := hg.below.forms
  have hlv : s'.exprs.length + 1 = n + 5 := by rw [hlen]
  have hbo : ∀ u < n, s'.below (n + 5) u = s.below (s.exprs.length + 1) u := fun u hu => by
    rw [below_append_eq hexprs hg.exprBackward (n + 5) u hu]
    exact below_fuel_eq hg.exprBackward u (n + 5) _ (by omega) (by omega)
  have hblt : ∀ u < n, ∀ x ∈ s.below (s.exprs.length + 1) u, x < n := fun u hu =>
    below_lt hg.exprBackward _ u hu
  have hb₀ : ∀ F, s'.below (F + 1) n = [n] := fun F => by
    have hx0 : s'.exprs[n]? = some e₀ := by
      rw [List.getElem?_eq_getElem (by rw [hlen]; omega)]
      have := hget 0 (by omega)
      simp only [Nat.add_zero] at this
      rw [this]; rfl
    rw [below_getD_sl hx0]
    rfl
  have hb₂ : ∀ F, s'.below (F + 1) (n + 2) = [n + 2] := fun F => by
    have hx2 : s'.exprs[n + 2]? = some e₂ := by
      rw [List.getElem?_eq_getElem (by rw [hlen]; omega), hget 2 (by omega)]; rfl
    rw [below_getD_sl hx2]
    rfl
  have hbm : s'.below (n + 5) (n + 1) = [n + 1, n] := by
    have hx1 : s'.exprs[n + 1]? = some e₁ := by
      rw [List.getElem?_eq_getElem (by rw [hlen]; omega), hget 1 (by omega)]; rfl
    rw [show n + 5 = (n + 4) + 1 by omega, below_getD_sl hx1]
    show (n + 1) :: [n].flatMap (s'.below (n + 4)) = _
    rw [List.flatMap_singleton, show n + 4 = (n + 3) + 1 by omega, hb₀]
  have hbn : s'.below (n + 5) (n + 3) = [n + 3, n + 2] := by
    have hx3 : s'.exprs[n + 3]? = some e₃ := by
      rw [List.getElem?_eq_getElem (by rw [hlen]; omega), hget 3 (by omega)]; rfl
    rw [show n + 5 = (n + 4) + 1 by omega, below_getD_sl hx3]
    show (n + 3) :: [n + 2].flatMap (s'.below (n + 4)) = _
    rw [List.flatMap_singleton, show n + 4 = (n + 3) + 1 by omega, hb₂]
  have hcs : ∀ f ∈ s'.faces, f.2.2 = n + 3 ∨ (f ∈ s.faces) := by
    intro f hf; rw [hfaces] at hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact .inl rfl
    · exact .inr hf
  have hfs : ∀ h ∈ s'.forms, h = rb.2 ∨ h ∈ s.forms := by
    intro h hh; rw [hforms] at hh
    rcases List.mem_append.mp hh with hh | hh
    · exact .inr hh
    · simp at hh; exact .inl (by rw [hrbf]; exact hh)
  have hfn : ∀ h ∈ s.forms, h.node ≠ n + 3 := fun h hh => by have := (hFm h hh).1; omega
  have hsoundNew : s'.FormSoundAt K Kt rb.2 := by
    obtain ⟨a, b, c⟩ := hP.sound
    exact ⟨a, b, by rw [hval, hval]; exact c⟩
  have hO' : OldExprs K s' := ⟨by rw [hprog]; exact hg.old.backward, by
    intro e he
    rw [hprog]
    rw [hexprs] at he
    rcases List.mem_append.mp he with he | he
    · exact hg.old.below e he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [ENode.NodesBelow, e₀, e₁, e₂, e₃], hT, hg.old.detached⟩
  have hne' : ∀ p < s'.program.length, s'.program.word p ≠ [] := by rw [hprog]; exact hg.ne
  have hon' : ∀ p < s'.program.length, MagicBlocks.OnWord letters (s'.program.word p) := by rw [hprog]; exact hg.on
  refine ⟨Record.GState.mk hO' ?_ hBk hne' hon' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · refine exprTyped_extend_of hg.old hE hg.exprTyped hg.exprBackward fun i hi hge => ?_
    rw [hlen] at hi
    obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
    have hj : j < 4 := by omega
    rw [hget j hj]
    interval_cases j <;> trivial
  · intro j
    rw [hArg, hMap]
    refine ⟨?_, (hg.linear j).2⟩
    rw [List.count_append]
    by_cases hj : j < n
    · have : [n, n + 2].count j = 0 := List.count_eq_zero.mpr (by simp; omega)
      rw [this]; exact (hg.linear j).1
    · have : (s.exprs.flatMap ENode.argRefs).count j = 0 :=
        List.count_eq_zero.mpr fun h => by have := oldArg j h; omega
      rw [this]; simp [List.count_cons]; split <;> split <;> omega
  · refine ⟨?_, fun f hf => ?_⟩
    · rw [hfaces, List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, hg.contentsFree.1⟩
      obtain ⟨f, hf, he⟩ := List.mem_map.mp h
      have := hFc f hf; (try simp only at *); omega
    · rw [hRefs]
      rcases hcs f hf with he | hf'
      · rw [he]; intro h
        rcases List.mem_append.mp h with h | h
        · have := oldRefs _ h; omega
        · simp at h
      · intro h
        rcases List.mem_append.mp h with h | h
        · exact hg.contentsFree.2 f hf' h
        · have := hFc f hf'; simp at h; omega
  · intro fm hfm
    rcases hfs fm hfm with rfl | hfm'
    · refine ⟨?_, fun h => ?_, fun f hf => ?_⟩
      · rw [hArg, hrbf]; intro h
        rcases List.mem_append.mp h with h | h
        · have := oldArg _ h; (try simp only at *); omega
        · simp at h
      · rw [hMap, hrbf] at h
        have := oldMap _ h; (try simp only at *); omega
      · rw [hrbf]; rcases hcs f hf with he | hf'
        · rw [he]; (try simp only at *); omega
        · have := hFc f hf'; (try simp only at *); omega
    · obtain ⟨a, b, c⟩ := hg.mapsFree fm hfm'
      have hm := (hFm fm hfm').2
      have hnd := (hFm fm hfm').1
      refine ⟨?_, fun h => ?_, fun f hf => ?_⟩
      · rw [hArg]; intro h
        rcases List.mem_append.mp h with h | h
        · exact a h
        · simp at h; omega
      · rw [hMap] at h
        obtain ⟨bb, hb⟩ := b h
        refine ⟨bb, ?_⟩
        rw [List.getElem?_eq_getElem (by rw [hlen]; omega), hold _ hnd, ← List.getElem?_eq_getElem]
        exact hb
      · rcases hcs f hf with he | hf'
        · rw [he]; omega
        · exact c f hf'
  · rw [hforms]
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine ⟨List.nodup_append.mpr ⟨hg.formsNodup.1, by simp, ?_⟩, List.nodup_append.mpr ⟨hg.formsNodup.2, by simp, ?_⟩⟩
    · intro a ha b hb; simp at hb; subst hb
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp ha; have := (hFm h hh).1; omega
    · intro a ha b hb; simp at hb; subst hb
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp ha; have := (hFm h hh).2; omega
  · refine ⟨fun h hh => ?_, fun f hf => ?_⟩
    · rw [hlen]; rcases hfs h hh with rfl | hh'
      · rw [hrbf]; exact ⟨by (try simp only at *); omega, by (try simp only at *); omega⟩
      · have := hFm h hh'; omega
    · rw [hlen]; rcases hcs f hf with he | hf'
      · rw [he]; omega
      · have := hFc f hf'; omega
  · intro fm hfm
    rcases hfs fm hfm with rfl | hfm'
    · exact ⟨[], [], by rw [hrbf, hL]; exact L₃, by rw [hrbf, hL]; exact L₁⟩
    · obtain ⟨a, b, h1, h2⟩ := hg.formItems fm hfm'
      exact ⟨a, b, by rw [exprLegs_extend hg.old.detached hE hg.old.backward hg.old.below
        (itemsOn_of_wellTyped hg.old.typed) _ (hFm fm hfm').1, h1], by rw [exprLegs_extend hg.old.detached hE
        hg.old.backward hg.old.below (itemsOn_of_wellTyped hg.old.typed) _ (hFm fm hfm').2, h2]⟩
  · intro fm hfm
    rcases hfs fm hfm with rfl | hfm'
    · exact hsoundNew
    · exact formSoundAt_extend hg.old hE (hg.sound fm hfm')
  · intro fm hfm
    rcases hfs fm hfm with rfl | hfm'
    · exact ⟨hP.right, hP.left⟩
    · exact hg.banks fm hfm'
  · intro fm hfm
    rcases hfs fm hfm with rfl | hfm'
    · rw [hval]; exact hP.gen
    · rw [hkeep _ (hFm fm hfm').2]; exact hg.gen fm hfm'
  · intro f hf
    rcases hcs f hf with he | hf'
    · exact ⟨rb.2, by rw [hforms, hrbf]; simp, by rw [he, hrbf]⟩
    · obtain ⟨h, hh, hn'⟩ := hg.hasForm f hf'
      exact ⟨h, by rw [hforms]; exact List.mem_append_left _ hh, hn'⟩
  · obtain ⟨b1, b2, b3⟩ := hg.belowSep
    have hof : ∀ L : List ℕ, (∀ u ∈ L, u < n) → L.flatMap (s'.below (s'.exprs.length + 1)) =
        L.flatMap (s.below (s.exprs.length + 1)) := fun L hL =>
      List.flatMap_congr fun u hu => by rw [hlv]; exact hbo u (hL u hu)
    have hofl : ∀ L : List ℕ, (∀ u ∈ L, u < n) → ∀ x ∈ L.flatMap (s.below (s.exprs.length + 1)), x < n := by
      intro L hL x hx
      obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hx
      exact hblt u (hL u hu) x hx
    have hcl : ∀ u ∈ s.faces.map (fun f => f.2.2), u < n := fun u hu => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu; exact hFc f hf
    have hml : ∀ u ∈ s.forms.map BVForm.map, u < n := fun u hu => by
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hu; exact (hFm h hh).2
    refine ⟨?_, ?_, fun f hf fm hfm hne x hx hx' => ?_⟩
    · rw [hfaces, List.map_cons, List.flatMap_cons, hof _ hcl, hlv, hbn]
      refine List.nodup_append.mpr ⟨by simp, b1, fun a ha b hb => ?_⟩
      have := hofl _ hcl b hb
      simp at ha; omega
    · rw [hforms, List.map_append, List.flatMap_append, hof _ hml]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hlv, hbm]
      refine List.nodup_append.mpr ⟨b2, by simp, fun a ha b hb => ?_⟩
      have := hofl _ hml a ha
      simp at hb; omega
    · rw [hlv] at hx hx'
      rcases hcs f hf with he | hf'
      · rw [he, hbn] at hx
        rcases hfs fm hfm with rfl | hfm'
        · rw [hrbf] at hne; exact hne he.symm
        · rw [hbo _ (hFm fm hfm').2] at hx'
          have := hblt _ (hFm fm hfm').2 x hx'
          simp at hx; omega
      · rw [hbo _ (hFc f hf')] at hx
        have hxl := hblt _ (hFc f hf') x hx
        rcases hfs fm hfm with rfl | hfm'
        · rw [show (rb.2).map = n + 1 from by rw [hrbf], hbm] at hx'
          simp at hx'; omega
        · rw [hbo _ (hFm fm hfm').2] at hx'
          exact b3 f hf' fm hfm' hne x hx hx'
  · exact fixedArity_extend hE hg.old.below hg.fixedArity hexprs fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · show (legWord s'.program []).length + (legWord s'.program []).length ≤ K.arity
        simp [legWord]
      · trivial
      · show (legWord s'.program []).length + (legWord s'.program []).length ≤ K.arity
        simp [legWord]
      · trivial
  · refine ⟨rb.2, ?_, [], [], ?_, ?_, rfl, by simp⟩
    · show s'.formOfNode (s'.contentOf 0) = some rb.2
      unfold Record.formOfNode Record.contentOf
      rw [hfaces, hforms]
      simp only [List.getD_cons_zero, List.find?_append]
      rw [List.find?_eq_none.mpr fun h hh => by simpa using hfn h hh]
      simp only [List.find?_cons, List.find?_nil, Option.none_or]
      rw [hrbf]; simp
    · rw [hrbf, hL, L₃]; rfl
    · rw [hrbf, hL, L₁]; rfl

end SymPlGH.Paper.Section14Record
