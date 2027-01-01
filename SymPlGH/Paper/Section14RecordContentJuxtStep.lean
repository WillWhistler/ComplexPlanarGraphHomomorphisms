module

public import SymPlGH.Paper.Section14RecordContentCloseStep
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsJuxt

/-!
# A juxtaposition of two contents keeps the invariants of the expressions (proof of Lemma 14.23, `Boxes`)

The juxtaposition of the content of the face `fB` with the content of the face `fD`, with their stored forms
(`Record.mgJuxt`), followed by taking the face `fD` out (`Record.dropFace`), keeps the invariants of the expressions
and forms through the contents (`Record.GState.mgJuxt_step`), when the new nodes are typed (the typing of the
juxtaposition step).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- A member of a list with one entry replaced and another entry removed. -/
theorem mem_set_eraseIdx {α : Type} {l : List α} (hnd : l.Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (hij : i ≠ j) {a x : α} (hx : x ∈ (l.set i a).eraseIdx j) :
    x = a ∨ (x ∈ l ∧ x ≠ l[i] ∧ x ≠ l[j]) := by
  obtain ⟨k, hk, hkj, e⟩ := List.mem_eraseIdx_iff_getElem.mp hx
  rw [List.getElem_set] at e
  split at e
  · exact .inl e.symm
  · rename_i hki
    have hk' : k < l.length := by simpa using hk
    refine .inr ⟨e ▸ List.getElem_mem hk', fun h => ?_, fun h => ?_⟩
    · rw [← e] at h; exact hki ((List.Nodup.getElem_inj_iff hnd).mp h).symm
    · rw [← e] at h; exact hkj ((List.Nodup.getElem_inj_iff hnd).mp h)

theorem nodup_set_eraseIdx {α : Type} {l : List α} (hnd : l.Nodup) (i j : ℕ) {a : α} (ha : a ∉ l) :
    ((l.set i a).eraseIdx j).Nodup := by
  exact List.Nodup.sublist (List.eraseIdx_sublist _ _) (hnd.set ha)

/-- Nodes of the expressions refer below the end. -/
theorem refs_lt_length {r : Record} (hBk : r.ExprsBackward) {c : ℕ} (hc : c ∈ r.exprs.flatMap ENode.refs) :
    c + 1 < r.exprs.length := by
  obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have := hBk i hi c hc
  omega

theorem map_eraseIdx_eq {α β : Type} (f : α → β) : ∀ (l : List α) (i : ℕ), (l.eraseIdx i).map f = (l.map f).eraseIdx i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, i + 1 => by
    simp only [List.eraseIdx_cons_succ, List.map_cons, map_eraseIdx_eq f l i]

theorem flatMap_nodup_of_pieces {α β : Type} {l : List α} (hnd : l.Nodup) (f : α → List β) (h₁ : ∀ x ∈ l, (f x).Nodup)
    (h₂ : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → List.Disjoint (f x) (f y)) : (l.flatMap f).Nodup :=
  List.nodup_flatMap.mpr ⟨h₁, hnd.pairwise_of_forall_ne h₂⟩

theorem flatMap_pieces_disjoint {α β : Type} {l : List α} {f : α → List β} (h : (l.flatMap f).Nodup) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) : List.Disjoint (f x) (f y) := by
  have hp := (List.nodup_flatMap.mp h).2
  haveI : Std.Symm (fun a b : α => List.Disjoint (f a) (f b)) := ⟨fun _ _ h => List.Disjoint.symm h⟩
  exact hp.forall hx hy hxy

theorem flatMap_nodup_piece {α β : Type} {l : List α} {f : α → List β} (h : (l.flatMap f).Nodup) {x : α}
    (hx : x ∈ l) : (f x).Nodup := (List.nodup_flatMap.mp h).1 x hx

namespace Record.GState

variable {s : Record}

set_option maxHeartbeats 1600000 in
/-- **A juxtaposition of two contents, the second face taken out, keeps the invariants of the expressions and forms
through the contents**, when the new nodes are typed (`hO`, `hL`, `hM`, `hT`: the typing of the juxtaposition step). -/
theorem mgJuxt_step (hg : s.GState K Kt letters bank Gen) (hdim : K.A.dim = Kt.dim)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ σ b, bank σ b → (K.wire b).1 ∈ letters) {fB fD : ℕ} (hfB : fB < s.faces.length)
    (hfD : fD < s.faces.length) (hBD : fB ≠ fD) {f₁ f₂ : BVForm}
    (hfo₁ : s.formOfNode (s.contentOf fB) = some f₁) (hfo₂ : s.formOfNode (s.contentOf fD) = some f₂)
    {T₁ T₂ : List Item} (hO : OldExprs K (s.mgJuxt ops fB fD))
    (hL : (s.mgJuxt ops fB fD).exprLegs K (s.exprs.length + 4) = some ([], T₁ ++ T₂))
    (hM : ∃ S', (s.mgJuxt ops fB fD).exprLegs K (s.exprs.length + 3) = some (S', T₁ ++ T₂))
    (hT : (s.mgJuxt ops fB fD).ExprTypedFrom K s.exprs.length) :
    ((s.mgJuxt ops fB fD).dropFace fD).GState K Kt letters bank Gen ∧
      ((s.mgJuxt ops fB fD).dropFace fD).exprs.length = s.exprs.length + 5 ∧
      ((s.mgJuxt ops fB fD).dropFace fD).program = (s.mgJuxt ops fB fD).program ∧
      ((s.mgJuxt ops fB fD).dropFace fD).faces =
        (s.faces.modify fB fun f => (f.1, f.2.1, s.exprs.length + 4)).eraseIdx fD ∧
      ((s.mgJuxt ops fB fD).dropFace fD).forms = (s.forms.filter fun h => h.node ≠ f₂.node).map fun h =>
        if h.node = f₁.node then mgJForm ops s f₁ f₂ else h := by
  set g := s.exprs.length with hgdef
  have hr₁ := hg.faceRot hfB hfo₁
  have hr₂ := hg.faceRot hfD hfo₂
  obtain ⟨hm₁, hn₁⟩ := Record.formOfNode_mem_node hfo₁
  obtain ⟨hm₂, hn₂⟩ := Record.formOfNode_mem_node hfo₂
  have hs₁ := hg.sound f₁ hm₁
  have hs₂ := hg.sound f₂ hm₂
  set C := s.faces.map fun f => f.2.2 with hC
  have hCnd : C.Nodup := hg.contentsFree.1
  have hCl : C.length = s.faces.length := by simp [hC]
  have hc₁ : f₁.node = C[fB]'(by omega) := by
    rw [hn₁]; unfold Record.contentOf; rw [List.getD_eq_getElem _ _ hfB]; simp [hC]
  have hc₂ : f₂.node = C[fD]'(by omega) := by
    rw [hn₂]; unfold Record.contentOf; rw [List.getD_eq_getElem _ _ hfD]; simp [hC]
  have h12 : f₁.node ≠ f₂.node := by
    rw [hc₁, hc₂]; intro e; exact hBD ((List.Nodup.getElem_inj_iff hCnd).mp e)
  have hf12 : f₁ ≠ f₂ := fun e => h12 (by rw [e])
  obtain ⟨more, es, hshape, hFR, -, hkeep, -, hes, hneW, hgenW, -⟩ :=
    Record.mgJuxt_spec hg.old.detached hdim ops M hbl hr₁ hr₂ hg.ne h12
  set J := mgJForm ops s f₁ f₂ with hJ
  set Rj := s.mgJuxt ops fB fD with hRj
  set R := Rj.dropFace fD with hR
  -- the expressions written
  set ci := ops.gatherConst f₁.right f₁.left f₂.right f₂.left
  have hsrc : ∀ o : Option ℕ, o.toList.length ≤ 1 := fun o => by cases o <;> simp
  set gR := ops.gatherR f₁.right f₁.left f₂.right f₂.left
  set gL := ops.gatherL f₁.right f₁.left f₂.right f₂.left
  set src := optWires gR gL with hsrcdef
  set tgt := optWires f₁.right f₁.left ++ optWires f₂.right f₂.left with htgtdef
  have hRjp : Rj.program = s.program ++ mgWireNodes K (src ++ tgt) := by
    rw [hRj]; unfold Record.mgJuxt; rw [hfo₁, hfo₂]; simp [Record.pushExprs_program]; try rfl
  have hesE : ∃ eF : ENode, eF.refs = [] ∧ eF.argRefs = [] ∧ eF.mapRefs = [] ∧
      Rj.exprs = s.exprs ++ ([eF] ++ juxtNodes (g + 1) f₁ f₂ g ci) ∧
      (∃ tag A B, eF = .fixedMap tag A B ∧ (legWord Rj.program A).length + (legWord Rj.program B).length ≤ 6) := by
    refine ⟨.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
      ((List.range src.length).map (s.program.length + ·))
      ((List.range tgt.length).map (s.program.length + src.length + ·)), rfl, rfl, rfl, ?_, _, _, _, rfl, ?_⟩
    · rw [hRj]; unfold Record.mgJuxt; rw [hfo₁, hfo₂]; simp [Record.pushExprs_exprs]; refine ⟨⟨rfl, ?_⟩, rfl⟩; simp [htgtdef, hsrcdef]; intros; rfl
    · have hA := legWord_sbWireNodes K (src ++ tgt) s.program 0 src.length (by simp)
      have hB := legWord_sbWireNodes K (src ++ tgt) s.program src.length tgt.length (by simp)
      simp only [Nat.add_zero] at hA
      rw [hRjp]
      change (legWord (s.program ++ Record.sbWireNodes K (src ++ tgt)) _).length +
        (legWord (s.program ++ Record.sbWireNodes K (src ++ tgt)) _).length ≤ 6
      rw [hA, hB]
      simp only [List.length_map, List.length_take, List.length_drop, List.length_append]
      have a := hsrc gR; have b := hsrc gL; have c := hsrc f₁.right; have d := hsrc f₁.left
      have e := hsrc f₂.right; have f := hsrc f₂.left
      simp only [hsrcdef, htgtdef, optWires, List.length_append] at *
      omega
  obtain ⟨eF, eFr, eFa, eFm, hRje, eFfix⟩ := hesE
  have hRe : R.exprs = s.exprs ++ ([eF] ++ juxtNodes (g + 1) f₁ f₂ g ci) := hRje
  have hRp : R.program = s.program ++ more := by show Rj.program = _; rw [hshape]
  have hRfa : R.faces = (s.faces.modify fB fun f => (f.1, f.2.1, g + 4)).eraseIdx fD := by
    show Rj.faces.eraseIdx fD = _; rw [hshape]
  have hRfo : R.forms = (s.forms.filter fun h => h.node ≠ f₂.node).map fun h =>
      if h.node = f₁.node then J else h := by
    show Rj.forms = _; rw [hshape]
  have hlen : R.exprs.length = g + 5 := by rw [hRe]; simp [juxtNodes, hgdef]
  have hext : s.Extends R := ⟨⟨more, hRp⟩, ⟨_, hRe⟩⟩
  have hvR : ∀ i, nodeValue K R i = nodeValue K Rj i := nodeValue_eq_of K rfl rfl
  have hlR : ∀ i, R.exprLegs K i = Rj.exprLegs K i := fun _ => rfl
  -- the old nodes
  have b₁n : f₁.node < g := hs₁.1
  have b₁m : f₁.map < g := hs₁.2.1
  have b₂n : f₂.node < g := hs₂.1
  have b₂m : f₂.map < g := hs₂.2.1
  have hmf₁ := hg.mapsFree f₁ hm₁
  have hmf₂ := hg.mapsFree f₂ hm₂
  have hfB' : fB < C.length := by omega
  have hfD' : fD < C.length := by omega
  have hFB : s.faces[fB] ∈ s.faces := List.getElem_mem hfB
  have hFD : s.faces[fD] ∈ s.faces := List.getElem_mem hfD
  have hFBc : (s.faces[fB]).2.2 = f₁.node := by rw [hc₁]; simp [hC]
  have hFDc : (s.faces[fD]).2.2 = f₂.node := by rw [hc₂]; simp [hC]
  have hmap_ne : ∀ fm ∈ s.forms, fm.map ≠ f₁.node ∧ fm.map ≠ f₂.node := fun fm h =>
    ⟨fun e => (hg.mapsFree fm h).2.2 _ hFB (e.trans hFBc.symm),
      fun e => (hg.mapsFree fm h).2.2 _ hFD (e.trans hFDc.symm)⟩
  have hold_lt : ∀ c ∈ s.exprs.flatMap ENode.refs, c < g := fun c hc => by
    have := refs_lt_length hg.exprBackward hc; omega
  have hold_alt : ∀ c ∈ s.exprs.flatMap ENode.argRefs, c ∈ s.exprs.flatMap ENode.refs := fun c hc => by
    obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp hc
    exact List.mem_flatMap.mpr ⟨e, he, argRefs_sub_refs e c hce⟩
  have hmapRefs_sub : ∀ c ∈ s.exprs.flatMap ENode.mapRefs, c ∈ s.exprs.flatMap ENode.refs := fun c hc => by
    obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp hc
    refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
    revert hce
    cases e <;> simp only [ENode.mapRefs, ENode.refs, List.not_mem_nil, List.mem_singleton, List.mem_cons,
      or_false, IsEmpty.forall_iff, imp_self] <;> tauto
  have hCb : ∀ x ∈ C, x < g := fun x hx => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx; exact hg.below.faces f hf
  have hCf : ∀ x ∈ C, ∃ f ∈ s.faces, f.2.2 = x := fun x hx => List.mem_map.mp hx
  have hmm : f₁.map ≠ f₂.map := fun e => hf12 (List.inj_on_of_nodup_map hg.formsNodup.2 hm₁ hm₂ e)
  -- the new nodes
  have hLeq : [eF] ++ juxtNodes (g + 1) f₁ f₂ g ci = [eF, .mtensor f₁.map f₂.map, .mcomp g (g + 1),
      .scalar ci (g + 1 + 1), .juxt f₁.node f₂.node] := rfl
  have hNr : ([eF] ++ juxtNodes (g + 1) f₁ f₂ g ci).flatMap ENode.refs =
      [f₁.map, f₂.map, g, g + 1, g + 1 + 1, f₁.node, f₂.node] := by
    rw [hLeq, List.flatMap_cons, eFr]; rfl
  have hNa : ([eF] ++ juxtNodes (g + 1) f₁ f₂ g ci).flatMap ENode.argRefs =
      [f₁.map, f₂.map, g, g + 1, g + 1 + 1, f₁.node, f₂.node] := by
    rw [hLeq, List.flatMap_cons, eFa]; rfl
  have hNm : ([eF] ++ juxtNodes (g + 1) f₁ f₂ g ci).flatMap ENode.mapRefs = [] := by
    rw [hLeq, List.flatMap_cons, eFm]; rfl
  have hRr : R.exprs.flatMap ENode.refs = s.exprs.flatMap ENode.refs ++
      [f₁.map, f₂.map, g, g + 1, g + 1 + 1, f₁.node, f₂.node] := by rw [hRe, List.flatMap_append, hNr]
  have hRa : R.exprs.flatMap ENode.argRefs = s.exprs.flatMap ENode.argRefs ++
      [f₁.map, f₂.map, g, g + 1, g + 1 + 1, f₁.node, f₂.node] := by rw [hRe, List.flatMap_append, hNa]
  have hRm : R.exprs.flatMap ENode.mapRefs = s.exprs.flatMap ENode.mapRefs := by
    rw [hRe, List.flatMap_append, hNm, List.append_nil]
  -- the contents
  have hRC : R.faces.map (fun f => f.2.2) = (C.set fB (g + 4)).eraseIdx fD := by
    rw [hRfa, map_eraseIdx_eq, map_content_modify]
  have memC : ∀ x ∈ R.faces.map (fun f => f.2.2), x = g + 4 ∨ (x ∈ C ∧ x ≠ f₁.node ∧ x ≠ f₂.node) := by
    intro x hx
    rw [hRC] at hx
    rcases mem_set_eraseIdx hCnd hfB' hfD' hBD hx with e | ⟨h₁, h₂, h₃⟩
    · exact .inl e
    · exact .inr ⟨h₁, by rw [hc₁]; exact h₂, by rw [hc₂]; exact h₃⟩
  have memCf : ∀ f ∈ R.faces, f.2.2 = g + 4 ∨ (f.2.2 ∈ C ∧ f.2.2 ≠ f₁.node ∧ f.2.2 ≠ f₂.node) := fun f hf =>
    memC _ (List.mem_map_of_mem hf)
  -- the forms
  have memF : ∀ h ∈ R.forms, h = J ∨ (h ∈ s.forms ∧ h.node ≠ f₁.node ∧ h.node ≠ f₂.node) := by
    intro h hh
    rw [hRfo] at hh
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hh
    obtain ⟨hy, hy2⟩ := List.mem_filter.mp hy
    simp only [ne_eq, decide_eq_true_eq] at hy2
    by_cases e : y.node = f₁.node
    · rw [_root_.if_pos e]; exact .inl rfl
    · rw [_root_.if_neg e]; exact .inr ⟨hy, e, hy2⟩
  have hJmem : J ∈ R.forms := by
    rw [hRfo]
    exact List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨hm₁, by simpa using h12⟩, by simp⟩
  have hJn : J.node = g + 4 := rfl
  have hJm : J.map = g + 3 := rfl
  have hfb : ∀ h ∈ s.forms, h.node < g ∧ h.map < g := hg.below.forms
  have hnodeinj : ∀ x ∈ s.forms, ∀ y ∈ s.forms, x.node = y.node → x = y := fun x hx y hy e =>
    List.inj_on_of_nodup_map hg.formsNodup.1 hx hy e
  have hmapinj : ∀ x ∈ s.forms, ∀ y ∈ s.forms, x.map = y.map → x = y := fun x hx y hy e =>
    List.inj_on_of_nodup_map hg.formsNodup.2 hx hy e
  -- the fields
  have hBk : R.ExprsBackward := by
    intro i hi c hc
    by_cases hold : i < g
    · have e : R.exprs[i] = s.exprs[i] := by
        rw [List.getElem_of_eq hRe hi, List.getElem_append_left hold]
      rw [e] at hc; exact hg.exprBackward i hold c hc
    · obtain ⟨j, rfl⟩ : ∃ j, i = g + j := ⟨i - g, by omega⟩
      have hj : j < 5 := by omega
      have e : R.exprs[g + j] = [eF, .mtensor f₁.map f₂.map, .mcomp g (g + 1),
          .scalar ci (g + 1 + 1), .juxt f₁.node f₂.node][j]'(by simp; omega) := by
        rw [List.getElem_of_eq hRe hi, List.getElem_append_right (by omega)]; simp only [hLeq]; congr 1; omega
      rw [e] at hc
      interval_cases j
      · rw [List.getElem_cons_zero, eFr] at hc; simp at hc
      all_goals (simp [ENode.refs] at hc; omega)
  have hlin : R.ExprsLinear := by
    intro j
    rw [hRa, hRm]
    obtain ⟨h1, h2⟩ := hg.linear j
    refine ⟨?_, h2⟩
    rw [List.count_append]
    by_cases hj : j ∈ [f₁.map, f₂.map, g, g + 1, g + 1 + 1, f₁.node, f₂.node]
    · have h0 : (s.exprs.flatMap ENode.argRefs).count j = 0 := by
        rw [List.count_eq_zero]
        intro hm
        have hmr := hold_alt j hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hmf₁.1 hm
        · exact hmf₂.1 hm
        · have := hold_lt _ hmr; omega
        · have := hold_lt _ hmr; omega
        · have := hold_lt _ hmr; omega
        · exact hg.contentsFree.2 _ hFB (by rw [hFBc]; exact hmr)
        · exact hg.contentsFree.2 _ hFD (by rw [hFDc]; exact hmr)
      have hnd : [f₁.map, f₂.map, g, g + 1, g + 1 + 1, f₁.node, f₂.node].Nodup := by
        have a := hmap_ne f₁ hm₁
        have b := hmap_ne f₂ hm₂
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        exact ⟨⟨hmm, by omega, by omega, by omega, a.1, a.2⟩, ⟨by omega, by omega, by omega, b.1, b.2⟩,
          ⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, h12,
          not_false⟩
      rw [h0, List.count_eq_one_of_mem hnd hj]
    · rw [List.count_eq_zero_of_not_mem hj]; omega
  have hcf : R.ContentsFree := by
    refine ⟨by rw [hRC]; exact nodup_set_eraseIdx hCnd fB fD (fun h => by have := hCb _ h; omega), ?_⟩
    intro f hf hmem
    rw [hRr] at hmem
    rcases memCf f hf with e | ⟨hxC, hx1, hx2⟩
    · rw [e] at hmem
      rcases List.mem_append.mp hmem with h | h
      · have := hold_lt _ h; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
    · obtain ⟨f', hf', e'⟩ := hCf _ hxC
      rcases List.mem_append.mp hmem with h | h
      · exact hg.contentsFree.2 f' hf' (by rw [e']; exact h)
      · have := hCb _ hxC
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h | h
        · exact hmf₁.2.2 f' hf' (by rw [e', h])
        · exact hmf₂.2.2 f' hf' (by rw [e', h])
        all_goals omega
  have hmf : ∀ fm ∈ R.forms, fm.map ∉ R.exprs.flatMap ENode.argRefs ∧
      (fm.map ∈ R.exprs.flatMap ENode.mapRefs → ∃ b, R.exprs[fm.node]? = some (.apply fm.map b)) ∧
      ∀ f ∈ R.faces, fm.map ≠ f.2.2 := by
    intro fm hfm
    rw [hRa, hRm]
    rcases memF fm hfm with rfl | ⟨hh, hn1, hn2⟩
    · refine ⟨fun h => ?_, fun h => ?_, fun f hf => ?_⟩
      · rw [hJm] at h
        rcases List.mem_append.mp h with h | h
        · have := hold_lt _ (hold_alt _ h); omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
      · rw [hJm] at h; have := hold_lt _ (hmapRefs_sub _ h); omega
      · rw [hJm]
        rcases memCf f hf with e | ⟨hxC, -, -⟩
        · omega
        · have := hCb _ hxC; omega
    · have hb := hfb fm hh
      have hne₁ : fm ≠ f₁ := fun e => hn1 (by rw [e])
      have hne₂ : fm ≠ f₂ := fun e => hn2 (by rw [e])
      have hmm₁ : fm.map ≠ f₁.map := fun e => hne₁ (hmapinj fm hh f₁ hm₁ e)
      have hmm₂ : fm.map ≠ f₂.map := fun e => hne₂ (hmapinj fm hh f₂ hm₂ e)
      have hmn := hmap_ne fm hh
      refine ⟨fun h => ?_, fun h => ?_, fun f hf => ?_⟩
      · rcases List.mem_append.mp h with h | h
        · exact (hg.mapsFree fm hh).1 h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
      · obtain ⟨b, hb'⟩ := (hg.mapsFree fm hh).2.1 h
        refine ⟨b, ?_⟩
        rw [hRe, List.getElem?_append_left hb.1]; exact hb'
      · rcases memCf f hf with e | ⟨hxC, -, -⟩
        · omega
        · obtain ⟨f', hf', e'⟩ := hCf _ hxC
          rw [← e']; exact (hg.mapsFree fm hh).2.2 f' hf'
  have hfnd : (R.forms.map BVForm.node).Nodup ∧ (R.forms.map BVForm.map).Nodup := by
    have hfl : (s.forms.filter fun h => h.node ≠ f₂.node).Nodup :=
      (List.Nodup.of_map _ hg.formsNodup.1).sublist List.filter_sublist
    rw [hRfo, List.map_map, List.map_map]
    refine ⟨List.Nodup.map_on (fun x hx y hy e => ?_) hfl, List.Nodup.map_on (fun x hx y hy e => ?_) hfl⟩
    · have hx' := (List.mem_filter.mp hx).1
      have hy' := (List.mem_filter.mp hy).1
      simp only [Function.comp_apply] at e
      have bx := hfb x hx'; have bY := hfb y hy'
      by_cases ex : x.node = f₁.node <;> by_cases ey : y.node = f₁.node
      · exact hnodeinj x hx' y hy' (ex.trans ey.symm)
      · rw [_root_.if_pos ex, _root_.if_neg ey] at e; simp [J, mgJForm] at e; omega
      · rw [_root_.if_neg ex, _root_.if_pos ey] at e; simp [J, mgJForm] at e; omega
      · rw [_root_.if_neg ex, _root_.if_neg ey] at e; exact hnodeinj x hx' y hy' e
    · have hx' := (List.mem_filter.mp hx).1
      have hy' := (List.mem_filter.mp hy).1
      simp only [Function.comp_apply] at e
      have bx := hfb x hx'; have bY := hfb y hy'
      by_cases ex : x.node = f₁.node <;> by_cases ey : y.node = f₁.node
      · exact hnodeinj x hx' y hy' (ex.trans ey.symm)
      · rw [_root_.if_pos ex, _root_.if_neg ey] at e; simp [J, mgJForm] at e; omega
      · rw [_root_.if_neg ex, _root_.if_pos ey] at e; simp [J, mgJForm] at e; omega
      · rw [_root_.if_neg ex, _root_.if_neg ey] at e; exact hmapinj x hx' y hy' e
  have hbelow : Record.FaceSwap.OldBelow R := by
    refine ⟨fun h hh => ?_, fun f hf => ?_⟩
    · rw [hlen]
      rcases memF h hh with rfl | ⟨hh, -, -⟩
      · exact ⟨by rw [hJn]; omega, by rw [hJm]; omega⟩
      · have := hfb h hh; omega
    · rw [hlen]
      rcases memCf f hf with e | ⟨hxC, -, -⟩
      · omega
      · have := hCb _ hxC; omega
  have hT' : R.ExprTyped K := exprTyped_extend_of hg.old hext hg.exprTyped hg.exprBackward hT
  have hon := itemsOn_of_wellTyped hg.old.typed
  have hfi : ∀ fm ∈ R.forms, ∃ src tgt, R.exprLegs K fm.node = some ([], tgt) ∧ R.exprLegs K fm.map = some (src, tgt) := by
    intro fm hfm
    rcases memF fm hfm with rfl | ⟨hh, -, -⟩
    · obtain ⟨S', hS'⟩ := hM
      exact ⟨S', T₁ ++ T₂, hL, hS'⟩
    · obtain ⟨src, tgt, h₁, h₂⟩ := hg.formItems fm hh
      refine ⟨src, tgt, ?_, ?_⟩
      · rw [exprLegs_extend hg.old.detached hext hg.old.backward hg.old.below hon _ (hfb fm hh).1, h₁]
      · rw [exprLegs_extend hg.old.detached hext hg.old.backward hg.old.below hon _ (hfb fm hh).2, h₂]
  have hsnd : ∀ fm ∈ R.forms, R.FormSoundAt K Kt fm := by
    intro fm hfm
    rcases memF fm hfm with rfl | ⟨hh, -, -⟩
    · exact hFR.sound
    · exact formSoundAt_extend hg.old hext (hg.sound fm hh)
  have hbk : ∀ fm ∈ R.forms, OptBank bank true fm.right ∧ OptBank bank false fm.left := by
    intro fm hfm
    rcases memF fm hfm with rfl | ⟨hh, -, -⟩
    · exact ⟨hFR.right, hFR.left⟩
    · exact hg.banks fm hh
  have hgen : ∀ fm ∈ R.forms, Gen (nodeValue K R fm.map) := by
    intro fm hfm
    rcases memF fm hfm with rfl | ⟨hh, -, -⟩
    · exact hgenW (hg.gen f₁ hm₁) (hg.gen f₂ hm₂)
    · rw [nodeValue_extend hg.old.detached hext hg.old.backward hg.old.below _ (hfb fm hh).2]
      exact hg.gen fm hh
  have hhf : ∀ f ∈ R.faces, ∃ fm ∈ R.forms, fm.node = f.2.2 := by
    intro f hf
    rcases memCf f hf with e | ⟨hxC, hx1, hx2⟩
    · exact ⟨J, hJmem, by rw [e]; exact hJn⟩
    · obtain ⟨f', hf', e'⟩ := hCf _ hxC
      obtain ⟨h, hh, hhn⟩ := hg.hasForm f' hf'
      refine ⟨h, ?_, by rw [hhn, e']⟩
      rw [hRfo]
      refine List.mem_map.mpr ⟨h, List.mem_filter.mpr ⟨hh, by simpa [hhn, e'] using hx2⟩, ?_⟩
      rw [_root_.if_neg (by rw [hhn, e']; exact hx1)]
  -- the nodes below
  set B := R.below (R.exprs.length + 1) with hBdef
  set Bs := s.below (s.exprs.length + 1) with hBsdef
  have bOld' : ∀ F u, u < g → g < F → R.below F u = Bs u := fun F u hu hF => by
    rw [below_append_eq hRe hg.exprBackward F u hu, below_fuel_eq hg.exprBackward u F (g + 1) (by omega) (by omega)]
  have bOld : ∀ u < g, B u = Bs u := fun u hu => bOld' _ u hu (by rw [hlen]; omega)
  have bsl : ∀ u < g, ∀ x ∈ Bs u, x < g := fun u hu x hx => below_lt hg.exprBackward _ u hu x hx
  have gget : ∀ j, j < 5 → R.exprs[g + j]? = [eF, .mtensor f₁.map f₂.map, .mcomp g (g + 1),
      .scalar ci (g + 1 + 1), .juxt f₁.node f₂.node][j]? := fun j hj => by
    rw [hRe, List.getElem?_append_right (by omega), hLeq]; congr 1; omega
  have bJn : B (g + 4) = (g + 4) :: (Bs f₁.node ++ Bs f₂.node) := by
    rw [hBdef, hlen, Record.FaceSwap.below_getD (show R.exprs[g + 4]? = some (.juxt f₁.node f₂.node) from gget 4 (by omega))]
    simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [bOld' _ _ b₁n (by omega), bOld' _ _ b₂n (by omega)]
  have bJm : B (g + 3) = (g + 3) :: (g + 1 + 1) :: g :: (g + 1) :: (Bs f₁.map ++ Bs f₂.map) := by
    rw [hBdef, hlen, Record.FaceSwap.below_getD (show R.exprs[g + 3]? = some (.scalar ci (g + 1 + 1)) from gget 3 (by omega))]
    simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show g + 5 = (g + 4) + 1 from rfl,
      Record.FaceSwap.below_getD (show R.exprs[g + 1 + 1]? = some (.mcomp g (g + 1)) from gget 2 (by omega))]
    simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show g + 4 = (g + 3) + 1 from rfl,
      Record.FaceSwap.below_getD (show R.exprs[g]? = some eF from gget 0 (by omega)),
      Record.FaceSwap.below_getD (show R.exprs[g + 1]? = some (.mtensor f₁.map f₂.map) from gget 1 (by omega))]
    rw [eFr]
    simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [bOld' _ _ b₁m (by omega), bOld' _ _ b₂m (by omega)]
    simp
  obtain ⟨hs1, hs2, hs3⟩ := hg.belowSep
  have hCflat : (C.flatMap Bs).Nodup := hs1
  have hc₁C : f₁.node ∈ C := by rw [hc₁]; exact List.getElem_mem _
  have hc₂C : f₂.node ∈ C := by rw [hc₂]; exact List.getElem_mem _
  have hMflat : ((s.forms.map BVForm.map).flatMap Bs).Nodup := hs2
  have hm₁M : f₁.map ∈ s.forms.map BVForm.map := List.mem_map_of_mem hm₁
  have hm₂M : f₂.map ∈ s.forms.map BVForm.map := List.mem_map_of_mem hm₂
  have dd : ∀ {l₁ l₂ : List ℕ}, List.Disjoint l₁ l₂ → ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b :=
    fun d a ha b hb hab => d ha (hab ▸ hb)
  have dC : ∀ {x y : ℕ}, x ∈ C → y ∈ C → x ≠ y → List.Disjoint (Bs x) (Bs y) :=
    fun hx hy hxy => flatMap_pieces_disjoint hCflat hx hy hxy
  have dM : ∀ {x y : ℕ}, x ∈ s.forms.map BVForm.map → y ∈ s.forms.map BVForm.map → x ≠ y →
      List.Disjoint (Bs x) (Bs y) := fun hx hy hxy => flatMap_pieces_disjoint hMflat hx hy hxy
  have piece_J : (B (g + 4)).Nodup ∧ ∀ y ∈ C, y ≠ f₁.node → y ≠ f₂.node → List.Disjoint (B (g + 4)) (Bs y) := by
    rw [bJn]
    refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_append.mpr ⟨flatMap_nodup_piece hCflat hc₁C,
      flatMap_nodup_piece hCflat hc₂C, dd (dC hc₁C hc₂C h12)⟩⟩, fun y hy hy1 hy2 => ?_⟩
    · rcases List.mem_append.mp h with h | h
      · have := bsl _ b₁n _ h; omega
      · have := bsl _ b₂n _ h; omega
    · intro x hx hx'
      rcases List.mem_cons.mp hx with rfl | hx
      · have := bsl _ (hCb _ hy) _ hx'; omega
      · rcases List.mem_append.mp hx with hx | hx
        · exact dC hc₁C hy (Ne.symm hy1) hx hx'
        · exact dC hc₂C hy (Ne.symm hy2) hx hx'
  have hbs : R.BelowSep := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hRC]
      refine flatMap_nodup_of_pieces (nodup_set_eraseIdx hCnd fB fD (fun h => by have := hCb _ h; omega)) B
        (fun x hx => ?_) (fun x hx y hy hxy => ?_)
      · rcases memC x (by rw [hRC]; exact hx) with rfl | ⟨hxC, -, -⟩
        · exact piece_J.1
        · rw [bOld _ (hCb _ hxC)]; exact flatMap_nodup_piece hCflat hxC
      · rcases memC x (by rw [hRC]; exact hx) with rfl | ⟨hxC, hx1, hx2⟩ <;>
          rcases memC y (by rw [hRC]; exact hy) with rfl | ⟨hyC, hy1, hy2⟩
        · exact absurd rfl hxy
        · rw [bOld _ (hCb _ hyC)]; exact piece_J.2 y hyC hy1 hy2
        · rw [bOld _ (hCb _ hxC)]; exact (piece_J.2 x hxC hx1 hx2).symm
        · rw [bOld _ (hCb _ hxC), bOld _ (hCb _ hyC)]; exact dC hxC hyC hxy
    · have memM : ∀ x ∈ R.forms.map BVForm.map, x = g + 3 ∨
          (x ∈ s.forms.map BVForm.map ∧ x ≠ f₁.map ∧ x ≠ f₂.map) := by
        intro x hx
        obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
        rcases memF h hh with rfl | ⟨hh', hn1, hn2⟩
        · exact .inl rfl
        · exact .inr ⟨List.mem_map_of_mem hh', fun e => hn1 (by rw [hmapinj h hh' f₁ hm₁ e]),
            fun e => hn2 (by rw [hmapinj h hh' f₂ hm₂ e])⟩
      have hMb : ∀ x ∈ s.forms.map BVForm.map, x < g := fun x hx => by
        obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx; exact (hfb h hh).2
      have pJ : (B (g + 3)).Nodup ∧ ∀ y ∈ s.forms.map BVForm.map, y ≠ f₁.map → y ≠ f₂.map →
          List.Disjoint (B (g + 3)) (Bs y) := by
        rw [bJm]
        have hn12 := List.nodup_append.mpr ⟨flatMap_nodup_piece hMflat hm₁M, flatMap_nodup_piece hMflat hm₂M,
          dd (dM hm₁M hm₂M hmm)⟩
        have lt : ∀ x ∈ Bs f₁.map ++ Bs f₂.map, x < g := fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact bsl _ b₁m _ h
          · exact bsl _ b₂m _ h
        refine ⟨?_, fun y hy hy1 hy2 x hx hx' => ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, not_or]
          refine ⟨⟨by omega, by omega, by omega, fun h => by have := lt _ h; omega⟩,
            ⟨by omega, by omega, fun h => by have := lt _ h; omega⟩, ⟨by omega, fun h => by have := lt _ h; omega⟩,
            fun h => by have := lt _ h; omega, hn12⟩
        · have := bsl _ (hMb _ hy) _ hx'
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | rfl | rfl | hx
          all_goals try omega
          rcases List.mem_append.mp hx with hx | hx
          · exact dM hm₁M hy (Ne.symm hy1) hx hx'
          · exact dM hm₂M hy (Ne.symm hy2) hx hx'
      refine flatMap_nodup_of_pieces hfnd.2 B (fun x hx => ?_) (fun x hx y hy hxy => ?_)
      · rcases memM x hx with rfl | ⟨hxM, -, -⟩
        · exact pJ.1
        · rw [bOld _ (hMb _ hxM)]; exact flatMap_nodup_piece hMflat hxM
      · rcases memM x hx with rfl | ⟨hxM, hx1, hx2⟩ <;> rcases memM y hy with rfl | ⟨hyM, hy1, hy2⟩
        · exact absurd rfl hxy
        · rw [bOld _ (hMb _ hyM)]; exact pJ.2 y hyM hy1 hy2
        · rw [bOld _ (hMb _ hxM)]; exact (pJ.2 x hxM hx1 hx2).symm
        · rw [bOld _ (hMb _ hxM), bOld _ (hMb _ hyM)]; exact dM hxM hyM hxy
    · intro f hf fm hfm hne x hx hx'
      change x ∈ B _ at hx
      change x ∈ B _ at hx'
      rcases memCf f hf with e | ⟨hxC, hx1, hx2⟩ <;> rcases memF fm hfm with rfl | ⟨hh, hn1, hn2⟩
      · exact hne (by rw [e]; exact hJn)
      · rw [e, bJn] at hx
        rw [bOld _ (hfb fm hh).2] at hx'
        have := bsl _ (hfb fm hh).2 _ hx'
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · rcases List.mem_append.mp hx with hx | hx
          · exact hs3 _ hFB fm hh (by rw [hFBc]; exact hn1) x (by rw [hFBc]; exact hx) hx'
          · exact hs3 _ hFD fm hh (by rw [hFDc]; exact hn2) x (by rw [hFDc]; exact hx) hx'
      · obtain ⟨f', hf', e'⟩ := hCf _ hxC
        rw [bOld _ (hCb _ hxC)] at hx
        rw [hJm, bJm] at hx'
        have := bsl _ (hCb _ hxC) _ hx
        simp only [List.mem_cons] at hx'
        rcases hx' with rfl | rfl | rfl | rfl | hx'
        all_goals try omega
        rcases List.mem_append.mp hx' with hx' | hx'
        · exact hs3 f' hf' f₁ hm₁ (by rw [e']; exact Ne.symm hx1) x (by rw [e']; exact hx) hx'
        · exact hs3 f' hf' f₂ hm₂ (by rw [e']; exact Ne.symm hx2) x (by rw [e']; exact hx) hx'
      · obtain ⟨f', hf', e'⟩ := hCf _ hxC
        rw [bOld _ (hCb _ hxC)] at hx
        rw [bOld _ (hfb fm hh).2] at hx'
        exact hs3 f' hf' fm hh (by rw [e']; exact hne) x (by rw [e']; exact hx) hx'
  have hfix : ∀ e ∈ R.exprs, match e with
      | .fixed _ s' g' => (legWord R.program s').length + (legWord R.program g').length ≤ K.arity
      | .fixedMap _ s' g' => (legWord R.program s').length + (legWord R.program g').length ≤ K.arity
      | _ => True := by
    refine fixedArity_extend hext hg.old.below hg.fixedArity hRe fun e he => ?_
    rw [hLeq] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨tag, A, B', he, hle⟩ := eFfix
      rw [he]
      have := ops.arity_six
      show (legWord Rj.program A).length + (legWord Rj.program B').length ≤ K.arity
      omega
    all_goals trivial
  refine ⟨⟨⟨hO.backward, hO.below, fun i hi => hO.typed i hi, hO.detached⟩, hT', hBk, ?_, hFR.on, hlin, hcf, hmf, hfnd, hbelow, hfi, hsnd, hbk, hgen, hhf, hbs, hfix⟩, hlen, rfl,
    hRfa, hRfo⟩
  rw [hRp]; exact hneW

end Record.GState

end SymPlGH.Paper.Section14Record
