module

public import SymPlGH.Paper.Section14RecordMoveWLPInvFormsClose

/-!
# The maps of the forms after the move at an unshaded doubled leaf are free (proof of Lemma 14.23, `Boxes`)

The new form of the content of the face beyond lies on new nodes, its map is referred to by no node, and the steps
apply no map. The maps of the other forms are referred to by no new node, since the steps refer only to the node and
the map of the forms they act on. So after the move the map of every form is referred to by no node as an argument,
as a map only by the node of its form, and is no content; and the forms are of distinct nodes with distinct maps
(`wlpStep_mapsFree`, `wlpStep_formsNodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop}

section Steps

variable (ops : KitFormOps K Kt letters bank Gen)

theorem rotStep_mapRefs (s : Record) (fm : BVForm) (l : List (ℕ × Bool)) :
    (wlpRotStep ops s fm l).1.exprs.flatMap ENode.mapRefs = s.exprs.flatMap ENode.mapRefs := by
  cases l with
  | nil => rfl
  | cons y l =>
    rw [show (wlpRotStep ops s fm (y :: l)).1.exprs = _ from Record.pushExprs_exprs _ _, List.flatMap_append]
    simp only [rotateNodes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    cases fm.right <;> cases fm.left <;> simp [rotSideNode, ENode.mapRefs]

theorem juxtStep_mapRefs (s : Record) (f₁ f₂ : BVForm) :
    (wlpJuxtStep ops s f₁ f₂).1.exprs.flatMap ENode.mapRefs = s.exprs.flatMap ENode.mapRefs := by
  rw [show (wlpJuxtStep ops s f₁ f₂).1.exprs = _ from Record.pushExprs_exprs _ _, List.flatMap_append]
  simp [juxtNodes, ENode.mapRefs]

theorem closeStep_mapRefs (s : Record) (fm : BVForm) (pos : ℕ) (U : Option (ℕ × ℕ × Bool)) :
    (wlpCloseStep s fm pos U).1.exprs.flatMap ENode.mapRefs = s.exprs.flatMap ENode.mapRefs := by
  rcases U with _ | ⟨k, p, inv⟩
  · rfl
  · cases inv <;> simp [wlpCloseStep, Record.pushExprs_exprs, ENode.mapRefs]

theorem rotStep_form_ge (s : Record) (fm : BVForm) (l : List (ℕ × Bool)) {b : ℕ} (hn : b ≤ fm.node)
    (hm : b ≤ fm.map) (hs : b ≤ s.exprs.length) :
    b ≤ (wlpRotStep ops s fm l).2.node ∧ b ≤ (wlpRotStep ops s fm l).2.map := by
  rcases wlpRotStep_form ops s fm l with e | ⟨h₁, h₂⟩
  · rw [e]; exact ⟨hn, hm⟩
  · omega

theorem closeStep_form_ge (s : Record) (fm : BVForm) (pos : ℕ) (U : Option (ℕ × ℕ × Bool)) {b : ℕ}
    (hn : b ≤ fm.node) (hm : b ≤ fm.map) (hs : b ≤ s.exprs.length) :
    b ≤ (wlpCloseStep s fm pos U).2.node ∧ b ≤ (wlpCloseStep s fm pos U).2.map := by
  rcases wlpCloseStep_form s fm pos U with e | ⟨h₁, h₂⟩
  · rw [e]; exact ⟨hn, hm⟩
  · omega

/-- **The new form lies on new nodes, and the steps apply no map.** -/
theorem wlpContent_new (lk : LeafEmission) (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool)) (new : List RItem) :
    (r.wlpS₀ lk d).exprs.length ≤ (wlpContent ops lk r d U new).2.node ∧
      (r.wlpS₀ lk d).exprs.length ≤ (wlpContent ops lk r d U new).2.map ∧
      (wlpContent ops lk r d U new).1.exprs.flatMap ENode.mapRefs = (r.wlpS₀ lk d).exprs.flatMap ENode.mapRefs := by
  set s₀ := r.wlpS₀ lk d
  set x₁ := wlpRotStep ops s₀ (r.wlpFρ d) ((r.wlpPre d).map r.wlpItemPair)
  set x₂ := wlpJuxtStep ops x₁.1 (r.wlpFE lk d) x₁.2
  set x₃ := wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) U
  have l₁ : s₀.exprs.length ≤ x₁.1.exprs.length := wlpRotStep_len ops s₀ (r.wlpFρ d) ((r.wlpPre d).map r.wlpItemPair)
  have j₁ : x₂.2.node = x₁.1.exprs.length + 4 := (wlpJuxtStep_form ops x₁.1 (r.wlpFE lk d) x₁.2).1
  have j₂ : x₂.2.map = x₁.1.exprs.length + 3 := (wlpJuxtStep_form ops x₁.1 (r.wlpFE lk d) x₁.2).2
  have l₂ : x₁.1.exprs.length ≤ x₂.1.exprs.length := wlpExt_le (wlpJuxtStep_ext ops x₁.1 (r.wlpFE lk d) x₁.2)
  have l₃ : x₂.1.exprs.length ≤ x₃.1.exprs.length := wlpCloseStep_len x₂.1 x₂.2 (itemsLetters s₀.program new) U
  have c₃ : s₀.exprs.length ≤ x₃.2.node ∧ s₀.exprs.length ≤ x₃.2.map :=
    closeStep_form_ge x₂.2 (s := x₂.1) (itemsLetters s₀.program new) U (b := s₀.exprs.length)
      (by rw [j₁]; omega) (by rw [j₂]; omega) (by omega)
  have c₄ := rotStep_form_ge ops x₃.1 x₃.2 ((new ++ r.wlpSuf d U).map r.wlpItemPair) c₃.1 c₃.2 (by omega)
  refine ⟨c₄.1, c₄.2, ?_⟩
  show (wlpRotStep ops x₃.1 x₃.2 _).1.exprs.flatMap ENode.mapRefs = _
  rw [rotStep_mapRefs, closeStep_mapRefs, juxtStep_mapRefs, rotStep_mapRefs]

end Steps

variable {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ}

/-- The faces after the move: the other faces with their contents, and the face beyond with the new content. -/
theorem wlpStep_face_cases (h : wlpStep ops lk r d = some r') {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) {f' : List ℕ × List (List RItem) × ℕ}
    (hf' : f' ∈ r'.faces) : ∃ f ∈ r.faces, d ∉ f.1 ∧
      ((r.graph.leafKi d ∈ f.1 ∧ f'.2.2 = (wlpContent ops lk r d U (r.wlpNew lk d)).2.node) ∨
        (r.graph.leafKi d ∉ f.1 ∧ f'.2.2 = f.2.2)) := by
  obtain ⟨U', cz', th', hs', -, -, -, -, -, -, hfaces, -⟩ := wlpStep_all h
  rw [hs] at hs'
  simp only [Option.some.injEq, Prod.mk.injEq] at hs'
  obtain ⟨rfl, -, -⟩ := hs'
  rw [hfaces, List.mem_filterMap] at hf'
  obtain ⟨f, hf, e⟩ := hf'
  by_cases hd : d ∈ f.1
  · simp [hd] at e
  · by_cases hk : r.graph.leafKi d ∈ f.1
    · simp only [hd, hk, ite_false, ite_true, Option.some.injEq] at e
      exact ⟨f, hf, hd, Or.inl ⟨hk, by rw [← e]⟩⟩
    · simp only [hd, hk, ite_false, Option.some.injEq] at e
      exact ⟨f, hf, hd, Or.inr ⟨hk, by rw [← e]⟩⟩

/-- **The maps of the forms after the move are free, and the forms are of distinct nodes with distinct maps.** -/
theorem wlpStep_mapsFree (hI : StageInv K letters r) (hF : LeafFaces r d (r.leafU d)) (hP : LeafForms r d)
    (hl : LeafRefsLaw lk r d) (h : wlpStep ops lk r d = some r') :
    (∀ fm ∈ r'.forms, fm.map ∉ r'.exprs.flatMap ENode.argRefs ∧
      (fm.map ∈ r'.exprs.flatMap ENode.mapRefs → ∃ b, r'.exprs[fm.node]? = some (.apply fm.map b)) ∧
      ∀ f ∈ r'.faces, fm.map ≠ f.2.2) ∧
    (r'.forms.map BVForm.node).Nodup ∧ (r'.forms.map BVForm.map).Nodup := by
  obtain ⟨U, cz, th, hs, -, -, -, -, hprog, hexprs, -, hforms⟩ := wlpStep_all h
  obtain ⟨d₁, d₂, d₃, d₄⟩ := wlpS₀_apart hI hF hP hl
  have S := content_chain_free ops (wlpS₀_backward hI hl) (wlpS₀_fρ_free hI hF hP hl) (wlpS₀_fE_free hI hF hP hl)
    d₁ d₂ d₃ d₄ ((r.wlpPre d).map r.wlpItemPair) ((r.wlpNew lk d ++ r.wlpSuf d U).map r.wlpItemPair)
    (itemsLetters (r.program ++ lk.prog r d) (r.wlpNew lk d)) U
  change StepFree (r.wlpS₀ lk d) _ (wlpContent ops lk r d U (r.wlpNew lk d)) at S
  obtain ⟨xn, xm, xmr⟩ := wlpContent_new ops lk r d U (r.wlpNew lk d)
  have hs₀ : (r.wlpS₀ lk d).exprs.length = r.exprs.length + (lk.exprs r d).length := by simp
  have hEx : r'.exprs = (wlpContent ops lk r d U (r.wlpNew lk d)).1.exprs := hexprs
  have hAr : r'.exprs.flatMap ENode.argRefs = (wlpContent ops lk r d U (r.wlpNew lk d)).1.allArgRefs := by rw [hEx]
  have hMr : r'.exprs.flatMap ENode.mapRefs = r.exprs.flatMap ENode.mapRefs ++
      (lk.exprs r d).flatMap ENode.mapRefs := by rw [hEx, xmr, wlpS₀_exprs, List.flatMap_append]
  have hlt : ∀ g ∈ r.forms, g.node < r.exprs.length ∧ g.map < r.exprs.length := fun g hg => by
    obtain ⟨src, tgt, h₁, h₂⟩ := hI.formItems g hg
    exact ⟨exprLegs_lt_of_some h₁, exprLegs_lt_of_some h₂⟩
  have hBr := hI.exprBackward
  -- the old forms that stay
  have old : ∀ g ∈ r.forms, g.node ≠ (r.faceWith (r.graph.leafKi d)).2.2 → g.node ≠ (r.faceWith d).2.2 →
      g ≠ r.wlpFρ d ∧ g ≠ r.wlpFB d := fun g _ h₁ h₂ =>
    ⟨fun e => h₁ (by rw [e, hP.beyondNode]), fun e => h₂ (by rw [e, hP.bigonNode])⟩
  have mapne : ∀ g ∈ r.forms, ∀ g' ∈ r.forms, g ≠ g' → g.map ≠ g'.map := fun g hg g' hg' hne e =>
    hne (eq_of_nodup_map hI.formsNodup.2 hg hg' e)
  have memF : ∀ g ∈ r'.forms, (g ∈ r.forms ∧ g.node ≠ (r.faceWith (r.graph.leafKi d)).2.2 ∧
      g.node ≠ (r.faceWith d).2.2) ∨ g = (wlpContent ops lk r d U (r.wlpNew lk d)).2 := by
    intro g hg
    rw [hforms, List.mem_append, List.mem_filter, List.mem_singleton] at hg
    rcases hg with ⟨hg, hp⟩ | rfl
    · left
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hp
      exact ⟨hg, hp.1, hp.2⟩
    · right; rfl
  have face_ne : ∀ (c : ℕ), c < (r.wlpS₀ lk d).exprs.length → ∀ f' ∈ r'.faces, f'.2.2 = c →
      ∃ f ∈ r.faces, d ∉ f.1 ∧ r.graph.leafKi d ∉ f.1 ∧ f.2.2 = c := by
    intro c hc f' hf' e
    obtain ⟨f, hf, hd, (⟨-, e'⟩ | ⟨hk, e'⟩)⟩ := wlpStep_face_cases h hs hf'
    · rw [e'] at e; omega
    · exact ⟨f, hf, hd, hk, e'.symm.trans e⟩
  refine ⟨fun g hg => ?_, ?_, ?_⟩
  · rcases memF g hg with ⟨hg, h₁, h₂⟩ | rfl
    · obtain ⟨nρ, nB⟩ := old g hg h₁ h₂
      have hgm := (hlt g hg).2
      have hfree := hI.mapsFree g hg
      refine ⟨?_, fun hm => ?_, fun f' hf' e => ?_⟩
      · rw [hAr]
        refine S.2.2.2.2.2 g.map (by omega) ?_ ?_
        · rw [allArgRefs_wlpS₀, List.mem_append, not_or]
          refine ⟨hfree.1, fun hm => ?_⟩
          obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hm
          exact lk_refs_old hl hgm (fun e' => hfree.2.2 _ hF.bigon.1 (e'.trans hP.bigonNode))
            (mapne g hg _ hP.bigonMem nB) (List.mem_flatMap.mpr ⟨e, he, argRefs_sub e _ hc⟩)
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          refine ⟨fun e => hfree.2.2 _ hF.beyond.1 (e.trans hP.beyondNode), mapne g hg _ hP.beyondMem nρ, ?_, ?_⟩
          · rcases hl.formNode with e | e
            · rw [e]; exact fun e' => hfree.2.2 _ hF.bigon.1 (e'.trans hP.bigonNode)
            · omega
          · rcases hl.formMap with e | e
            · rw [e]; exact mapne g hg _ hP.bigonMem nB
            · omega
      · rw [hMr, List.mem_append] at hm
        rcases hm with hm | hm
        · obtain ⟨b, hb⟩ := hfree.2.1 hm
          refine ⟨b, ?_⟩
          rw [hEx]
          obtain ⟨-, me, hme⟩ := wlpContent_ext ops lk r d U (r.wlpNew lk d)
          rw [hme, List.getElem?_append_left (by have := (hlt g hg).1; simp; omega), List.getElem?_append_left (hlt g hg).1, hb]
        · have := hl.mapNew _ hm; omega
      · obtain ⟨f, hf, -, -, e'⟩ := face_ne g.map (by omega) f' hf' e.symm
        exact hfree.2.2 f hf e'.symm
    · have hF' := S.2.2.1
      refine ⟨by rw [hAr]; exact hF'.2.2.2.2, fun hm => ?_, fun f' hf' e => ?_⟩
      · rw [hMr, List.mem_append] at hm
        rcases hm with hm | hm
        · have := allMapRefs_lt hBr hm; omega
        · exfalso
          obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hm
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
          have := hl.back i hi _ (mapRefs_sub _ _ hc)
          omega
      · obtain ⟨f, hf, hd, (⟨-, e'⟩ | ⟨hk, e'⟩)⟩ := wlpStep_face_cases h hs hf'
        · exact hF'.2.2.1 (e'.symm.trans e.symm)
        · have := face_content_lt hI.contentItems hf; omega
  · rw [hforms, List.map_append, List.nodup_append]
    refine ⟨(hI.formsNodup.1.sublist ((List.filter_sublist).map _)), List.nodup_singleton _, ?_⟩
    intro a ha b hb e
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    have := (hlt g (List.mem_of_mem_filter hg)).1
    rw [hb] at e; omega
  · rw [hforms, List.map_append, List.nodup_append]
    refine ⟨(hI.formsNodup.2.sublist ((List.filter_sublist).map _)), List.nodup_singleton _, ?_⟩
    intro a ha b hb e
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    have := (hlt g (List.mem_of_mem_filter hg)).2
    rw [hb] at e; omega

end SymPlGH.Paper.Section14Record
