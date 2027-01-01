module

public import SymPlGH.Paper.Section14RecordMoveWLPEmissionLaws
public import SymPlGH.Paper.Section14RecordMoveWLPInvProgOn

/-!
# The references of the emission (proof of Lemma 14.23)

The emission writes three runs of nodes: the rotation of the stored form of the bigon, the emitted vector with its
map, and the last rotation. Each run refers to earlier nodes only, to each node at most once as an argument and at
most once as a map, among the nodes before it only to the node and the map of the form it starts from, and it ends
with a form whose node and map are distinct and referred to by none of its nodes as an argument (`StepRefs`). Such
runs compose (`StepRefs.comp`), so the emission has the references that the move asks for (`leafEmission_refs`,
`LeafRefsLaw`). Its fixed tensors stand at the arity of the kit (`leafEmission_arity`), and the words it writes into
the program are words of listed letters (`leafEmission_progOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The references of a run of nodes** written after `n` nodes, from the form `fi` to the form `fo`. -/
structure StepRefs (es : List ENode) (n : ℕ) (fi fo : BVForm) : Prop where
  back : ∀ (j : ℕ) (hj : j < es.length), ∀ c ∈ (es[j]).refs, c < n + j
  argNodup : (es.flatMap ENode.argRefs).Nodup
  mapNodup : (es.flatMap ENode.mapRefs).Nodup
  old : ∀ c ∈ es.flatMap ENode.refs, c < n → c = fi.node ∨ c = fi.map
  mapNew : ∀ c ∈ es.flatMap ENode.mapRefs, n ≤ c
  formNode : fo.node = fi.node ∨ (n ≤ fo.node ∧ fo.node < n + es.length)
  formMap : fo.map = fi.map ∨ (n ≤ fo.map ∧ fo.map < n + es.length)
  formNe : fo.node ≠ fo.map
  formFree : fo.node ∉ es.flatMap ENode.argRefs ∧ fo.map ∉ es.flatMap ENode.argRefs

namespace StepRefs

theorem refs_lt {es : List ENode} {n : ℕ} {fi fo : BVForm} (h : StepRefs es n fi fo) :
    ∀ c ∈ es.flatMap ENode.refs, c < n + es.length := by
  intro c hc
  obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have := h.back j hj c hc
  omega

theorem argRefs_lt {es : List ENode} {n : ℕ} {fi fo : BVForm} (h : StepRefs es n fi fo) :
    ∀ c ∈ es.flatMap ENode.argRefs, c < n + es.length := by
  intro c hc
  obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
  exact h.refs_lt c (List.mem_flatMap.mpr ⟨e, he, argRefs_sub e c hc⟩)

theorem mapRefs_lt {es : List ENode} {n : ℕ} {fi fo : BVForm} (h : StepRefs es n fi fo) :
    ∀ c ∈ es.flatMap ENode.mapRefs, c < n + es.length := by
  intro c hc
  obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
  exact h.refs_lt c (List.mem_flatMap.mpr ⟨e, he, mapRefs_sub e c hc⟩)

theorem out_lt {es : List ENode} {n : ℕ} {fi fo : BVForm} (h : StepRefs es n fi fo) (hn : fi.node < n)
    (hm : fi.map < n) : fo.node < n + es.length ∧ fo.map < n + es.length := by
  refine ⟨?_, ?_⟩
  · rcases h.formNode with e | e
    · omega
    · exact e.2
  · rcases h.formMap with e | e
    · omega
    · exact e.2

/-- **No nodes.** -/
theorem nil (n : ℕ) {f : BVForm} (hf : f.node ≠ f.map) : StepRefs [] n f f :=
  ⟨fun j hj => absurd hj (by simp), by simp, by simp, by simp, by simp, .inl rfl, .inl rfl, hf, by simp⟩

/-- **Two runs one after the other.** -/
theorem comp {es₁ es₂ : List ENode} {n : ℕ} {fi f₁ f₂ : BVForm} (h₁ : StepRefs es₁ n fi f₁)
    (h₂ : StepRefs es₂ (n + es₁.length) f₁ f₂) : StepRefs (es₁ ++ es₂) n fi f₂ := by
  have a₁ := h₁.argRefs_lt
  have m₁ := h₁.mapRefs_lt
  refine ⟨fun j hj c hc => ?_, ?_, ?_, fun c hc hcn => ?_, fun c hc => ?_, ?_, ?_, h₂.formNe, ?_, ?_⟩
  · by_cases hj₁ : j < es₁.length
    · rw [List.getElem_append_left hj₁] at hc
      exact h₁.back j hj₁ c hc
    · rw [List.getElem_append_right (by omega)] at hc
      have := h₂.back (j - es₁.length) (by simp at hj; omega) c hc
      omega
  · rw [List.flatMap_append, List.nodup_append]
    refine ⟨h₁.argNodup, h₂.argNodup, fun x hx y hy hxy => ?_⟩
    subst hxy
    have hx' := a₁ x hx
    have hy' := List.mem_flatMap.mpr (let ⟨e, he, hc⟩ := List.mem_flatMap.mp hy; ⟨e, he, argRefs_sub e x hc⟩)
    rcases h₂.old x hy' hx' with e | e
    · exact h₁.formFree.1 (e ▸ hx)
    · exact h₁.formFree.2 (e ▸ hx)
  · rw [List.flatMap_append, List.nodup_append]
    refine ⟨h₁.mapNodup, h₂.mapNodup, fun x hx y hy hxy => ?_⟩
    subst hxy
    have := m₁ x hx
    have := h₂.mapNew x hy
    omega
  · rw [List.flatMap_append] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h₁.old c hc hcn
    · rcases h₂.old c hc (by omega) with e | e
      · rcases h₁.formNode with e' | e'
        · exact .inl (e.trans e')
        · omega
      · rcases h₁.formMap with e' | e'
        · exact .inr (e.trans e')
        · omega
  · rw [List.flatMap_append] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h₁.mapNew c hc
    · have := h₂.mapNew c hc; omega
  · rcases h₂.formNode with e | e
    · rcases h₁.formNode with e' | e'
      · exact .inl (e.trans e')
      · right; rw [e]; simp; omega
    · right; simp; omega
  · rcases h₂.formMap with e | e
    · rcases h₁.formMap with e' | e'
      · exact .inl (e.trans e')
      · right; rw [e]; simp; omega
    · right; simp; omega
  · rw [List.flatMap_append]
    intro hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases h₂.formNode with e | e
      · exact h₁.formFree.1 (e ▸ hc)
      · have := a₁ _ hc; omega
    · exact h₂.formFree.1 hc
  · rw [List.flatMap_append]
    intro hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases h₂.formMap with e | e
      · exact h₁.formFree.2 (e ▸ hc)
      · have := a₁ _ hc; omega
    · exact h₂.formFree.2 hc

end StepRefs

section Runs

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The references of a rotation.** -/
theorem rotateNodes_stepRefs (ops : KitFormOps K Kt letters bank Gen) (s : Record) (fm : BVForm) (p k : ℕ)
    (hn : fm.node < s.exprs.length) (hm : fm.map < s.exprs.length) (hne : fm.node ≠ fm.map) :
    StepRefs (rotateNodes ops s fm p k) s.exprs.length fm (rotateForm ops s fm p) := by
  have eR := rotSideNode_refs (ops := ops) true (s.program.word p) p fm.right
  have eL := rotSideNode_refs (ops := ops) false (s.program.word p) p fm.left
  have aR : (rotSideNode ops true (s.program.word p) p fm.right).argRefs = [] := by
    cases h : fm.right <;> rfl
  have aL : (rotSideNode ops false (s.program.word p) p fm.left).argRefs = [] := by
    cases h : fm.left <;> rfl
  have mR : (rotSideNode ops true (s.program.word p) p fm.right).mapRefs = [] := by
    cases h : fm.right <;> rfl
  have mL : (rotSideNode ops false (s.program.word p) p fm.left).mapRefs = [] := by
    cases h : fm.left <;> rfl
  have hr : (rotateNodes ops s fm p k).flatMap ENode.refs =
      [s.exprs.length, s.exprs.length + 1, fm.map, s.exprs.length + 2, fm.node] := by
    simp only [rotateNodes, List.flatMap_cons, List.flatMap_nil]
    rw [eR, eL]; rfl
  have ha : (rotateNodes ops s fm p k).flatMap ENode.argRefs =
      [s.exprs.length, s.exprs.length + 1, fm.map, s.exprs.length + 2, fm.node] := by
    simp only [rotateNodes, List.flatMap_cons, List.flatMap_nil]
    rw [aR, aL]; rfl
  have hmr : (rotateNodes ops s fm p k).flatMap ENode.mapRefs = [] := by
    simp only [rotateNodes, List.flatMap_cons, List.flatMap_nil]
    rw [mR, mL]; rfl
  have hl : (rotateNodes ops s fm p k).length = 5 := rfl
  refine ⟨fun j hj c hc => ?_, ?_, by rw [hmr]; exact List.nodup_nil, fun c hc hcn => ?_, fun c hc => ?_,
    .inr ⟨by simp [rotateForm], by simp [rotateForm, hl]⟩, .inr ⟨by simp [rotateForm], by simp [rotateForm, hl]⟩,
    by simp [rotateForm], ?_⟩
  · rw [hl] at hj
    interval_cases j
    · simp [rotateNodes, eR] at hc
    · simp [rotateNodes, eL] at hc
    · simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      omega
    · simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      omega
    · simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      omega
  · rw [ha]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, hne.symm⟩,
      by omega, not_false⟩
  · rw [hr] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    omega
  · rw [hmr] at hc; simp at hc
  · rw [ha]
    simp only [rotateForm, List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- **The references of the emitted vector.** -/
theorem emitNodes_stepRefs (ops : KitFormOps K Kt letters bank Gen) (side : Bool) (ci n pM pD pA : ℕ)
    (o : Option ℕ) (f : BVForm) (hm : f.map < n) :
    StepRefs (emitNodes ops side ci n f.map pM pD pA o) n f (emitForm side n o) := by
  cases o <;> cases side
  all_goals
    refine ⟨fun j hj c hc => ?_, ?_, ?_, fun c hc hcn => ?_, fun c hc => ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | (simp only [emitNodes, Bool.false_eq_true, ite_false, ite_true, List.length_cons, List.length_nil] at hj
       interval_cases j <;>
        simp only [emitNodes, Bool.false_eq_true, ite_false, ite_true, List.getElem_cons_succ,
          List.getElem_cons_zero, ENode.refs, List.mem_cons, List.not_mem_nil, or_false] at hc <;> omega)
    | (simp only [emitNodes, emitForm, Bool.false_eq_true, ite_false, ite_true, List.flatMap_cons,
          List.flatMap_nil, ENode.argRefs, ENode.refs, ENode.mapRefs, List.nil_append, List.append_nil,
          List.cons_append, List.mem_cons, List.not_mem_nil, or_false, List.nodup_cons, List.nodup_nil, not_or,
          List.length_cons, List.length_nil, not_false_eq_true, and_true] at * <;> omega)

/-- **The references of a rotation step.** -/
theorem wlpRotStep_stepRefs (ops : KitFormOps K Kt letters bank Gen) (s : Record) (fm : BVForm)
    (l : List (ℕ × Bool)) (hn : fm.node < s.exprs.length) (hm : fm.map < s.exprs.length) (hne : fm.node ≠ fm.map) :
    ∃ es, (wlpRotStep ops s fm l).1.exprs = s.exprs ++ es ∧ StepRefs es s.exprs.length fm (wlpRotStep ops s fm l).2 := by
  cases l with
  | nil => exact ⟨[], by simp [wlpRotStep], StepRefs.nil _ hne⟩
  | cons x l =>
    refine ⟨rotateNodes ops { s with program := (wlpDualNode s.program (x :: l)).2 } fm
      (wlpDualNode s.program (x :: l)).1 (itemsString s.program (x :: l)).length, ?_, ?_⟩
    · show (Record.pushExprs _ _).exprs = _
      rw [Record.pushExprs_exprs]
    · exact rotateNodes_stepRefs ops { s with program := (wlpDualNode s.program (x :: l)).2 } fm _ _ hn hm hne

/-- **The references of the emission step.** -/
theorem emitStep_stepRefs (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (side : Bool) (s : Record)
    (f : BVForm) (hm : f.map < s.exprs.length) (hne : f.node ≠ f.map) :
    ∃ es, (emitStep ops cT side s f).1.exprs = s.exprs ++ es ∧
      StepRefs es s.exprs.length f (emitStep ops cT side s f).2 := by
  cases hw : f.sideWire side with
  | none =>
    unfold emitStep; rw [hw]
    exact ⟨[], by simp, StepRefs.nil _ hne⟩
  | some m =>
    rw [emitStep_unfold ops cT side s f hw]
    exact ⟨_, Record.pushExprs_exprs _ _, emitNodes_stepRefs ops side _ _ _ _ _ _ f hm⟩

/-- **The references of the run of the emission.** -/
theorem leafRun_stepRefs (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (r : Record) (d : ℕ)
    (hn : (r.bigonForm d).node < r.exprs.length) (hm : (r.bigonForm d).map < r.exprs.length)
    (hne : (r.bigonForm d).node ≠ (r.bigonForm d).map) :
    ∃ es, (r.leafRun ops cT d).1.exprs = r.exprs ++ es ∧
      StepRefs es r.exprs.length (r.bigonForm d) (r.leafRun ops cT d).2 := by
  obtain ⟨e₁, q₁, h₁⟩ := wlpRotStep_stepRefs ops r (r.bigonForm d) ((r.bigonPre d).map r.wlpItemPair) hn hm hne
  have q₁' : (r.leafAligned ops d).1.exprs = r.exprs ++ e₁ := q₁
  have h₁' : StepRefs e₁ r.exprs.length (r.bigonForm d) (r.leafAligned ops d).2 := h₁
  obtain ⟨o₁, o₂⟩ := h₁'.out_lt hn hm
  have l₁ : (r.leafAligned ops d).1.exprs.length = r.exprs.length + e₁.length := by rw [q₁']; simp
  obtain ⟨e₂, q₂, h₂⟩ := emitStep_stepRefs ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2
    (by rw [l₁]; exact o₂) h₁'.formNe
  rw [l₁] at h₂
  obtain ⟨p₁, p₂⟩ := h₂.out_lt (by omega) (by omega)
  have l₂ : (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1.exprs.length =
      r.exprs.length + e₁.length + e₂.length := by rw [q₂, List.length_append, l₁]
  obtain ⟨e₃, q₃, h₃⟩ := wlpRotStep_stepRefs ops
    (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1
    (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).2
    (r.emitMoved d (r.hubSide d) ((r.leafAligned ops d).2.sideWire (r.hubSide d))
      ((r.leafAligned ops d).1.program.length + 1)) (by rw [l₂]; exact p₁) (by rw [l₂]; exact p₂) h₂.formNe
  rw [l₂] at h₃
  refine ⟨e₁ ++ e₂ ++ e₃, ?_, ?_⟩
  · show (wlpRotStep ops _ _ _).1.exprs = _
    rw [q₃, q₂, q₁', List.append_assoc, List.append_assoc, List.append_assoc]
  · have h₁₂ := h₁'.comp h₂
    have h₃' : StepRefs e₃ (r.exprs.length + (e₁ ++ e₂).length)
        (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).2 (r.leafRun ops cT d).2 := by
      rw [List.length_append, ← Nat.add_assoc]; exact h₃
    exact h₁₂.comp h₃'

/-- **The emission has the references the move asks for** (`LeafRefsLaw`). -/
theorem leafEmission_refs (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (r : Record)
    (d : ℕ) (hn : (r.bigonForm d).node < r.exprs.length) (hm : (r.bigonForm d).map < r.exprs.length)
    (hne : (r.bigonForm d).node ≠ (r.bigonForm d).map) : LeafRefsLaw (leafEmission ops cT dT) r d := by
  obtain ⟨es, hes, h⟩ := leafRun_stepRefs ops cT r d hn hm hne
  have hx : (leafEmission ops cT dT).exprs r d = es := by
    show (r.leafRun ops cT d).1.exprs.drop r.exprs.length = es
    rw [hes, List.drop_left]
  have hf : r.wlpFE (leafEmission ops cT dT) d = (r.leafRun ops cT d).2 := rfl
  have hb : r.wlpFB d = r.bigonForm d := rfl
  rw [← hx] at h
  refine ⟨h.back, h.argNodup, h.mapNodup, ?_, h.mapNew, ?_, ?_, ?_, ?_⟩
  · rw [hb]; exact h.old
  · rw [hb, hf]; exact h.formNode
  · rw [hb, hf]; exact h.formMap
  · rw [hf]; exact h.formNe
  · rw [hf]; exact h.formFree

/-! ## The arity -/

theorem rotateNodes_arity (ops : KitFormOps K Kt letters bank Gen) (s : Record) (fm : BVForm) (p k : ℕ)
    (ws : WordProgram) : ArityAt K ws (rotateNodes ops s fm p k) := by
  intro e he
  simp only [rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · cases fm.right <;> trivial
  · cases fm.left <;> trivial
  · trivial
  · trivial
  · trivial

theorem emitNodes_arity (ops : KitFormOps K Kt letters bank Gen) (side : Bool) (ci n j pM pD pA : ℕ)
    (o : Option ℕ) (ws : WordProgram) (hA : ∀ a, o = some a → (ws.word pA).length = 1) :
    ArityAt K ws (emitNodes ops side ci n j pM pD pA o) := by
  intro e he
  cases o with
  | none =>
    cases side <;> simp only [emitNodes, Bool.false_eq_true, ite_false, ite_true, List.mem_cons,
      List.not_mem_nil, or_false] at he <;> rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [legWord]
  | some a =>
    have h1 := hA a rfl
    have h2 := ops.arity_pos
    have h6 := ops.arity_six
    cases side <;> simp only [emitNodes, Bool.false_eq_true, ite_false, ite_true, List.mem_cons,
      List.not_mem_nil, or_false] at he <;> rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [legWord, h1, h2] <;> omega

/-- **The fixed tensors of the emission stand at the arity of the kit.** -/
theorem leafEmission_arity (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (r : Record)
    (d : ℕ) : ArityAt K (r.program ++ (leafEmission ops cT dT).prog r d) ((leafEmission ops cT dT).exprs r d) := by
  set s₁ := (r.leafAligned ops d).1 with hs₁
  set f₁ := (r.leafAligned ops d).2 with hf₁
  set x₂ := emitStep ops cT (r.hubSide d) s₁ f₁ with hx₂
  set l₃ := r.emitMoved d (r.hubSide d) (f₁.sideWire (r.hubSide d)) (s₁.program.length + 1)
  have hrun : r.leafRun ops cT d = wlpRotStep ops x₂.1 x₂.2 l₃ := rfl
  obtain ⟨⟨m₁, p₁, -⟩, ⟨e₁, q₁, -, -⟩⟩ := wlpRotStep_grow ops r (r.bigonForm d) ((r.bigonPre d).map r.wlpItemPair)
  obtain ⟨⟨m₃, p₃, -⟩, ⟨e₃, q₃, -, -⟩⟩ := wlpRotStep_grow ops x₂.1 x₂.2 l₃
  have p₁' : s₁.program = r.program ++ m₁ := p₁
  have q₁' : s₁.exprs = r.exprs ++ e₁ := q₁
  -- the three runs
  have A₁ : ∀ ws, ArityAt K ws e₁ := by
    intro ws
    rcases hl : (r.bigonPre d).map r.wlpItemPair with _ | ⟨y, l⟩
    · have : e₁ = [] := by
        have h := q₁; rw [hl] at h
        simpa [wlpRotStep] using h
      rw [this]; intro e he; simp at he
    · have h := q₁; rw [hl] at h
      have e : e₁ = rotateNodes ops { r with program := (wlpDualNode r.program (y :: l)).2 } (r.bigonForm d)
          (wlpDualNode r.program (y :: l)).1 (itemsString r.program (y :: l)).length := by
        have h' : r.exprs ++ rotateNodes ops { r with program := (wlpDualNode r.program (y :: l)).2 } (r.bigonForm d)
            (wlpDualNode r.program (y :: l)).1 (itemsString r.program (y :: l)).length = r.exprs ++ e₁ := by
          rw [← h]; show _ = (Record.pushExprs _ _).exprs; rw [Record.pushExprs_exprs]
        exact (List.append_cancel_left h').symm
      rw [e]; exact rotateNodes_arity ops _ _ _ _ ws
  have A₃ : ∀ ws, ArityAt K ws e₃ := by
    intro ws
    rcases hl : l₃ with _ | ⟨y, l⟩
    · have : e₃ = [] := by
        have h := q₃; rw [hl] at h
        simpa [wlpRotStep] using h
      rw [this]; intro e he; simp at he
    · have h := q₃; rw [hl] at h
      have e : e₃ = rotateNodes ops { x₂.1 with program := (wlpDualNode x₂.1.program (y :: l)).2 } x₂.2
          (wlpDualNode x₂.1.program (y :: l)).1 (itemsString x₂.1.program (y :: l)).length := by
        have h' : x₂.1.exprs ++ rotateNodes ops { x₂.1 with program := (wlpDualNode x₂.1.program (y :: l)).2 } x₂.2
            (wlpDualNode x₂.1.program (y :: l)).1 (itemsString x₂.1.program (y :: l)).length = x₂.1.exprs ++ e₃ := by
          rw [← h]; show _ = (Record.pushExprs _ _).exprs; rw [Record.pushExprs_exprs]
        exact (List.append_cancel_left h').symm
      rw [e]; exact rotateNodes_arity ops _ _ _ _ ws
  -- the emission
  obtain ⟨e₂, q₂, A₂⟩ : ∃ e₂, x₂.1.exprs = s₁.exprs ++ e₂ ∧ ArityAt K (x₂.1.program ++ m₃) e₂ := by
    cases hw : f₁.sideWire (r.hubSide d) with
    | none =>
      refine ⟨[], ?_, fun e he => by simp at he⟩
      show (emitStep ops cT (r.hubSide d) s₁ f₁).1.exprs = _
      unfold emitStep; rw [hw]; simp
    | some m =>
      have hx : x₂ = ((s₁.vacPushWords (emitWords K s₁.program.length m (f₁.sideWire !(r.hubSide d)))).pushExprs
          (emitNodes ops (r.hubSide d) (cT m) s₁.exprs.length f₁.map s₁.program.length (s₁.program.length + 1)
            (s₁.program.length + 2) (f₁.sideWire !(r.hubSide d))),
          emitForm (r.hubSide d) s₁.exprs.length (f₁.sideWire !(r.hubSide d))) := emitStep_unfold ops cT _ s₁ f₁ hw
      refine ⟨_, by rw [hx]; exact Record.pushExprs_exprs _ _, emitNodes_arity ops _ _ _ _ _ _ _ _ _ ?_⟩
      intro a ha
      have hlt : s₁.program.length + 2 < x₂.1.program.length := by
        rw [hx, Record.pushExprs_program]
        show _ < (s₁.program ++ _).length
        rw [List.length_append, emitWords_length, ha]; simp
      rw [WordProgram.word_append _ _ hlt, hx, Record.pushExprs_program]
      show ((s₁.program ++ emitWords K s₁.program.length m _).word _).length = 1
      rw [ha, emitWords_word₂]; rfl
  -- assembly
  obtain ⟨⟨m₂, p₂⟩, -⟩ : s₁.Extends x₂.1 := by
    obtain ⟨⟨mm, pp, -⟩, -⟩ := emitStep_grow ops cT (r.hubSide d) s₁ f₁
    exact ⟨⟨mm, pp⟩, ⟨e₂, q₂⟩⟩
  have hprog : r.program ++ (leafEmission ops cT dT).prog r d = x₂.1.program ++ m₃ := by
    show r.program ++ (r.leafRun ops cT d).1.program.drop r.program.length = _
    rw [hrun, p₃, p₂, p₁', List.append_assoc, List.append_assoc, List.drop_left]
  have hexprs : (leafEmission ops cT dT).exprs r d = e₁ ++ e₂ ++ e₃ := by
    show (r.leafRun ops cT d).1.exprs.drop r.exprs.length = _
    rw [hrun, q₃, q₂, q₁', List.append_assoc, List.append_assoc, List.drop_left, List.append_assoc]
  rw [hprog, hexprs]
  exact ((A₁ _).append A₂).append (A₃ _)

/-! ## The words of the program -/

theorem emitForm_banks (side : Bool) (n : ℕ) (o : Option ℕ) (h : ∀ a, o = some a → bank (!side) a) :
    OptBank bank true (emitForm side n o).right ∧ OptBank bank false (emitForm side n o).left := by
  cases o with
  | none => exact ⟨fun y hy => (by cases hy), fun y hy => (by cases hy)⟩
  | some a =>
    have ha := h a rfl
    cases side
    · exact ⟨fun y hy => (by cases hy; exact ha), fun y hy => (by cases hy)⟩
    · exact ⟨fun y hy => (by cases hy), fun y hy => (by cases hy; exact ha)⟩

theorem sideWire_other_bank {f : BVForm} (hR : OptBank bank true f.right) (hL : OptBank bank false f.left)
    (side : Bool) : ∀ a, f.sideWire (!side) = some a → bank (!side) a := by
  intro a ha
  cases side
  · exact hR a ha
  · exact hL a ha

/-- **A rotation step writes words of listed letters**, refers backwards, and keeps the wires in their banks. -/
theorem wlpRotStep_progOn (ops : KitFormOps K Kt letters bank Gen) (s : Record) (fm : BVForm) (l : List (ℕ × Bool))
    (hB : Backward s.program) (hon : ProgAll (MagicBlocks.OnWord letters) s.program)
    (hl : ∀ x ∈ l, x.1 < s.program.length) (hR : OptBank bank true fm.right) (hL : OptBank bank false fm.left) :
    Backward (wlpRotStep ops s fm l).1.program ∧ ProgAll (MagicBlocks.OnWord letters) (wlpRotStep ops s fm l).1.program ∧
      OptBank bank true (wlpRotStep ops s fm l).2.right ∧ OptBank bank false (wlpRotStep ops s fm l).2.left := by
  cases l with
  | nil => exact ⟨hB, hon, hR, hL⟩
  | cons y l =>
    obtain ⟨hB', -, hp⟩ := wlpDualNode_spec hB (y :: l) (by simp) hl
    have hl' : ∀ x ∈ wlpDualPairs (y :: l), x.1 < s.program.length := fun x hx => by
      simp only [wlpDualPairs, List.mem_map, List.mem_reverse] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact hl z hz
    have hon' : ProgAll (MagicBlocks.OnWord letters) (wlpDualNode s.program (y :: l)).2 :=
      progAll_onWord_pushAll hB hon _ hl'
    have hQ : MagicBlocks.OnWord letters ((wlpDualNode s.program (y :: l)).2.word (wlpDualNode s.program (y :: l)).1) :=
      hon' _ hp
    refine ⟨?_, ?_, optBank_rotWire ops hQ hR, optBank_rotWire ops hQ hL⟩
    · show Backward (Record.pushExprs _ _).program
      rw [Record.pushExprs_program]; exact hB'
    · show ProgAll _ (Record.pushExprs _ _).program
      rw [Record.pushExprs_program]; exact hon'

/-- **The words the emission writes into the program are words of listed letters.** -/
theorem leafEmission_progOn (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {r : Record} {d : ℕ} (hB : Backward r.program)
    (hon : ProgAll (MagicBlocks.OnWord letters) r.program)
    (hl₁ : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, x.1 < r.program.length)
    (hlU : ∀ x ∈ r.leafUPairs d, x.1 < r.program.length)
    (hR : OptBank bank true (r.bigonForm d).right) (hL : OptBank bank false (r.bigonForm d).left) :
    ∀ p, r.program.length ≤ p → p < (r.program ++ (leafEmission ops cT dT).prog r d).length →
      MagicBlocks.OnWord letters ((r.program ++ (leafEmission ops cT dT).prog r d).word p) := by
  obtain ⟨b₁, o₁, R₁, L₁⟩ := wlpRotStep_progOn ops r (r.bigonForm d) _ hB hon hl₁ hR hL
  set s₁ := (r.leafAligned ops d).1 with hs₁
  set f₁ := (r.leafAligned ops d).2 with hf₁
  have b₁' : Backward s₁.program := b₁
  have o₁' : ProgAll (MagicBlocks.OnWord letters) s₁.program := o₁
  have R₁' : OptBank bank true f₁.right := R₁
  have L₁' : OptBank bank false f₁.left := L₁
  obtain ⟨⟨m₁, p₁, -⟩, -⟩ := wlpRotStep_grow ops r (r.bigonForm d) ((r.bigonPre d).map r.wlpItemPair)
  have p₁' : s₁.program = r.program ++ m₁ := p₁
  set x₂ := emitStep ops cT (r.hubSide d) s₁ f₁ with hx₂
  -- the emission
  have E : Backward x₂.1.program ∧ ProgAll (MagicBlocks.OnWord letters) x₂.1.program ∧
      ∃ more, x₂.1.program = s₁.program ++ more := by
    cases hw : f₁.sideWire (r.hubSide d) with
    | none =>
      have : x₂ = (s₁, f₁) := by show emitStep ops cT (r.hubSide d) s₁ f₁ = _; unfold emitStep; rw [hw]
      rw [this]; exact ⟨b₁', o₁', [], by simp⟩
    | some m =>
      have hx : x₂.1.program = s₁.program ++ emitWords K s₁.program.length m (f₁.sideWire !(r.hubSide d)) := by
        show (emitStep ops cT (r.hubSide d) s₁ f₁).1.program = _
        rw [emitStep_unfold ops cT _ s₁ f₁ hw, Record.pushExprs_program]; rfl
      have hmB : ∃ sd, bank sd m := by
        cases hsd : r.hubSide d
        · rw [hsd] at hw; exact ⟨false, L₁' m hw⟩
        · rw [hsd] at hw; exact ⟨true, R₁' m hw⟩
      obtain ⟨sd, hmB⟩ := hmB
      have hoB : ∀ a, f₁.sideWire (!(r.hubSide d)) = some a → ∃ sd, bank sd a := fun a ha =>
        ⟨_, sideWire_other_bank R₁' L₁' _ a ha⟩
      refine ⟨by rw [hx]; exact backward_append b₁' (emitWords_refs K s₁.program m _), ?_, ⟨_, hx⟩⟩
      rw [hx]
      intro p hp
      by_cases hold : p < s₁.program.length
      · rw [WordProgram.word_append _ _ hold]; exact o₁' p hold
      · rw [List.length_append, emitWords_length] at hp
        have h1 : (f₁.sideWire (!(r.hubSide d))).toList.length ≤ 1 := by
          cases f₁.sideWire (!(r.hubSide d)) <;> simp
        have hMl : MagicBlocks.OnWord letters [K.wire m] := by
          intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact hbl sd m hmB
        rcases (by omega : p = s₁.program.length ∨ p = s₁.program.length + 1 ∨ p = s₁.program.length + 2) with
          rfl | rfl | rfl
        · rw [emitWords_word₀]; exact hMl
        · rw [emitWords_word₁]; exact onWord_dualWord hMl
        · cases ho : f₁.sideWire (!(r.hubSide d)) with
          | none => rw [ho] at hp; simp at hp
          | some a =>
            obtain ⟨sa, ha⟩ := hoB a ho
            rw [emitWords_word₂]
            intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact hbl sa a ha
  obtain ⟨b₂, o₂, m₂, p₂⟩ := E
  -- the last rotation
  set l₃ := r.emitMoved d (r.hubSide d) (f₁.sideWire (r.hubSide d)) (s₁.program.length + 1)
  have hl₃ : ∀ x ∈ l₃, x.1 < x₂.1.program.length := by
    intro x hx
    have hlen : s₁.program.length + 2 ≤ x₂.1.program.length ∨ l₃ = r.leafUPairs d := by
      cases hw : f₁.sideWire (r.hubSide d) with
      | none =>
        right; show r.emitMoved d _ _ _ = _; unfold Record.emitMoved; rw [hw]; simp
      | some m =>
        left
        have : x₂.1.program = s₁.program ++ emitWords K s₁.program.length m (f₁.sideWire !(r.hubSide d)) := by
          show (emitStep ops cT (r.hubSide d) s₁ f₁).1.program = _
          rw [emitStep_unfold ops cT _ s₁ f₁ hw, Record.pushExprs_program]; rfl
        rw [this, List.length_append, emitWords_length]; omega
    have hU : ∀ x ∈ r.leafUPairs d, x.1 < x₂.1.program.length := fun x hx => by
      have := hlU x hx; rw [p₂, p₁']; simp; omega
    rcases hlen with hlen | hlen
    · unfold l₃ Record.emitMoved at hx
      rcases List.mem_append.mp hx with hx | hx
      · split at hx
        · simp only [List.mem_singleton] at hx; subst hx; show s₁.program.length + 1 < _; omega
        · simp at hx
      · exact hU x hx
    · rw [hlen] at hx; exact hU x hx
  have xB : OptBank bank true x₂.2.right ∧ OptBank bank false x₂.2.left := by
    cases hw : f₁.sideWire (r.hubSide d) with
    | none =>
      have : x₂ = (s₁, f₁) := by show emitStep ops cT (r.hubSide d) s₁ f₁ = _; unfold emitStep; rw [hw]
      rw [this]; exact ⟨R₁', L₁'⟩
    | some m =>
      show OptBank bank true (emitStep ops cT (r.hubSide d) s₁ f₁).2.right ∧
        OptBank bank false (emitStep ops cT (r.hubSide d) s₁ f₁).2.left
      rw [emitStep_unfold ops cT _ s₁ f₁ hw]
      exact emitForm_banks _ _ _ (sideWire_other_bank R₁' L₁' _)
  obtain ⟨-, o₃, -, -⟩ := wlpRotStep_progOn ops x₂.1 x₂.2 l₃ b₂ o₂ hl₃ xB.1 xB.2
  have hprog : r.program ++ (leafEmission ops cT dT).prog r d = (wlpRotStep ops x₂.1 x₂.2 l₃).1.program := by
    obtain ⟨⟨m₃, p₃, -⟩, -⟩ := wlpRotStep_grow ops x₂.1 x₂.2 l₃
    show r.program ++ (r.leafRun ops cT d).1.program.drop r.program.length = _
    show r.program ++ (wlpRotStep ops x₂.1 x₂.2 l₃).1.program.drop r.program.length = _
    rw [p₃, p₂, p₁', List.append_assoc, List.append_assoc, List.drop_left]
  intro p _ hp
  rw [hprog] at hp ⊢
  exact o₃ p hp

end Runs

end SymPlGH.Paper.Section14Record
