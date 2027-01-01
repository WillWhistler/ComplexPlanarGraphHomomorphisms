module

public import SymPlGH.Paper.Section14RecordMoveWLPRunInvContents
public import SymPlGH.Paper.Section14RecordMoveWLPMembers
public import SymPlGH.Paper.Section14RecordEntranceFormsSoundRefs

/-!
# The references of the nodes written for the face beyond (proof of Lemma 14.23)

The content of the face beyond after the move at an unshaded doubled leaf is written in steps (`wlpContent`): a
rotation (`wlpRotStep`, the nodes `rotateNodes`), a juxtaposition (`wlpJuxtStep`, the gathering map and
`juxtNodes`), a closing (`wlpCloseStep`) and a rotation. Each step refers to the node and the map of the form it acts
on, each once, and to nodes it writes itself; the node and the map of the new form are referred to by no node
(`Record.FreeForm`). So the expressions keep referring to earlier nodes, each node at most once, and a node that no
node referred to and that the step does not act on stays free (`wlpRotStep_free`, `wlpJuxtStep_free`,
`wlpCloseStep_free`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The references of all nodes of a record. -/
abbrev Record.allRefs (s : Record) : List ℕ := s.exprs.flatMap ENode.refs

/-- The argument references of all nodes of a record. -/
abbrev Record.allArgRefs (s : Record) : List ℕ := s.exprs.flatMap ENode.argRefs

/-- **A form whose node and map are free**: nodes of the expressions, distinct, referred to by no node as an
argument. -/
def Record.FreeForm (s : Record) (f : BVForm) : Prop :=
  f.node < s.exprs.length ∧ f.map < s.exprs.length ∧ f.node ≠ f.map ∧ f.node ∉ s.allArgRefs ∧
    f.map ∉ s.allArgRefs

/-- The references and the free nodes of a record after nodes are pushed. -/
structure PushOK (s : Record) (es : List ENode) (used : List ℕ) : Prop where
  noApply : ∀ e ∈ es, e.argRefs = e.refs ∧ e.mapRefs = []
  refs : es.flatMap ENode.refs = used
  nodup : used.Nodup
  fresh : ∀ c ∈ used, c ∉ s.allArgRefs
  backward : ∀ j (hj : j < es.length), ∀ c ∈ (es[j]).refs, c < s.exprs.length + j

theorem argRefs_sub (e : ENode) : ∀ c ∈ e.argRefs, c ∈ e.refs := by
  intro c hc
  cases e <;> simp_all [ENode.argRefs, ENode.refs]

theorem PushOK.argRefs_eq {s : Record} {es : List ENode} {used : List ℕ} (h : PushOK s es used) :
    es.flatMap ENode.argRefs = used := by
  rw [← h.refs]; exact List.flatMap_congr fun e he => (h.noApply e he).1

theorem PushOK.linear {s : Record} {es : List ENode} {used : List ℕ} (h : PushOK s es used)
    (hL : s.ExprsLinear) : (s.pushExprs es).ExprsLinear := by
  refine exprsLinear_extend (Record.pushExprs_exprs s es) hL (by rw [h.argRefs_eq]; exact h.nodup) ?_ ?_
  · rw [h.argRefs_eq]; exact h.fresh
  · rw [List.flatMap_eq_nil_iff]; exact fun e he => (h.noApply e he).2

theorem PushOK.backward' {s : Record} {es : List ENode} {used : List ℕ} (h : PushOK s es used)
    (hB : s.ExprsBackward) : (s.pushExprs es).ExprsBackward := by
  intro i hi c hc
  have he := Record.pushExprs_exprs s es
  by_cases hold : i < s.exprs.length
  · have : (s.pushExprs es).exprs[i]'hi = s.exprs[i] := by simp [he, List.getElem_append_left hold]
    rw [this] at hc
    exact hB i hold c hc
  · have hi' : i - s.exprs.length < es.length := by rw [he, List.length_append] at hi; omega
    have : (s.pushExprs es).exprs[i]'hi = es[i - s.exprs.length] := by
      simp [he, List.getElem_append_right (by omega : s.exprs.length ≤ i)]
    rw [this] at hc
    have := h.backward _ hi' c hc
    omega

theorem PushOK.allArgRefs {s : Record} {es : List ENode} {used : List ℕ} (h : PushOK s es used) :
    (s.pushExprs es).allArgRefs = s.allArgRefs ++ used := by
  unfold Record.allArgRefs; rw [Record.pushExprs_exprs, List.flatMap_append, h.argRefs_eq]

theorem PushOK.allRefs {s : Record} {es : List ENode} {used : List ℕ} (h : PushOK s es used) :
    (s.pushExprs es).allRefs = s.allRefs ++ used := by
  unfold Record.allRefs; rw [Record.pushExprs_exprs, List.flatMap_append, h.refs]

/-- A node free before the push and not used by it stays free. -/
theorem PushOK.freeArg {s : Record} {es : List ENode} {used : List ℕ} (h : PushOK s es used) {c : ℕ}
    (hc : c ∉ s.allArgRefs) (hu : c ∉ used) : c ∉ (s.pushExprs es).allArgRefs := by
  rw [h.allArgRefs, List.mem_append]; tauto

theorem PushOK.free {s : Record} {es : List ENode} {used : List ℕ} (h : PushOK s es used) {c : ℕ}
    (hc : c ∉ s.allRefs) (hu : c ∉ used) : c ∉ (s.pushExprs es).allRefs := by
  rw [h.allRefs, List.mem_append]; tauto

theorem allRefs_lt {s : Record} (hB : s.ExprsBackward) {c : ℕ} (hc : c ∈ s.allRefs) : c < s.exprs.length := by
  obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact lt_trans (hB i hi c hc) hi

theorem allArgRefs_lt {s : Record} (hB : s.ExprsBackward) {c : ℕ} (hc : c ∈ s.allArgRefs) :
    c < s.exprs.length := by
  obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
  exact allRefs_lt hB (List.mem_flatMap.mpr ⟨e, he, argRefs_sub e c hc⟩)

theorem allRefs_program (s : Record) (ws : WordProgram) : ({ s with program := ws } : Record).allRefs = s.allRefs := rfl

section Steps

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The rotation of a free form** refers to its node and map once each and to its own nodes. -/
theorem rotateNodes_ok {s : Record} (hB : s.ExprsBackward) {fm : BVForm} (hf : s.FreeForm fm) (p k : ℕ) :
    PushOK s (rotateNodes ops s fm p k)
      [s.exprs.length, s.exprs.length + 1, fm.map, s.exprs.length + 2, fm.node] := by
  obtain ⟨hn, hm, hnm, hfn, hfm⟩ := hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · cases fm.right <;> exact ⟨rfl, rfl⟩
    · cases fm.left <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · unfold rotateNodes
    rw [List.flatMap_cons, List.flatMap_cons, rotSideNode_refs, rotSideNode_refs]
    rfl
  · have nm : ∀ (a : ℕ) (l : List ℕ), a ∉ l → (a :: l).Nodup → (a :: l).Nodup := fun _ _ _ h => h
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_,
      List.nodup_singleton _⟩⟩⟩⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;>
      omega
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact fun h => by have := allArgRefs_lt hB h; omega
    · exact fun h => by have := allArgRefs_lt hB h; omega
    · exact hfm
    · exact fun h => by have := allArgRefs_lt hB h; omega
    · exact hfn
  · intro j hj c hc
    simp only [rotateNodes, List.length_cons, List.length_nil] at hj
    match j, hj with
    | 0, _ => simp [rotateNodes, rotSideNode_refs] at hc
    | 1, _ => simp [rotateNodes, rotSideNode_refs] at hc
    | 2, _ =>
      simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      omega
    | 3, _ =>
      simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.mem_singleton] at hc
      omega
    | 4, _ =>
      simp only [rotateNodes, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.mem_singleton] at hc
      omega

/-- **The juxtaposition of two free forms** refers to their nodes and maps once each and to its own nodes. -/
theorem juxtNodes_ok {s : Record} (hB : s.ExprsBackward) {f₁ f₂ : BVForm} (h₁ : s.FreeForm f₁)
    (h₂ : s.FreeForm f₂) (d₁ : f₁.node ≠ f₂.node) (d₂ : f₁.node ≠ f₂.map) (d₃ : f₁.map ≠ f₂.node)
    (d₄ : f₁.map ≠ f₂.map) (t : ℕ) (src tgt : List ℕ) (ci : ℕ) :
    PushOK s ([.fixedMap t src tgt] ++ juxtNodes (s.exprs.length + 1) f₁ f₂ s.exprs.length ci)
      [f₁.map, f₂.map, s.exprs.length, s.exprs.length + 1, s.exprs.length + 2, f₁.node, f₂.node] := by
  obtain ⟨hn₁, hm₁, hnm₁, hfn₁, hfm₁⟩ := h₁
  obtain ⟨hn₂, hm₂, hnm₂, hfn₂, hfm₂⟩ := h₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [juxtNodes, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · rfl
  · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_,
      List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩⟩⟩⟩⟩⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hfm₁
    · exact hfm₂
    · exact fun h => by have := allArgRefs_lt hB h; omega
    · exact fun h => by have := allArgRefs_lt hB h; omega
    · exact fun h => by have := allArgRefs_lt hB h; omega
    · exact hfn₁
    · exact hfn₂
  · intro j hj c hc
    simp only [juxtNodes, List.singleton_append, List.length_cons, List.length_nil] at hj
    match j, hj with
    | 0, _ => simp [ENode.refs] at hc
    | 1, _ =>
      simp only [juxtNodes, List.singleton_append, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs,
        List.mem_cons, List.not_mem_nil, or_false] at hc
      omega
    | 2, _ =>
      simp only [juxtNodes, List.singleton_append, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs,
        List.mem_cons, List.not_mem_nil, or_false] at hc
      omega
    | 3, _ =>
      simp only [juxtNodes, List.singleton_append, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs,
        List.mem_singleton] at hc
      omega
    | 4, _ =>
      simp only [juxtNodes, List.singleton_append, List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs,
        List.mem_cons, List.not_mem_nil, or_false] at hc
      omega

/-- **The closing of a free form** refers to its map and its node once each. -/
theorem closeNodes_ok {s : Record} {fm : BVForm} (hf : s.FreeForm fm) (pos p : ℕ) :
    PushOK s [.close fm.map pos p, .close fm.node pos p] [fm.map, fm.node] := by
  obtain ⟨hn, hm, hnm, hfn, hfm⟩ := hf
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    exact Ne.symm hnm
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hfm
    · exact hfn
  · intro j hj c hc
    match j, hj with
    | 0, _ => simp only [List.getElem_cons_zero, ENode.refs, List.mem_singleton] at hc; omega
    | 1, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero, ENode.refs, List.mem_singleton] at hc; omega

end Steps

/-! ## The steps of the content -/

section Content

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **What a step of the content keeps**: the expressions refer to earlier nodes, each at most once; the new form is
free; and a free node that the step does not act on stays free. -/
def StepFree (s : Record) (acted : List ℕ) (x : Record × BVForm) : Prop :=
  (s.ExprsLinear → x.1.ExprsLinear) ∧ (s.ExprsBackward → x.1.ExprsBackward) ∧ x.1.FreeForm x.2 ∧
    s.exprs.length ≤ x.1.exprs.length ∧
    (∀ c, c < s.exprs.length → c ∉ s.allRefs → c ∉ acted → c ∉ x.1.allRefs) ∧
    ∀ c, c < s.exprs.length → c ∉ s.allArgRefs → c ∉ acted → c ∉ x.1.allArgRefs

theorem wlpRotStep_free {s : Record} (hB : s.ExprsBackward) {fm : BVForm} (hf : s.FreeForm fm)
    (l : List (ℕ × Bool)) : StepFree s [fm.node, fm.map] (wlpRotStep ops s fm l) := by
  cases l with
  | nil => exact ⟨id, id, hf, le_refl _, fun c _ hcr _ => hcr, fun c _ hcr _ => hcr⟩
  | cons y l =>
    set l' := y :: l
    set s' : Record := { s with program := (wlpDualNode s.program l').2 }
    have hB' : s'.ExprsBackward := hB
    have hf' : s'.FreeForm fm := hf
    have hok := rotateNodes_ok ops hB' hf' (wlpDualNode s.program l').1 (itemsString s.program l').length
    have hx : wlpRotStep ops s fm l' = (s'.pushExprs (rotateNodes ops s' fm (wlpDualNode s.program l').1
        (itemsString s.program l').length), rotateForm ops s' fm (wlpDualNode s.program l').1) := rfl
    have hlen : s'.exprs.length = s.exprs.length := rfl
    have hexl := Record.pushExprs_exprs s' (rotateNodes ops s' fm (wlpDualNode s.program l').1
        (itemsString s.program l').length)
    have hn := hf.1
    have hm := hf.2.1
    rw [hx]
    refine ⟨fun hL => hok.linear hL, fun _ => hok.backward' hB', ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · show s'.exprs.length + 4 < _; rw [hexl]; simp [rotateNodes]
      · show s'.exprs.length + 3 < _; rw [hexl]; simp [rotateNodes]
      · show s'.exprs.length + 4 ≠ s'.exprs.length + 3; omega
      · show s'.exprs.length + 4 ∉ _
        rw [hok.allArgRefs, List.mem_append]
        rintro (h | h)
        · have := allArgRefs_lt hB' h; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
      · show s'.exprs.length + 3 ∉ _
        rw [hok.allArgRefs, List.mem_append]
        rintro (h | h)
        · have := allArgRefs_lt hB' h; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
    · rw [hexl, List.length_append]; exact Nat.le_add_right _ _
    · intro c hc hcr hca
      refine hok.free hcr ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hca ⊢
      omega
    · intro c hc hcr hca
      refine hok.freeArg hcr ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hca ⊢
      omega

theorem wlpJuxtStep_free {s : Record} (hB : s.ExprsBackward) {f₁ f₂ : BVForm} (h₁ : s.FreeForm f₁)
    (h₂ : s.FreeForm f₂) (d₁ : f₁.node ≠ f₂.node) (d₂ : f₁.node ≠ f₂.map) (d₃ : f₁.map ≠ f₂.node)
    (d₄ : f₁.map ≠ f₂.map) : StepFree s [f₁.node, f₁.map, f₂.node, f₂.map] (wlpJuxtStep ops s f₁ f₂) := by
  set R := ops.gatherR f₁.right f₁.left f₂.right f₂.left
  set L := ops.gatherL f₁.right f₁.left f₂.right f₂.left
  set src := wlpOptWires R L
  set tgt := wlpOptWires f₁.right f₁.left ++ wlpOptWires f₂.right f₂.left
  set s' : Record := { s with program := s.program ++ wlpWireNodes K (src ++ tgt) }
  have hB' : s'.ExprsBackward := hB
  have hok := juxtNodes_ok (s := s') hB' h₁ h₂ d₁ d₂ d₃ d₄ (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
    ((List.range src.length).map (s.program.length + ·))
    ((List.range tgt.length).map (s.program.length + src.length + ·))
    (ops.gatherConst f₁.right f₁.left f₂.right f₂.left)
  have hx : wlpJuxtStep ops s f₁ f₂ = (s'.pushExprs ([.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
      ((List.range src.length).map (s.program.length + ·))
      ((List.range tgt.length).map (s.program.length + src.length + ·))] ++
      juxtNodes (s.exprs.length + 1) f₁ f₂ s.exprs.length (ops.gatherConst f₁.right f₁.left f₂.right f₂.left)),
      ⟨s.exprs.length + 4, R, L, s.exprs.length + 3⟩) := rfl
  have hexl := Record.pushExprs_exprs s' ([.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
      ((List.range src.length).map (s.program.length + ·))
      ((List.range tgt.length).map (s.program.length + src.length + ·))] ++
      juxtNodes (s.exprs.length + 1) f₁ f₂ s.exprs.length (ops.gatherConst f₁.right f₁.left f₂.right f₂.left))
  have hlen : s'.exprs.length = s.exprs.length := rfl
  have := h₁.1; have := h₁.2.1; have := h₂.1; have := h₂.2.1
  rw [hx]
  refine ⟨fun hL => hok.linear hL, fun _ => hok.backward' hB', ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, by simp, ?_, ?_⟩
    · show s.exprs.length + 4 < _; rw [hexl]; simp [juxtNodes, hlen]
    · show s.exprs.length + 3 < _; rw [hexl]; simp [juxtNodes, hlen]
    · show s.exprs.length + 4 ∉ _
      rw [hok.allArgRefs, List.mem_append]
      rintro (h | h)
      · have := allArgRefs_lt hB' h; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
    · show s.exprs.length + 3 ∉ _
      rw [hok.allArgRefs, List.mem_append]
      rintro (h | h)
      · have := allArgRefs_lt hB' h; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  · rw [hexl, List.length_append]; exact Nat.le_add_right _ _
  · intro c hc hcr hca
    refine hok.free hcr ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hca ⊢
    omega
  · intro c hc hcr hca
    refine hok.freeArg hcr ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hca ⊢
    omega

theorem wlpCloseStep_free {s : Record} (hB : s.ExprsBackward) {fm : BVForm} (hf : s.FreeForm fm) (pos : ℕ)
    (U : Option (ℕ × ℕ × Bool)) : StepFree s [fm.node, fm.map] (wlpCloseStep s fm pos U) := by
  rcases U with _ | ⟨k, p, inv⟩
  · exact ⟨id, id, hf, le_refl _, fun c _ hcr _ => hcr, fun c _ hcr _ => hcr⟩
  · set s₀ : Record := if inv then s else { s with program := s.program ++ [.dual p] }
    have he₀ : s₀.exprs = s.exprs := by simp only [s₀]; split <;> rfl
    have hB₀ : s₀.ExprsBackward := by
      intro i hi c hc
      have hi' : i < s.exprs.length := by rw [← he₀]; exact hi
      have := hB i hi' c (by simpa [he₀] using hc)
      exact this
    have hr₀ : s₀.allRefs = s.allRefs := by unfold Record.allRefs; rw [he₀]
    have hra₀ : s₀.allArgRefs = s.allArgRefs := by unfold Record.allArgRefs; rw [he₀]
    have hf₀ : s₀.FreeForm fm := by
      obtain ⟨a, b, c, d, e⟩ := hf
      exact ⟨by rw [he₀]; exact a, by rw [he₀]; exact b, c, by rw [hra₀]; exact d, by rw [hra₀]; exact e⟩
    set p₀ := if inv then p else s.program.length
    have hok := closeNodes_ok (s := s₀) hf₀ pos p₀
    have hx : wlpCloseStep s fm pos (some (k, p, inv)) =
        (s₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀],
          ⟨s₀.exprs.length + 1, fm.right, fm.left, s₀.exprs.length⟩) := rfl
    have hexl := Record.pushExprs_exprs s₀ [.close fm.map pos p₀, .close fm.node pos p₀]
    have := hf.1; have := hf.2.1
    rw [hx]
    refine ⟨fun hL => hok.linear (by intro j; have := hL j; simpa [Record.ExprsLinear, he₀] using this),
      fun _ => hok.backward' hB₀, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, by simp, ?_, ?_⟩
      · show s₀.exprs.length + 1 < _; rw [hexl]; simp
      · show s₀.exprs.length < _; rw [hexl]; simp
      · show s₀.exprs.length + 1 ∉ _
        show _ ∉ (s₀.pushExprs _).allArgRefs
        rw [hok.allArgRefs, List.mem_append, he₀]
        rintro (h | h)
        · rw [hra₀] at h; have := allArgRefs_lt hB h; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
      · show s₀.exprs.length ∉ _
        show _ ∉ (s₀.pushExprs _).allArgRefs
        rw [hok.allArgRefs, List.mem_append, he₀]
        rintro (h | h)
        · rw [hra₀] at h; have := allArgRefs_lt hB h; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
    · rw [hexl, he₀]; simp
    · intro c hc hcr hca
      refine hok.free (by rw [hr₀]; exact hcr) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hca ⊢
      omega
    · intro c hc hcr hca
      refine hok.freeArg (by rw [hra₀]; exact hcr) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hca ⊢
      omega

theorem wlpRotStep_form (s : Record) (fm : BVForm) (l : List (ℕ × Bool)) :
    (wlpRotStep ops s fm l).2 = fm ∨
      (s.exprs.length ≤ (wlpRotStep ops s fm l).2.node ∧ s.exprs.length ≤ (wlpRotStep ops s fm l).2.map) := by
  cases l with
  | nil => exact Or.inl rfl
  | cons y l => exact Or.inr ⟨by simp [wlpRotStep, rotateForm], by simp [wlpRotStep, rotateForm]⟩

theorem wlpJuxtStep_form (s : Record) (f₁ f₂ : BVForm) :
    (wlpJuxtStep ops s f₁ f₂).2.node = s.exprs.length + 4 ∧ (wlpJuxtStep ops s f₁ f₂).2.map = s.exprs.length + 3 :=
  ⟨rfl, rfl⟩

theorem wlpCloseStep_form (s : Record) (fm : BVForm) (pos : ℕ) (U : Option (ℕ × ℕ × Bool)) :
    (wlpCloseStep s fm pos U).2 = fm ∨
      (s.exprs.length ≤ (wlpCloseStep s fm pos U).2.node ∧ s.exprs.length ≤ (wlpCloseStep s fm pos U).2.map) := by
  rcases U with _ | ⟨k, p, inv⟩
  · exact Or.inl rfl
  · right
    cases inv <;> exact ⟨by simp [wlpCloseStep], by simp [wlpCloseStep]⟩

theorem FreeForm.mono {s s' : Record} {f : BVForm} (hf : s.FreeForm f) (hle : s.exprs.length ≤ s'.exprs.length)
    (hn : f.node ∉ s'.allArgRefs) (hm : f.map ∉ s'.allArgRefs) : s'.FreeForm f :=
  ⟨by have := hf.1; omega, by have := hf.2.1; omega, hf.2.2.1, hn, hm⟩

/-- **Four steps: a rotation, a juxtaposition after a free form `fE`, a closing and a rotation**, on a record whose
expressions refer backwards: they refer to earlier nodes, each at most once; the new form is free; and a free node
other than the parts of the two forms acted on stays free. -/
theorem content_chain_free {s₀ : Record} (hB₀ : s₀.ExprsBackward) {fρ fE : BVForm} (hρF : s₀.FreeForm fρ)
    (hEF : s₀.FreeForm fE) (d₁ : fE.node ≠ fρ.node) (d₂ : fE.node ≠ fρ.map) (d₃ : fE.map ≠ fρ.node)
    (d₄ : fE.map ≠ fρ.map) (l₁ l₂ : List (ℕ × Bool)) (pos : ℕ) (U : Option (ℕ × ℕ × Bool)) :
    StepFree s₀ [fρ.node, fρ.map, fE.node, fE.map]
      (wlpRotStep ops (wlpCloseStep (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).1
          (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).2 pos U).1
        (wlpCloseStep (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).1
          (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).2 pos U).2 l₂) := by
  generalize hx₁ : wlpRotStep ops s₀ fρ l₁ = x₁
  have S₁ := wlpRotStep_free ops hB₀ hρF l₁
  have f₁ := wlpRotStep_form ops s₀ fρ l₁
  rw [hx₁] at S₁ f₁
  have hEn := hEF.1; have hEm := hEF.2.1
  have hB₁ := S₁.2.1 hB₀
  have hl₁ := S₁.2.2.2.1
  have hEF₁ : x₁.1.FreeForm fE := FreeForm.mono hEF hl₁
    (S₁.2.2.2.2.2 _ hEn hEF.2.2.2.1 (by simp [d₁, d₂]))
    (S₁.2.2.2.2.2 _ hEm hEF.2.2.2.2 (by simp [d₃, d₄]))
  have e₁ : fE.node ≠ x₁.2.node ∧ fE.node ≠ x₁.2.map ∧ fE.map ≠ x₁.2.node ∧ fE.map ≠ x₁.2.map := by
    rcases f₁ with h | h
    · rw [h]; exact ⟨d₁, d₂, d₃, d₄⟩
    · omega
  have S₂ := wlpJuxtStep_free ops hB₁ hEF₁ S₁.2.2.1 e₁.1 e₁.2.1 e₁.2.2.1 e₁.2.2.2
  have f₂ := wlpJuxtStep_form ops x₁.1 fE x₁.2
  generalize hx₂ : wlpJuxtStep ops x₁.1 fE x₁.2 = x₂
  rw [hx₂] at S₂ f₂
  have hB₂ := S₂.2.1 hB₁
  have hl₂ := S₂.2.2.2.1
  have S₃ := wlpCloseStep_free hB₂ S₂.2.2.1 pos U
  have f₃ := wlpCloseStep_form x₂.1 x₂.2 pos U
  generalize hx₃ : wlpCloseStep x₂.1 x₂.2 pos U = x₃
  rw [hx₃] at S₃ f₃
  have hB₃ := S₃.2.1 hB₂
  have hl₃ := S₃.2.2.2.1
  have S₄ := wlpRotStep_free ops hB₃ S₃.2.2.1 l₂
  have hl₄ := S₄.2.2.2.1
  have ge₂ : s₀.exprs.length ≤ x₂.2.node ∧ s₀.exprs.length ≤ x₂.2.map := by
    rw [f₂.1, f₂.2]; omega
  have ge₃ : s₀.exprs.length ≤ x₃.2.node ∧ s₀.exprs.length ≤ x₃.2.map := by
    rcases f₃ with h | h
    · rw [h]; exact ge₂
    · omega
  refine ⟨fun hL => S₄.1 (S₃.1 (S₂.1 (S₁.1 hL))), fun _ => S₄.2.1 hB₃, S₄.2.2.1, by omega, ?_, ?_⟩
  · intro c hc hcr hca
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hca
    have c₁ := S₁.2.2.2.2.1 c hc hcr (by simp; omega)
    have c₂ := S₂.2.2.2.2.1 c (by omega) c₁ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      rcases f₁ with h | h
      · rw [h]; omega
      · omega)
    have c₃ := S₃.2.2.2.2.1 c (by omega) c₂ (by simp; omega)
    exact S₄.2.2.2.2.1 c (by omega) c₃ (by simp; omega)
  · intro c hc hcr hca
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hca
    have c₁ := S₁.2.2.2.2.2 c hc hcr (by simp; omega)
    have c₂ := S₂.2.2.2.2.2 c (by omega) c₁ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      rcases f₁ with h | h
      · rw [h]; omega
      · omega)
    have c₃ := S₃.2.2.2.2.2 c (by omega) c₂ (by simp; omega)
    exact S₄.2.2.2.2.2 c (by omega) c₃ (by simp; omega)

/-! ## The new content is the last node -/

theorem wlpRotStep_last (s : Record) (fm : BVForm) (l : List (ℕ × Bool)) (h : fm.node + 1 = s.exprs.length) :
    (wlpRotStep ops s fm l).2.node + 1 = (wlpRotStep ops s fm l).1.exprs.length := by
  cases l with
  | nil => exact h
  | cons y l =>
    simp only [wlpRotStep, rotateForm, Record.pushExprs_exprs, List.length_append, rotateNodes, List.length_cons,
      List.length_nil]

theorem wlpJuxtStep_last (s : Record) (f₁ f₂ : BVForm) :
    (wlpJuxtStep ops s f₁ f₂).2.node + 1 = (wlpJuxtStep ops s f₁ f₂).1.exprs.length := by
  simp only [wlpJuxtStep, Record.pushExprs_exprs, List.length_append, juxtNodes, List.length_cons, List.length_nil]

theorem wlpCloseStep_last (s : Record) (fm : BVForm) (pos : ℕ) (U : Option (ℕ × ℕ × Bool))
    (h : fm.node + 1 = s.exprs.length) :
    (wlpCloseStep s fm pos U).2.node + 1 = (wlpCloseStep s fm pos U).1.exprs.length := by
  rcases U with _ | ⟨k, p, inv⟩
  · exact h
  · cases inv <;> simp [wlpCloseStep, Record.pushExprs_exprs]

theorem content_chain_last (s₀ : Record) (fρ fE : BVForm) (l₁ l₂ : List (ℕ × Bool)) (pos : ℕ)
    (U : Option (ℕ × ℕ × Bool)) :
    (wlpRotStep ops (wlpCloseStep (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).1
          (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).2 pos U).1
        (wlpCloseStep (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).1
          (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).2 pos U).2 l₂).2.node + 1 =
    (wlpRotStep ops (wlpCloseStep (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).1
          (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).2 pos U).1
        (wlpCloseStep (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).1
          (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).2 pos U).2 l₂).1.exprs.length :=
  wlpRotStep_last ops _ _ _ (wlpCloseStep_last _ _ _ _ (wlpJuxtStep_last ops _ _ _))

theorem wlpRotStep_len (s : Record) (fm : BVForm) (l : List (ℕ × Bool)) :
    s.exprs.length ≤ (wlpRotStep ops s fm l).1.exprs.length := by
  cases l with
  | nil => exact le_refl _
  | cons y l => simp [wlpRotStep, Record.pushExprs_exprs]

theorem wlpCloseStep_len (s : Record) (fm : BVForm) (pos : ℕ) (U : Option (ℕ × ℕ × Bool)) :
    s.exprs.length ≤ (wlpCloseStep s fm pos U).1.exprs.length := by
  rcases U with _ | ⟨k, p, inv⟩
  · exact le_refl _
  · cases inv <;> simp [wlpCloseStep, Record.pushExprs_exprs]

theorem content_chain_grow (s₀ : Record) (fρ fE : BVForm) (l₁ l₂ : List (ℕ × Bool)) (pos : ℕ)
    (U : Option (ℕ × ℕ × Bool)) :
    s₀.exprs.length + 5 ≤
    (wlpRotStep ops (wlpCloseStep (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).1
          (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).2 pos U).1
        (wlpCloseStep (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).1
          (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).2 pos U).2 l₂).1.exprs.length := by
  have h₁ := wlpRotStep_len ops s₀ fρ l₁
  have h₂ := wlpJuxtStep_last ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2
  have h₂' : (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).1.exprs.length =
      (wlpRotStep ops s₀ fρ l₁).1.exprs.length + 5 := by
    simp [wlpJuxtStep, Record.pushExprs_exprs, juxtNodes]
  have h₃ := wlpCloseStep_len (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).1
    (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).2 pos U
  have h₄ := wlpRotStep_len ops (wlpCloseStep (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE
    (wlpRotStep ops s₀ fρ l₁).2).1 (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).2 pos U).1
    (wlpCloseStep (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).1
      (wlpJuxtStep ops (wlpRotStep ops s₀ fρ l₁).1 fE (wlpRotStep ops s₀ fρ l₁).2).2 pos U).2 l₂
  omega

/-- The last node of backward expressions is referred to by no node. -/
theorem last_not_mem_allRefs {s : Record} (hB : s.ExprsBackward) {c : ℕ} (hc : c + 1 = s.exprs.length) :
    c ∉ s.allRefs := by
  intro h
  obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have := hB i hi c hce
  omega

end Content

end SymPlGH.Paper.Section14Record
