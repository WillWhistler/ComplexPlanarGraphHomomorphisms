module

public import SymPlGH.Paper.Section14PlusDiscFamilyMapsPlain
public import SymPlGH.Paper.Section14RecordMoveScalarsWLP
public import SymPlGH.Paper.Section14RecordMoveWLPResidualShape

/-! Paying for the application written by an unshaded leaf (Lemma 14.36). -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- A particular map can be charged to the expression list already present. -/
abbrev LeafMapPaid (es : List ENode) (j : ℕ) : Prop :=
  ∀ (μ : ℕ → ℕ) (B : ℕ), DiscNodeCost es μ B → μ j ≤ es.length * B

private theorem rotSideNode_refs (side : Bool) (Q : Word) (p : ℕ) (o : Option ℕ) :
    (rotSideNode ops side Q p o).refs = [] := by
  cases o <;> rfl

/-- Both sides of a rotation are fresh leaves. The snake uses the old map once. -/
theorem rotateForm_map_paid (r : Record) (f : BVForm) (p k : ℕ) (h : LeafMapPaid r.exprs f.map) :
    LeafMapPaid (r.pushExprs (rotateNodes ops r f p k)).exprs (rotateForm ops r f p).map := by
  rw [Record.pushExprs_eq]
  intro μ B hc
  change DiscNodeCost (r.exprs ++ rotateNodes ops r f p k) μ B at hc
  have hold := h μ B hc.left
  have step := hc.at_new (xs := r.exprs) (ys := rotateNodes ops r f p k) rfl
  have h0 := step 0 _ rfl
  have h1 := step 1 _ rfl
  have h2 := step 2 _ rfl
  have h3 := step 3 _ rfl
  simp [rotSideNode_refs] at h0 h1
  simp [ENode.refs] at h2 h3
  simp only [rotateForm, List.length_append, rotateNodes, List.length_cons, List.length_nil, Nat.add_mul]
  omega

theorem wlpRotStep_map_paid (s : Record) (fm : BVForm) (l : List (ℕ × Bool))
    (h : LeafMapPaid s.exprs fm.map) :
    LeafMapPaid (wlpRotStep ops s fm l).1.exprs (wlpRotStep ops s fm l).2.map := by
  cases l with
  | nil => exact h
  | cons x l =>
      exact rotateForm_map_paid ops { s with program := (wlpDualNode s.program (x :: l)).2 } fm
        (wlpDualNode s.program (x :: l)).1 (itemsString s.program (x :: l)).length h

/-- The bent map charged by the sole application uses the aligned map once. -/
theorem emitNodes_maps_paid (side : Bool) (ci j pM pD pA : ℕ) (o : Option ℕ) (es : List ENode)
    (hj : LeafMapPaid es j) :
    ∀ (μ : ℕ → ℕ) (B : ℕ), DiscNodeCost (es ++ emitNodes ops side ci es.length j pM pD pA o) μ B →
      ∀ m a, ENode.apply m a ∈ emitNodes ops side ci es.length j pM pD pA o →
        μ m ≤ (es ++ emitNodes ops side ci es.length j pM pD pA o).length * B := by
  intro μ B hc m a hm
  have old := hj μ B hc.left
  have step := hc.at_new (xs := es) (ys := emitNodes ops side ci es.length j pM pD pA o) rfl
  cases o with
  | none =>
      cases side
      all_goals
        have h0 := step 0 _ rfl
        have h1 := step 1 _ rfl
        have h2 := step 2 _ rfl
        have h3 := step 3 _ rfl
        have h4 := step 4 _ rfl
        simp [emitNodes] at hm
        simp [ENode.refs] at h0 h1 h2 h3 h4
        rw [hm.1]
        simp [emitNodes, Nat.add_mul]
        omega
  | some a =>
      cases side
      all_goals
        have h0 := step 0 _ rfl
        have h1 := step 1 _ rfl
        have h2 := step 2 _ rfl
        have h3 := step 3 _ rfl
        have h4 := step 4 _ rfl
        have h5 := step 5 _ rfl
        have h6 := step 6 _ rfl
        simp [emitNodes] at hm
        simp [ENode.refs] at h0 h1 h2 h3 h4 h5 h6
        rw [hm.1]
        simp [emitNodes, Nat.add_mul]
        omega

theorem emitStep_mapsGrow (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm)
    (hj : LeafMapPaid s.exprs f.map) : MapsGrow s (emitStep ops cT side s f).1 := by
  unfold emitStep
  split
  · exact MapsGrow.refl s
  · next m _ =>
      simp only [Record.pushExprs_eq]
      exact ⟨_, rfl, emitNodes_maps_paid ops _ _ _ _ _ _ _ _ hj⟩

theorem wlpRotStep_mapsGrow (s : Record) (fm : BVForm) : ∀ l : List (ℕ × Bool), MapsGrow s (wlpRotStep ops s fm l).1
  | [] => MapsGrow.refl s
  | _ :: _ => MapsGrow.congr_left rfl (MapsGrow.pushExprs _ (rotateNodes_noApply ops _ _ _ _))

theorem wlpJuxtStep_mapsGrow (s : Record) (f₁ f₂ : BVForm) : MapsGrow s (wlpJuxtStep ops s f₁ f₂).1 := by
  refine MapsGrow.congr_left rfl (MapsGrow.pushPlain _ ?_)
  intro e he
  rcases List.mem_append.mp he with he | he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; rfl
  · exact juxtNodes_isPlain _ _ _ _ _ e he

theorem wlpCloseStep_mapsGrow (s : Record) (fm : BVForm) (pos : ℕ) :
    ∀ o : Option (ℕ × ℕ × Bool), MapsGrow s (wlpCloseStep s fm pos o).1
  | none => MapsGrow.refl s
  | some (_, p, inv) => by
      have h₀ : MapsGrow s (if inv then s else ({ s with program := s.program ++ [.dual p] } : Record)) := by
        split <;> exact MapsGrow.of_exprs rfl
      exact h₀.trans (MapsGrow.pushPlain _ (by simp [ENode.isPlain]))

/-- Alignment, emission and the final rotation. -/
theorem leafRun_mapsGrow (cT : ℕ → ℕ) (r : Record) (d : ℕ)
    (hold : LeafMapPaid r.exprs (r.bigonForm d).map) : MapsGrow r (r.leafRun ops cT d).1 := by
  unfold Record.leafRun
  refine MapsGrow.back (wlpRotStep_mapsGrow ops _ _ _) ?_
  refine MapsGrow.back (emitStep_mapsGrow ops cT _ _ _ ?_) ?_
  · exact wlpRotStep_map_paid ops r (r.bigonForm d) _ hold
  · exact wlpRotStep_mapsGrow ops r (r.bigonForm d) _

/-- The emission reuses precisely the suffix of the run. -/
theorem leafEmission_mapsGrow (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (r : Record) (d : ℕ)
    (hold : LeafMapPaid r.exprs (r.bigonForm d).map) :
    MapsGrow r { r with exprs := r.exprs ++ (leafEmission ops cT dT).exprs r d } := by
  have hh := leafRun_mapsGrow ops cT r d hold
  refine MapsGrow.congr_right ?_ hh
  obtain ⟨xs,hx,_⟩ := hh
  change r.exprs ++ ((r.leafRun ops cT d).1.exprs.drop r.exprs.length) = _
  rw [hx, List.drop_left]

variable {ops}

theorem wlpContent_mapsGrow {lk : LeafEmission} (r : Record) (d : ℕ)
    (hlk : MapsGrow r { r with exprs := r.exprs ++ lk.exprs r d }) (U : Option (ℕ × ℕ × Bool))
    (new : List RItem) : MapsGrow r (wlpContent ops lk r d U new).1 := by
  unfold wlpContent
  dsimp only
  refine MapsGrow.back (wlpRotStep_mapsGrow ops _ _ _) ?_
  refine MapsGrow.back (wlpCloseStep_mapsGrow _ _ _ _) ?_
  refine MapsGrow.back (wlpJuxtStep_mapsGrow ops _ _ _) ?_
  refine MapsGrow.back (wlpRotStep_mapsGrow ops _ _ _) ?_
  exact MapsGrow.congr_right rfl hlk

theorem wlpStep_mapsGrow {lk : LeafEmission} {r r' : Record} {d : ℕ}
    (hlk : MapsGrow r { r with exprs := r.exprs ++ lk.exprs r d })
    (h : wlpStep ops lk r d = some r') : MapsGrow r r' := by
  unfold wlpStep at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq] at h
    subst h
    exact MapsGrow.congr_right rfl (wlpContent_mapsGrow _ _ hlk _ _)

theorem wlpResidualOp_mapsGrow {lk : LeafEmission} {nr : Record → Record} (hn : ∀ r, (nr r).exprs = r.exprs)
    {r₁ r' : Record} {i : ℕ}
    (hlk : MapsGrow (r₁.wlpSub i) { r₁.wlpSub i with exprs := (r₁.wlpSub i).exprs ++ lk.exprs (r₁.wlpSub i) i })
    (h : wlpResidualOp ops lk nr r₁ i = some r') : MapsGrow r₁ r' := by
  unfold wlpResidualOp at h
  rcases hs : wlpStep ops lk (r₁.wlpSub i) i with _ | r₂
  · rw [hs] at h
    exact absurd h (by simp)
  · rw [hs] at h
    change m2Op ops (nr (wlpDead (r₁.wlpSub i) i r₂)) (r₁.wlpSubZ i) = some r' at h
    have h₁ : MapsGrow r₁ (nr (wlpDead (r₁.wlpSub i) i r₂)) :=
      MapsGrow.congr_right (s := r₂) ((hn _).trans rfl)
        (MapsGrow.congr_left (s := r₁.wlpSub i) rfl (wlpStep_mapsGrow hlk hs))
    exact h₁.trans (m2Op_mapsGrow ops h)

/-- An old dart is present on exactly the same faces after subdivision. -/
theorem wlpSub_bigonForm (r : Record) (d : ℕ) (hd : d < r.graph.count) :
    (r.wlpSub d).bigonForm d = r.bigonForm d := by
  have he : ((r.wlpSub d).faceWith d).2.2 = (r.faceWith d).2.2 := by
    have hm (f : List ℕ × List (List RItem) × ℕ) :
        d ∈ (Record.subFace r.graph.count (r.wlpSubDart d) f).1 ↔ d ∈ f.1 := by
      simp [Record.subFace, Subdivide.mem_insAfter, hd, show d ≠ r.graph.count + 1 by omega,
        show d ≠ r.graph.count + 3 by omega]
    unfold Record.faceWith
    rw [show (r.wlpSub d).faces = r.faces.map (Record.subFace r.graph.count (r.wlpSubDart d)) from rfl,
      find?_map_congr _ _ (fun f => decide (d ∈ f.1)) r.faces (fun f _ => by
        simp only [hm])]
    cases r.faces.find? (fun f => decide (d ∈ f.1)) <;> rfl
  unfold Record.bigonForm
  rw [he]
  rfl

/-- The unshaded leaf charges only the stored map at the cleared bigon and fresh nodes. -/
theorem wlpOp_mapsGrow (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) {nr : Record → Record}
    (hn : ∀ r, (nr r).exprs = r.exprs) {r r' : Record} {d : ℕ}
    (hd : d < (wlpClear r d).graph.count)
    (hold : LeafMapPaid (wlpClear r d).exprs ((wlpClear r d).bigonForm d).map)
    (h : wlpOp ops (leafEmission ops cT dT) nr r d = some r') : MapsGrow r r' := by
  unfold wlpOp at h
  split_ifs at h
  · obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    have hs : LeafMapPaid ((wlpClear r d).wlpSub d).exprs (((wlpClear r d).wlpSub d).bigonForm d).map := by
      rw [wlpSub_bigonForm _ _ hd]
      exact hold
    exact MapsGrow.congr_right (hn _) ((clearVertex_mapsGrow r _).trans
      (wlpResidualOp_mapsGrow hn (leafEmission_mapsGrow ops cT dT _ _ hs) h₂))
  · obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨r₃, h₃, rfl⟩ := Option.map_eq_some_iff.mp h₂
    exact MapsGrow.congr_right (s := r₃) ((hn _).trans rfl)
      ((clearVertex_mapsGrow r _).trans (wlpStep_mapsGrow (r := wlpClear r d)
        (leafEmission_mapsGrow ops cT dT _ _ hold) h₃))


end SymPlGH.Paper.Section14Record
