module

public import SymPlGH.Paper.Section14RecordMoveScalarsClear
public import SymPlGH.Paper.Section14RecordMoveWLPAssembly
public import SymPlGH.Paper.Section14RecordMoveWLPEmission
public import SymPlGH.Paper.Section14RecordNormRec

/-!
# The fixed scalars written by the unshaded doubled leaf (proof of Lemma 14.23)

The steps of the unshaded doubled leaf grow the expressions below a bound of the fixed scalars of the operations of
the kit on forms and of the constants `cT` of (B2): the rotations (`wlpRotStep`), the juxtaposition (`wlpJuxtStep`),
the closing along `U` (`wlpCloseStep`) and the emission (`emitStep`, with the fixed scalar `cT m` of the exposed
wire); so does the content of the face beyond (`wlpContent`) and the move for the term (`wlpStep`). The clearing of
the hub writes cups only, the subdivision, the dropped stretches and the normal form keep the expressions, and the
contraction writes the scalars of its rotation. So the unshaded doubled leaf writes no new fixed scalar beyond such a
bound (`wlpOp_scalars`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {m : ℕ}

/-! ## The steps -/

theorem wlpRotStep_scalarsGrow (hm : ∀ R L Q, ops.rotConst R L Q < m) (s : Record) (fm : BVForm) :
    ∀ l : List (ℕ × Bool), ExprsGrow m s (wlpRotStep ops s fm l).1
  | [] => ExprsGrow.refl m s
  | _ :: _ => ExprsGrow.congr_left rfl (ExprsGrow.pushExprs _ (rotateNodes_scalarsBelow ops hm _ _ _ _))

theorem wlpJuxtStep_grow (hg : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ < m) (s : Record) (f₁ f₂ : BVForm) :
    ExprsGrow m s (wlpJuxtStep ops s f₁ f₂).1 := by
  refine ExprsGrow.congr_left rfl (ExprsGrow.pushExprs _ ?_)
  refine scalarsBelow_append.2 ⟨?_, juxtNodes_scalarsBelow _ _ _ _ _ (hg _ _ _ _)⟩
  simp [scalarsBelow_cons]

theorem wlpCloseStep_grow (s : Record) (fm : BVForm) (pos : ℕ) :
    ∀ o : Option (ℕ × ℕ × Bool), ExprsGrow m s (wlpCloseStep s fm pos o).1
  | none => ExprsGrow.refl m s
  | some (_, p, inv) => by
      have h₀ : ExprsGrow m s (if inv then s else ({ s with program := s.program ++ [.dual p] } : Record)) := by
        split <;> exact ExprsGrow.of_exprs rfl
      exact h₀.trans (ExprsGrow.pushExprs _ (by simp [scalarsBelow_cons]))

theorem emitNodes_scalarsBelow (side : Bool) (ci n j pM pD pA : ℕ) (o : Option ℕ) (h : ci < m) :
    ScalarsBelow m (emitNodes ops side ci n j pM pD pA o) := by
  cases o <;> cases side <;> simp [emitNodes, scalarsBelow_cons, h]

theorem emitStep_scalarsGrow (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm)
    (hT : ∀ M, f.sideWire side = some M → cT M < m) : ExprsGrow m s (emitStep ops cT side s f).1 := by
  unfold emitStep
  split
  · exact ExprsGrow.refl m s
  · next M hM =>
      exact ExprsGrow.congr_left rfl (ExprsGrow.pushExprs _ (emitNodes_scalarsBelow ops _ _ _ _ _ _ _ _ (hT M hM)))

/-- **The run of the emission grows the expressions** below a bound of the fixed scalars of the rotations and of the
constants of (B2). -/
theorem leafRun_scalarsGrow (hm : ∀ R L Q, ops.rotConst R L Q < m) (cT : ℕ → ℕ) (r : Record) (d : ℕ)
    (hT : ∀ M, (r.leafAligned ops d).2.sideWire (r.hubSide d) = some M → cT M < m) :
    ExprsGrow m r (r.leafRun ops cT d).1 := by
  unfold Record.leafRun
  refine ExprsGrow.back (wlpRotStep_scalarsGrow ops hm _ _ _) ?_
  refine ExprsGrow.back (emitStep_scalarsGrow ops cT _ _ _ hT) ?_
  exact wlpRotStep_scalarsGrow ops hm _ _ _

/-- **The nodes of the emission of the kit have their fixed scalars below the bound.** -/
theorem leafEmission_scalarsBelow (hm : ∀ R L Q, ops.rotConst R L Q < m) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    (r : Record) (d : ℕ) (hT : ∀ M, (r.leafAligned ops d).2.sideWire (r.hubSide d) = some M → cT M < m) :
    ScalarsBelow m ((leafEmission ops cT dT).exprs r d) := by
  obtain ⟨l, e, s⟩ := leafRun_scalarsGrow ops hm cT r d hT
  show ScalarsBelow m ((r.leafRun ops cT d).1.exprs.drop r.exprs.length)
  rw [e, List.drop_left]
  exact s

/-! ## The wires of the forms -/

/-- **The wires of the forms `F` are wires of the forms `F₀`.** -/
def FormsWiresFrom (F₀ F : List BVForm) : Prop := ∀ g ∈ F, ∃ g₀ ∈ F₀, g.right = g₀.right ∧ g.left = g₀.left

theorem FormsWiresFrom.refl (F : List BVForm) : FormsWiresFrom F F := fun g hg => ⟨g, hg, rfl, rfl⟩

theorem FormsWiresFrom.trans {F₀ F₁ F₂ : List BVForm} (h₁ : FormsWiresFrom F₀ F₁) (h₂ : FormsWiresFrom F₁ F₂) :
    FormsWiresFrom F₀ F₂ := fun g hg => by
  obtain ⟨g₁, hg₁, e₁, e₁'⟩ := h₂ g hg
  obtain ⟨g₀, hg₀, e₀, e₀'⟩ := h₁ g₁ hg₁
  exact ⟨g₀, hg₀, e₁.trans e₀, e₁'.trans e₀'⟩

theorem placeOneCup_formsWires (s : CupState) (c : ℕ × ℕ) : FormsWiresFrom s.2.1 (placeOneCup s c).2.1 := by
  unfold placeOneCup
  split
  · next fm hfm =>
      intro g hg
      obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
      split
      · exact ⟨fm, List.mem_of_find?_eq_some hfm, rfl, rfl⟩
      · exact ⟨g₀, hg₀, rfl, rfl⟩
  · exact FormsWiresFrom.refl _

theorem placeCups_formsWires : ∀ (cups : List (ℕ × ℕ)) (s : CupState), FormsWiresFrom s.2.1 (placeCups s cups).2.1
  | [], _ => FormsWiresFrom.refl _
  | c :: cs, s => (placeOneCup_formsWires s c).trans (placeCups_formsWires cs (placeOneCup s c))

theorem clearFaces_formsWires (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (s : List ENode × List BVForm),
      FormsWiresFrom s.2 (clearFaces r ws x secs fs s).2.2
  | [], _ => FormsWiresFrom.refl _
  | f :: fs, s => (placeCups_formsWires (clearFaceCups r ws x secs f) (s.1, s.2, f.2.2)).trans
      (clearFaces_formsWires r ws x secs fs _)

theorem clearVertex_formsWires (r : Record) (x : ℕ) : FormsWiresFrom r.forms (r.clearVertex x).forms := by
  unfold Record.clearVertex
  split
  · exact FormsWiresFrom.refl _
  · exact clearFaces_formsWires r _ x _ r.faces (r.exprs, r.forms)

theorem bigonForm_sideWire (s : Record) (d : ℕ) (side : Bool) (M : ℕ) (h : (s.bigonForm d).sideWire side = some M) :
    ∃ g ∈ s.forms, g.sideWire side = some M := by
  unfold Record.bigonForm at h
  cases hf : s.forms.find? (fun h => decide (h.node = (s.faceWith d).2.2)) with
  | none => rw [hf] at h; cases side <;> simp [BVForm.sideWire] at h
  | some g => rw [hf] at h; exact ⟨g, List.mem_of_find?_eq_some hf, h⟩

theorem wlpRotStep_sideWire (s : Record) (fm : BVForm) (l : List (ℕ × Bool)) (side : Bool) (M : ℕ)
    (h : (wlpRotStep ops s fm l).2.sideWire side = some M) :
    fm.sideWire side = some M ∨ ∃ s' Q b, M = ops.rotWire s' Q b := by
  cases l with
  | nil => exact .inl h
  | cons x l =>
      right
      cases side <;> simp only [wlpRotStep, rotateForm, BVForm.sideWire, ite_true, Bool.false_eq_true,
        ite_false, Option.map_eq_some_iff] at h <;> obtain ⟨b, -, rfl⟩ := h <;> exact ⟨_, _, b, rfl⟩

/-! ## The move -/

variable {ops}

theorem wlpContent_grow (hc : ops.ConstsBelow m) {lk : LeafEmission} (r : Record) (d : ℕ)
    (hlk : ScalarsBelow m (lk.exprs r d)) (U : Option (ℕ × ℕ × Bool)) (new : List RItem) :
    ExprsGrow m r (wlpContent ops lk r d U new).1 := by
  unfold wlpContent
  dsimp only
  refine ExprsGrow.back (wlpRotStep_scalarsGrow ops hc.rot _ _ _) ?_
  refine ExprsGrow.back (wlpCloseStep_grow _ _ _ _) ?_
  refine ExprsGrow.back (wlpJuxtStep_grow ops hc.gather _ _ _) ?_
  refine ExprsGrow.back (wlpRotStep_scalarsGrow ops hc.rot _ _ _) ?_
  exact ⟨lk.exprs r d, rfl, hlk⟩

theorem wlpStep_grow (hc : ops.ConstsBelow m) {lk : LeafEmission} {r r' : Record} {d : ℕ}
    (hlk : ScalarsBelow m (lk.exprs r d)) (h : wlpStep ops lk r d = some r') : ExprsGrow m r r' := by
  unfold wlpStep at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq] at h
    subst h
    exact ExprsGrow.congr_right rfl (wlpContent_grow hc _ _ hlk _ _)

theorem wlpResidualOp_grow (hc : ops.ConstsBelow m) {lk : LeafEmission} {nr : Record → Record}
    (hn : ∀ r, (nr r).exprs = r.exprs) {r₁ r' : Record} {i : ℕ} (hlk : ScalarsBelow m (lk.exprs (r₁.wlpSub i) i))
    (h : wlpResidualOp ops lk nr r₁ i = some r') : ExprsGrow m r₁ r' := by
  unfold wlpResidualOp at h
  rcases hs : wlpStep ops lk (r₁.wlpSub i) i with _ | r₂
  · rw [hs] at h
    exact absurd h (by simp)
  · rw [hs] at h
    change m2Op ops (nr (wlpDead (r₁.wlpSub i) i r₂)) (r₁.wlpSubZ i) = some r' at h
    obtain ⟨l, el, sl⟩ := m2Op_exprs_append ops hc.rot _ _ _ h
    have h₁ : ExprsGrow m r₁ (nr (wlpDead (r₁.wlpSub i) i r₂)) :=
      ExprsGrow.congr_right (r₂ := r₂) ((hn _).trans rfl)
        (ExprsGrow.congr_left (r₂ := r₁.wlpSub i) rfl (wlpStep_grow hc hlk hs))
    exact h₁.trans ⟨l, el, sl⟩

/-- **The unshaded doubled leaf grows the expressions** below a bound of the fixed scalars of the operations of the
kit on forms and of the nodes of the emission, for a normal form of the trees that keeps the expressions. -/
theorem wlpOp_grow (hc : ops.ConstsBelow m) {lk : LeafEmission} {nr : Record → Record}
    (hn : ∀ r, (nr r).exprs = r.exprs) {r r' : Record} {d : ℕ}
    (hlk₁ : ScalarsBelow m (lk.exprs (wlpClear r d) d)) (hlk₂ : ScalarsBelow m (lk.exprs ((wlpClear r d).wlpSub d) d))
    (h : wlpOp ops lk nr r d = some r') : ExprsGrow m r r' := by
  unfold wlpOp at h
  split_ifs at h
  · obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ExprsGrow.congr_right (hn _) ((clearVertex_grow m r _).trans (wlpResidualOp_grow hc hn hlk₂ h₂))
  · obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨r₃, h₃, rfl⟩ := Option.map_eq_some_iff.mp h₂
    exact ExprsGrow.congr_right (r₂ := r₃) ((hn _).trans rfl)
      ((clearVertex_grow m r _).trans (wlpStep_grow (r := wlpClear r d) hc hlk₁ h₃))

section Clauses

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt'.dim ℂ}

variable (ops)

/-- **The unshaded doubled leaf writes no new fixed scalar beyond `m`** (proof of Lemma 14.23), with the emission of
the kit and the normal form of the trees, when the fixed scalars of the operations of the kit on forms lie below `m`,
and so do the fixed scalars `cT M` of the constants of (B2) at the bank wires `M` and at the wires carried across a
rotation. -/
theorem wlpOp_scalars (hc : ops.ConstsBelow m) (cT : ℕ → ℕ) (hT : ∀ s M, K'.bank s (K'.wire M) → cT M < m)
    (hTr : ∀ s Q b, cT (ops.rotWire s Q b) < m) (dT : Bool → ℕ → ℕ) :
    MoveSpecScalars D K' Kt' letters' decs PM .unshadedLeaf (wlpOp ops (leafEmission ops cT dT) normRec) m := by
  intro x r r' d hH _ hop e he c a hea
  have hB := hH.1.formsInBanks
  have hw : ∀ fm ∈ r.forms, ∀ side M, fm.sideWire side = some M → cT M < m := by
    intro fm hfm side M hM
    cases side
    · exact hT false M ((hB fm hfm).2 M hM)
    · exact hT true M ((hB fm hfm).1 M hM)
  have hlk : ∀ s : Record, FormsWiresFrom r.forms s.forms →
      ScalarsBelow m ((leafEmission ops cT dT).exprs s d) := fun s hs =>
    leafEmission_scalarsBelow ops hc.rot cT dT s d fun M hM => by
      rcases wlpRotStep_sideWire ops s (s.bigonForm d) _ (s.hubSide d) M hM with hM | ⟨s', Q, b, rfl⟩
      · obtain ⟨g, hg, hgM⟩ := bigonForm_sideWire s d (s.hubSide d) M hM
        obtain ⟨g₀, hg₀, hR, hL⟩ := hs g hg
        refine hw g₀ hg₀ (s.hubSide d) M ?_
        unfold BVForm.sideWire at hgM ⊢
        rw [← hR, ← hL]; exact hgM
      · exact hTr _ _ _
  have h₁ := clearVertex_formsWires r (r.graph.R (r.graph.L d))
  exact (wlpOp_grow (nr := normRec) hc (fun _ => rfl) (hlk _ h₁) (hlk _ h₁) hop).scalar_mem he hea

end Clauses

end SymPlGH.Paper.Section14Record
