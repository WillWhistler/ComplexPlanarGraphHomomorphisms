module

public import SymPlGH.Paper.Section14RecordFormCodesTargetsWB
public import SymPlGH.Paper.Section14RecordMoveScalarsWLP

/-!
# The shape of the expressions for their targets at the unshaded doubled leaf (Lemma 14.11 on records)

The steps of the unshaded doubled leaf grow the expressions with the shape for their targets: the rotations
(`wlpRotStep`), the juxtaposition (`wlpJuxtStep`), the closing along `U` (`wlpCloseStep`) and the emission
(`emitStep`, whose application applies the scaled bent map written just before the base vector); so do the run of the
emission of the kit (`leafRun_tgtGrow`), the content of the face beyond (`wlpContent`) and the move for the term
(`wlpStep`). The clearing of the hub writes cups only, the subdivision, the dropped stretches and the normal form keep
the expressions, and the contraction that follows grows them with the shape. So the unshaded doubled leaf keeps the
shape (`wlpOp_moveSpecTgtShape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-! ## The steps -/

theorem wlpRotStep_tgtGrow (s : Record) (fm : BVForm) : ∀ l : List (ℕ × Bool), TgtGrow s (wlpRotStep ops s fm l).1
  | [] => TgtGrow.refl s
  | _ :: _ => TgtGrow.congr_left rfl (TgtGrow.pushExprs _ (rotateNodes_tgtBlock ops _ _ _ _))

theorem wlpJuxtStep_tgtGrow (s : Record) (f₁ f₂ : BVForm) : TgtGrow s (wlpJuxtStep ops s f₁ f₂).1 := by
  refine TgtGrow.congr_left rfl (TgtGrow.pushPlain _ ?_)
  intro e he
  rcases List.mem_append.mp he with he | he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; rfl
  · exact juxtNodes_isPlain _ _ _ _ _ e he

theorem wlpCloseStep_tgtGrow (s : Record) (fm : BVForm) (pos : ℕ) :
    ∀ o : Option (ℕ × ℕ × Bool), TgtGrow s (wlpCloseStep s fm pos o).1
  | none => TgtGrow.refl s
  | some (_, p, inv) => by
      have h₀ : TgtGrow s (if inv then s else ({ s with program := s.program ++ [.dual p] } : Record)) := by
        split <;> exact TgtGrow.of_exprs rfl
      exact h₀.trans (TgtGrow.pushPlain _ (by simp [ENode.isPlain]))

/-- **The nodes of the emission have the shape for their targets**: the application applies the scaled bent map
written just before the base vector. -/
theorem emitNodes_tgtBlock (side : Bool) (ci n j pM pD pA : ℕ) (o : Option ℕ) :
    ExprsTgtBlock n (emitNodes ops side ci n j pM pD pA o) := by
  cases o with
  | some a =>
    refine ExprsTgtBlock.of_applies n (by cases side <;> simp [emitNodes])
      (by cases side <;> simp [emitNodes, ENode.isTransport]) fun m b h => ?_
    have hm : m = n + 6 := by
      cases side <;> simp only [emitNodes, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        ENode.apply.injEq, false_or, ite_true, Bool.false_eq_true, ite_false] at h <;> exact h.1
    subst hm
    exact ⟨6, _, rfl, by cases side <;> rfl, rfl⟩
  | none =>
    refine ExprsTgtBlock.of_applies n (by cases side <;> simp [emitNodes])
      (by cases side <;> simp [emitNodes, ENode.isTransport]) fun m b h => ?_
    have hm : m = n + 4 := by
      cases side <;> simp only [emitNodes, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        ENode.apply.injEq, false_or, ite_true, Bool.false_eq_true, ite_false] at h <;> exact h.1
    subst hm
    exact ⟨4, _, rfl, by cases side <;> rfl, rfl⟩

theorem emitStep_tgtGrow (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm) :
    TgtGrow s (emitStep ops cT side s f).1 := by
  unfold emitStep
  split
  · exact TgtGrow.refl s
  · exact TgtGrow.congr_left rfl (TgtGrow.pushExprs _ (emitNodes_tgtBlock ops _ _ _ _ _ _ _ _))

/-- **The run of the emission grows the expressions with the shape for their targets.** -/
theorem leafRun_tgtGrow (cT : ℕ → ℕ) (r : Record) (d : ℕ) : TgtGrow r (r.leafRun ops cT d).1 := by
  unfold Record.leafRun
  refine TgtGrow.back (wlpRotStep_tgtGrow ops _ _ _) ?_
  refine TgtGrow.back (emitStep_tgtGrow ops cT _ _ _) ?_
  exact wlpRotStep_tgtGrow ops _ _ _

/-- **The nodes of the emission of the kit have the shape for their targets** at the address after the expressions. -/
theorem leafEmission_tgtBlock (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (r : Record) (d : ℕ) :
    ExprsTgtBlock r.exprs.length ((leafEmission ops cT dT).exprs r d) := by
  obtain ⟨l, e, s⟩ := leafRun_tgtGrow ops cT r d
  show ExprsTgtBlock r.exprs.length ((r.leafRun ops cT d).1.exprs.drop r.exprs.length)
  rw [e, List.drop_left]
  exact s

/-! ## The move -/

variable {ops}

theorem wlpContent_tgtGrow {lk : LeafEmission} (r : Record) (d : ℕ)
    (hlk : ExprsTgtBlock r.exprs.length (lk.exprs r d)) (U : Option (ℕ × ℕ × Bool)) (new : List RItem) :
    TgtGrow r (wlpContent ops lk r d U new).1 := by
  unfold wlpContent
  dsimp only
  refine TgtGrow.back (wlpRotStep_tgtGrow ops _ _ _) ?_
  refine TgtGrow.back (wlpCloseStep_tgtGrow _ _ _ _) ?_
  refine TgtGrow.back (wlpJuxtStep_tgtGrow ops _ _ _) ?_
  refine TgtGrow.back (wlpRotStep_tgtGrow ops _ _ _) ?_
  exact ⟨lk.exprs r d, rfl, hlk⟩

theorem wlpStep_tgtGrow {lk : LeafEmission} {r r' : Record} {d : ℕ}
    (hlk : ExprsTgtBlock r.exprs.length (lk.exprs r d)) (h : wlpStep ops lk r d = some r') : TgtGrow r r' := by
  unfold wlpStep at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq] at h
    subst h
    exact TgtGrow.congr_right rfl (wlpContent_tgtGrow _ _ hlk _ _)

theorem wlpResidualOp_tgtGrow {lk : LeafEmission} {nr : Record → Record} (hn : ∀ r, (nr r).exprs = r.exprs)
    {r₁ r' : Record} {i : ℕ} (hlk : ExprsTgtBlock (r₁.wlpSub i).exprs.length (lk.exprs (r₁.wlpSub i) i))
    (h : wlpResidualOp ops lk nr r₁ i = some r') : TgtGrow r₁ r' := by
  unfold wlpResidualOp at h
  rcases hs : wlpStep ops lk (r₁.wlpSub i) i with _ | r₂
  · rw [hs] at h
    exact absurd h (by simp)
  · rw [hs] at h
    change m2Op ops (nr (wlpDead (r₁.wlpSub i) i r₂)) (r₁.wlpSubZ i) = some r' at h
    have h₁ : TgtGrow r₁ (nr (wlpDead (r₁.wlpSub i) i r₂)) :=
      TgtGrow.congr_right (r₂ := r₂) ((hn _).trans rfl)
        (TgtGrow.congr_left (r₂ := r₁.wlpSub i) rfl (wlpStep_tgtGrow hlk hs))
    exact h₁.trans (m2Op_tgtGrow ops h)

/-- **The unshaded doubled leaf grows the expressions with the shape for their targets**, for an emission whose nodes
have the shape and a normal form of the trees that keeps the expressions. -/
theorem wlpOp_tgtGrow {lk : LeafEmission} {nr : Record → Record} (hn : ∀ r, (nr r).exprs = r.exprs)
    (hlk : ∀ s i, ExprsTgtBlock s.exprs.length (lk.exprs s i)) {r r' : Record} {d : ℕ}
    (h : wlpOp ops lk nr r d = some r') : TgtGrow r r' := by
  unfold wlpOp at h
  split_ifs at h
  · obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    exact TgtGrow.congr_right (hn _) ((clearVertex_tgtGrow r _).trans (wlpResidualOp_tgtGrow hn (hlk _ _) h₂))
  · obtain ⟨r₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨r₃, h₃, rfl⟩ := Option.map_eq_some_iff.mp h₂
    exact TgtGrow.congr_right (r₂ := r₃) ((hn _).trans rfl)
      ((clearVertex_tgtGrow r _).trans (wlpStep_tgtGrow (r := wlpClear r d) (hlk _ _) h₃))

section Clauses

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt'.dim ℂ}

variable (ops)

/-- **The unshaded doubled leaf keeps the shape of the expressions for their targets** (Lemma 14.11 on records), with
the emission of the kit and the normal form of the trees. -/
theorem wlpOp_moveSpecTgtShape (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) :
    MoveSpecTgtShape D K' Kt' letters' decs PM .unshadedLeaf (wlpOp ops (leafEmission ops cT dT) normRec) :=
  moveSpecTgtShape_of_grow fun _ _ _ hop =>
    wlpOp_tgtGrow (nr := normRec) (fun _ => rfl) (fun s i => leafEmission_tgtBlock ops cT dT s i) hop

end Clauses

end SymPlGH.Paper.Section14Record
