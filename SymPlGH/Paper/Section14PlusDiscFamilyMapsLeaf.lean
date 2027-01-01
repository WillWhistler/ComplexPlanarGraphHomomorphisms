module

public import SymPlGH.Paper.Section14PlusDiscFamilyMapCost
public import SymPlGH.Paper.Section14PlusDiscFamilyMapsPlain
public import SymPlGH.Paper.Section14RecordFormCodesTargetsLeaf

/-! Map costs in the two retirements of the shaded doubled leaf. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- The map of the unique new application is a scaling of the freshly detached tree.
These two consecutive nodes cost at most two local allowances. -/
theorem slBoxStep_mapsGrow (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record) :
    MapsGrow r (slBoxStep ops scale s t N r).1 := by
  let xs : List ENode := [.fixed (ops.baseTag N) [] [r.program.length], .detached t N,
    .scalar (scale N) (r.exprs.length + 1), .apply (r.exprs.length + 2) r.exprs.length]
  have hxs : (slBoxStep ops scale s t N r).1.exprs = r.exprs ++ xs := by
    simp only [slBoxStep, Record.pushExprs_eq, xs]
  refine ⟨xs, hxs, ?_⟩
  intro μ B h m a hm
  simp only [xs, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, ENode.apply.injEq, false_or] at hm
  obtain ⟨rfl, rfl⟩ := hm
  have h₁ := h.at_new hxs 1 (.detached t N) rfl
  have h₂ := h.at_new hxs 2 (.scalar (scale N) (r.exprs.length + 1)) rfl
  simp [ENode.refs] at h₁ h₂
  rw [hxs, List.length_append, Nat.add_mul]
  change μ (r.exprs.length + 2) ≤ r.exprs.length * B + 4 * B
  omega

/-! ## The steps on a node with its form -/

theorem slRotItem_mapsGrow (x : ℕ × Bool) (rf : Record × BVForm) : MapsGrow rf.1 (slRotItem ops x rf).1 :=
  MapsGrow.congr_left rfl (MapsGrow.pushExprs _ (rotateNodes_noApply ops _ _ _ _))

theorem slRotItems_mapsGrow : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm), MapsGrow rf.1 (slRotItems ops l rf).1
  | [], rf => MapsGrow.refl rf.1
  | x :: xs, rf => (slRotItem_mapsGrow ops x rf).trans (slRotItems_mapsGrow xs _)

theorem closeStep_mapsGrow (i p : ℕ) (rf : Record × BVForm) : MapsGrow rf.1 (closeStep i p rf).1 :=
  MapsGrow.pushPlain _ (by simp [ENode.isPlain])

theorem slCloseItems_mapsGrow (i₀ : ℕ) :
    ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm), MapsGrow rf.1 (slCloseItems i₀ l rf).1
  | [], rf => MapsGrow.refl rf.1
  | _ :: xs, _ => (MapsGrow.congr_left rfl (closeStep_mapsGrow _ _ _)).trans (slCloseItems_mapsGrow i₀ xs _)

theorem slJuxtStep_mapsGrow (f₂ : BVForm) (rf : Record × BVForm) : MapsGrow rf.1 (slJuxtStep ops f₂ rf).1 := by
  refine MapsGrow.congr_left rfl (MapsGrow.pushPlain _ ?_)
  intro e he
  rcases List.mem_append.mp he with he | he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; rfl
  · exact juxtNodes_isPlain _ _ _ _ _ e he

theorem slUnitBox_mapsGrow (r : Record) : MapsGrow r (slUnitBox ops r).1 :=
  MapsGrow.pushPlain _ (by simp [ENode.isPlain])

theorem slBoxOf_mapsGrow (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record) :
    MapsGrow r (slBoxOf ops scale s t N r).1 := by
  unfold slBoxOf
  split
  · exact slUnitBox_mapsGrow ops r
  · exact slBoxStep_mapsGrow ops scale s t N r

theorem slRegroup_mapsGrow (cs : List (ℕ × Bool)) (rf : Record × BVForm) : MapsGrow rf.1 (slRegroup cs rf).1 := by
  unfold slRegroup
  split
  · exact MapsGrow.refl rf.1
  · refine MapsGrow.congr_left rfl (MapsGrow.pushPlain _ ?_)
    intro e he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (he | he) | rfl | rfl
    · exact slIdents_isPlain _ _ e he
    · exact slIdents_isPlain _ _ e he
    · rfl
    · rfl

theorem cupAtStep_mapsGrow (k p : ℕ) (rf : Record × BVForm) : MapsGrow rf.1 (cupAtStep k p rf).1 :=
  MapsGrow.pushPlain _ (by simp [cupNodes, ENode.isPlain])

theorem slCupChain_mapsGrow (ws : WordProgram) :
    ∀ (l : List (ℕ × ℕ × ℕ × Bool)) (rf : Record × BVForm), MapsGrow rf.1 (slCupChain ws l rf).1
  | [], rf => MapsGrow.refl rf.1
  | (_, _, _, _) :: rest, _ => (MapsGrow.congr_left rfl (cupAtStep_mapsGrow _ _ _)).trans (slCupChain_mapsGrow ws rest _)

theorem slStubCloses_mapsGrow :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (rf : Record × BVForm), MapsGrow rf.1 (slStubCloses l its rf).1
  | [], _, rf => MapsGrow.refl rf.1
  | (_, _, _) :: rest, _, _ => (MapsGrow.congr_left rfl (closeStep_mapsGrow _ _ _)).trans (slStubCloses_mapsGrow rest _ _)

theorem slRegroupOut_mapsGrow (V : List (ℕ × Bool)) :
    ∀ (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm), MapsGrow rf.1 (slRegroupOut V cf rf).1
  | none, rf => MapsGrow.refl rf.1
  | some _, rf => slRegroup_mapsGrow _ rf

theorem slRetire_mapsGrow (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ) (stubs : List (ℕ × ℕ × Bool))
    (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm) :
    MapsGrow rf.1 (slRetire ops scale s t t₀ N stubs V nX cf rf).1 := by
  unfold slRetire
  dsimp only
  refine MapsGrow.back (slCloseItems_mapsGrow _ _ _) ?_
  refine MapsGrow.back (slRotItems_mapsGrow ops _ _) ?_
  refine MapsGrow.back (slJuxtStep_mapsGrow ops _ _) ?_
  refine MapsGrow.congr_right
    (s := (slRegroupOut V cf (slCupChain rf.1.program _ (slRegroup _ (slBoxOf ops scale s t N rf.1)))).1) rfl ?_
  refine MapsGrow.back (slRegroupOut_mapsGrow _ _ _) ?_
  refine MapsGrow.back (slCupChain_mapsGrow _ _ _) ?_
  refine MapsGrow.back (slRegroup_mapsGrow _ _) ?_
  exact slBoxOf_mapsGrow ops scale s t N rf.1

/-! ## The move -/

theorem shadedLeafOpAt_mapsGrow (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r r' : Record}
    {d : ℕ} (hop : shadedLeafOpAt ops test scale r d = some r') : MapsGrow r r' := by
  unfold shadedLeafOpAt at hop
  dsimp only at hop
  split at hop
  · exact absurd hop (by simp)
  · split at hop
    · split at hop
      · exact absurd hop (by simp)
      · simp only [Option.some.injEq] at hop
        subst hop
        refine MapsGrow.congr_right rfl ?_
        refine MapsGrow.back (slRetire_mapsGrow ops scale _ _ _ _ _ _ _ _ _) ?_
        refine MapsGrow.back (slRetire_mapsGrow ops scale _ _ _ _ _ _ _ _ _) ?_
        refine MapsGrow.back (slRotItems_mapsGrow ops _ _) ?_
        refine MapsGrow.back (slRotItems_mapsGrow ops _ _) ?_
        exact MapsGrow.of_exprs rfl
    · simp only [Option.some.injEq] at hop
      subst hop
      refine MapsGrow.congr_right rfl ?_
      refine MapsGrow.back (slStubCloses_mapsGrow _ _ _) ?_
      refine MapsGrow.back (slRotItems_mapsGrow ops _ _) ?_
      refine MapsGrow.back (slRetire_mapsGrow ops scale _ _ _ _ _ _ _ _ _) ?_
      refine MapsGrow.back (slRotItems_mapsGrow ops _ _) ?_
      refine MapsGrow.back (slRotItems_mapsGrow ops _ _) ?_
      exact MapsGrow.of_exprs rfl

/-- A successful shaded doubled leaf operation pays for every newly applied map. -/
theorem shadedLeafOp_mapsGrow (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)
    {r r' : Record} {d : ℕ} (hop : shadedLeafOp ops test scale r d = some r') :
    MapsGrow r r' :=
  shadedLeafOpAt_mapsGrow ops test scale (d := r.graph.slDart d) hop


end SymPlGH.Paper.Section14Record
