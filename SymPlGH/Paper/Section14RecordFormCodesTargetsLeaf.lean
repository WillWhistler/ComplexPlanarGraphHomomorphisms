module

public import SymPlGH.Paper.Section14RecordFormCodesTargetsGrow
public import SymPlGH.Paper.Section14RecordMoveScalarsLeaf

/-!
# The shape of the expressions for their targets at the shaded doubled leaf (Lemma 14.9(b) on records)

The steps on a node with its form of the shaded doubled leaf grow the expressions with the shape for their targets:
the rotations by items (`slRotItems`), the closings (`closeStep`, `slCloseItems`, `slStubCloses`), the juxtaposition
(`slJuxtStep`), the boxes of the closed trees (`slBoxStep`, whose application applies its own scaled map;
`slUnitBox`), the regrouping of the items of a box (`slRegroup`) and the cups of the removed crossings
(`slCupChain`); so does the retirement of a closed tree (`slRetire`). So the shaded doubled leaf keeps the shape
(`shadedLeafOp_moveSpecTgtShape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-! ## The steps on a node with its form -/

theorem slRotItem_tgtGrow (x : ℕ × Bool) (rf : Record × BVForm) : TgtGrow rf.1 (slRotItem ops x rf).1 :=
  TgtGrow.congr_left rfl (TgtGrow.pushExprs _ (rotateNodes_tgtBlock ops _ _ _ _))

theorem slRotItems_tgtGrow : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm), TgtGrow rf.1 (slRotItems ops l rf).1
  | [], rf => TgtGrow.refl rf.1
  | x :: xs, rf => (slRotItem_tgtGrow ops x rf).trans (slRotItems_tgtGrow xs _)

theorem closeStep_tgtGrow (i p : ℕ) (rf : Record × BVForm) : TgtGrow rf.1 (closeStep i p rf).1 :=
  TgtGrow.pushPlain _ (by simp [ENode.isPlain])

theorem slCloseItems_tgtGrow (i₀ : ℕ) :
    ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm), TgtGrow rf.1 (slCloseItems i₀ l rf).1
  | [], rf => TgtGrow.refl rf.1
  | _ :: xs, _ => (TgtGrow.congr_left rfl (closeStep_tgtGrow _ _ _)).trans (slCloseItems_tgtGrow i₀ xs _)

theorem slJuxtStep_tgtGrow (f₂ : BVForm) (rf : Record × BVForm) : TgtGrow rf.1 (slJuxtStep ops f₂ rf).1 := by
  refine TgtGrow.congr_left rfl (TgtGrow.pushPlain _ ?_)
  intro e he
  rcases List.mem_append.mp he with he | he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; rfl
  · exact juxtNodes_isPlain _ _ _ _ _ e he

/-- **The nodes of the box of a closed tree have the shape for their targets**: the application applies the scaled
map of the box, written just before it. -/
theorem slBox_tgtBlock (n b pw c : ℕ) (t : RTree) (N : ℕ) :
    ExprsTgtBlock n [.fixed b [] [pw], .detached t N, .scalar c (n + 1), .apply (n + 2) n] where
  noBend a k h := by simp at h
  transports j e h ht := by
    rcases j with _ | _ | _ | _ | j <;> simp at h <;> subst h <;> simp [ENode.isTransport] at ht
  applies m a h := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, ENode.apply.injEq, false_or] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨2, _, rfl, rfl, rfl⟩

theorem slBoxStep_tgtGrow (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record) :
    TgtGrow r (slBoxStep ops scale s t N r).1 :=
  TgtGrow.congr_left rfl (TgtGrow.pushExprs _ (slBox_tgtBlock _ _ _ _ _ _))

theorem slUnitBox_tgtGrow (r : Record) : TgtGrow r (slUnitBox ops r).1 :=
  TgtGrow.pushPlain _ (by simp [ENode.isPlain])

theorem slBoxOf_tgtGrow (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record) :
    TgtGrow r (slBoxOf ops scale s t N r).1 := by
  unfold slBoxOf
  split
  · exact slUnitBox_tgtGrow ops r
  · exact slBoxStep_tgtGrow ops scale s t N r

theorem slIdents_isPlain : ∀ (g : ℕ) (l : List ℕ), ∀ e ∈ slIdents g l, e.isPlain = true
  | _, [] => by simp [slIdents]
  | _, [q] => by simp [slIdents, ENode.isPlain]
  | g, q :: q' :: qs => by
      rw [slIdents]
      intro e he
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
      rcases he with rfl | he | rfl
      · rfl
      · exact slIdents_isPlain (g + 1) (q' :: qs) e he
      · rfl

theorem slRegroup_tgtGrow (cs : List (ℕ × Bool)) (rf : Record × BVForm) : TgtGrow rf.1 (slRegroup cs rf).1 := by
  unfold slRegroup
  split
  · exact TgtGrow.refl rf.1
  · refine TgtGrow.congr_left rfl (TgtGrow.pushPlain _ ?_)
    intro e he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (he | he) | rfl | rfl
    · exact slIdents_isPlain _ _ e he
    · exact slIdents_isPlain _ _ e he
    · rfl
    · rfl

theorem cupAtStep_tgtGrow (k p : ℕ) (rf : Record × BVForm) : TgtGrow rf.1 (cupAtStep k p rf).1 :=
  TgtGrow.pushPlain _ (by simp [cupNodes, ENode.isPlain])

theorem slCupChain_tgtGrow (ws : WordProgram) :
    ∀ (l : List (ℕ × ℕ × ℕ × Bool)) (rf : Record × BVForm), TgtGrow rf.1 (slCupChain ws l rf).1
  | [], rf => TgtGrow.refl rf.1
  | (_, _, _, _) :: rest, _ => (TgtGrow.congr_left rfl (cupAtStep_tgtGrow _ _ _)).trans (slCupChain_tgtGrow ws rest _)

theorem slStubCloses_tgtGrow :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (rf : Record × BVForm), TgtGrow rf.1 (slStubCloses l its rf).1
  | [], _, rf => TgtGrow.refl rf.1
  | (_, _, _) :: rest, _, _ => (TgtGrow.congr_left rfl (closeStep_tgtGrow _ _ _)).trans (slStubCloses_tgtGrow rest _ _)

theorem slRegroupOut_tgtGrow (V : List (ℕ × Bool)) :
    ∀ (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm), TgtGrow rf.1 (slRegroupOut V cf rf).1
  | none, rf => TgtGrow.refl rf.1
  | some _, rf => slRegroup_tgtGrow _ rf

/-- **The retirement of a closed tree grows the expressions with the shape for their targets.** -/
theorem slRetire_tgtGrow (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ) (stubs : List (ℕ × ℕ × Bool))
    (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm) :
    TgtGrow rf.1 (slRetire ops scale s t t₀ N stubs V nX cf rf).1 := by
  unfold slRetire
  dsimp only
  refine TgtGrow.back (slCloseItems_tgtGrow _ _ _) ?_
  refine TgtGrow.back (slRotItems_tgtGrow ops _ _) ?_
  refine TgtGrow.back (slJuxtStep_tgtGrow ops _ _) ?_
  refine TgtGrow.congr_right
    (r₂ := (slRegroupOut V cf (slCupChain rf.1.program _ (slRegroup _ (slBoxOf ops scale s t N rf.1)))).1) rfl ?_
  refine TgtGrow.back (slRegroupOut_tgtGrow _ _ _) ?_
  refine TgtGrow.back (slCupChain_tgtGrow _ _ _) ?_
  refine TgtGrow.back (slRegroup_tgtGrow _ _) ?_
  exact slBoxOf_tgtGrow ops scale s t N rf.1

/-! ## The move -/

/-- **The shaded doubled leaf read at `d` grows the expressions with the shape for their targets** (Lemma 14.9(b)
with Lemma 14.22 on records). -/
theorem shadedLeafOpAt_tgtGrow (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r r' : Record}
    {d : ℕ} (hop : shadedLeafOpAt ops test scale r d = some r') : TgtGrow r r' := by
  unfold shadedLeafOpAt at hop
  dsimp only at hop
  split at hop
  · exact absurd hop (by simp)
  · split at hop
    · split at hop
      · exact absurd hop (by simp)
      · simp only [Option.some.injEq] at hop
        subst hop
        refine TgtGrow.congr_right rfl ?_
        refine TgtGrow.back (slRetire_tgtGrow ops scale _ _ _ _ _ _ _ _ _) ?_
        refine TgtGrow.back (slRetire_tgtGrow ops scale _ _ _ _ _ _ _ _ _) ?_
        refine TgtGrow.back (slRotItems_tgtGrow ops _ _) ?_
        refine TgtGrow.back (slRotItems_tgtGrow ops _ _) ?_
        exact TgtGrow.of_exprs rfl
    · simp only [Option.some.injEq] at hop
      subst hop
      refine TgtGrow.congr_right rfl ?_
      refine TgtGrow.back (slStubCloses_tgtGrow _ _ _) ?_
      refine TgtGrow.back (slRotItems_tgtGrow ops _ _) ?_
      refine TgtGrow.back (slRetire_tgtGrow ops scale _ _ _ _ _ _ _ _ _) ?_
      refine TgtGrow.back (slRotItems_tgtGrow ops _ _) ?_
      refine TgtGrow.back (slRotItems_tgtGrow ops _ _) ?_
      exact TgtGrow.of_exprs rfl

section Clauses

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt'.dim ℂ}

/-- **The shaded doubled leaf keeps the shape of the expressions for their targets** (Lemma 14.9(b) with Lemma 14.22
on records). -/
theorem shadedLeafOp_moveSpecTgtShape (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) :
    MoveSpecTgtShape D K' Kt' letters' decs PM .shadedLeaf (shadedLeafOp ops test scale) :=
  moveSpecTgtShape_of_grow fun _ _ _ hop => shadedLeafOpAt_tgtGrow ops test scale hop

end Clauses

end SymPlGH.Paper.Section14Record
