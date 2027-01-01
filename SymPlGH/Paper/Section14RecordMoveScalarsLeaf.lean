module

public import SymPlGH.Paper.Section14RecordMoveScalarsGrow
public import SymPlGH.Paper.Section14RecordMoveShadedLeafOp

/-!
# The fixed scalars written by the shaded doubled leaf (proof of Lemma 14.23)

The steps on a node with its form of the shaded doubled leaf grow the expressions below a bound of the fixed scalars
of the operations of the kit on forms and of the scalars of the boxes: the rotations by items (`slRotItems`), the
closings (`closeStep`, `slCloseItems`, `slStubCloses`), the juxtaposition (`slJuxtStep`), the boxes of the closed
trees (`slBoxStep` with the fixed scalar `scale N` of its wire, `slUnitBox` with the number of colours), the
regrouping of the items of a box (`slRegroup`) and the cups of the removed crossings (`slCupChain`); so does the
retirement of a closed tree (`slRetire`). So the shaded doubled leaf writes no new fixed scalar beyond such a bound
(`shadedLeafOp_scalars`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {m : ℕ}

/-! ## The steps on a node with its form -/

theorem slRotItem_grow (hm : ∀ R L Q, ops.rotConst R L Q < m) (x : ℕ × Bool) (rf : Record × BVForm) :
    ExprsGrow m rf.1 (slRotItem ops x rf).1 :=
  ExprsGrow.congr_left rfl (ExprsGrow.pushExprs _ (rotateNodes_scalarsBelow ops hm _ _ _ _))

theorem slRotItems_grow (hm : ∀ R L Q, ops.rotConst R L Q < m) :
    ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm), ExprsGrow m rf.1 (slRotItems ops l rf).1
  | [], rf => ExprsGrow.refl m rf.1
  | x :: xs, rf => (slRotItem_grow ops hm x rf).trans (slRotItems_grow hm xs _)

theorem closeStep_grow (i p : ℕ) (rf : Record × BVForm) : ExprsGrow m rf.1 (closeStep i p rf).1 :=
  ExprsGrow.pushExprs _ (by simp [scalarsBelow_cons])

theorem slCloseItems_grow (i₀ : ℕ) :
    ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm), ExprsGrow m rf.1 (slCloseItems i₀ l rf).1
  | [], rf => ExprsGrow.refl m rf.1
  | _ :: xs, _ => (ExprsGrow.congr_left rfl (closeStep_grow _ _ _)).trans (slCloseItems_grow i₀ xs _)

theorem slJuxtStep_grow (hg : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ < m) (f₂ : BVForm)
    (rf : Record × BVForm) : ExprsGrow m rf.1 (slJuxtStep ops f₂ rf).1 := by
  refine ExprsGrow.congr_left rfl (ExprsGrow.pushExprs _ ?_)
  refine scalarsBelow_append.2 ⟨?_, juxtNodes_scalarsBelow _ _ _ _ _ (hg _ _ _ _)⟩
  simp [scalarsBelow_cons]

theorem slBoxStep_grow (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (hN : scale N < m) (r : Record) :
    ExprsGrow m r (slBoxStep ops scale s t N r).1 := by
  refine ExprsGrow.congr_left rfl (ExprsGrow.pushExprs _ ?_)
  simp only [scalarsBelow_cons, scalarsBelow_nil, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro c a hea <;> simp only [reduceCtorEq, ENode.scalar.injEq] at hea
  rw [← hea.1]; exact hN

theorem slUnitBox_grow (hq : ops.qConst < m) (r : Record) : ExprsGrow m r (slUnitBox ops r).1 := by
  refine ExprsGrow.pushExprs _ ?_
  simp only [scalarsBelow_cons, scalarsBelow_nil, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro c a hea <;> simp only [reduceCtorEq, ENode.scalar.injEq] at hea
  · rw [← hea.1]; exact hq
  · rw [← hea.1]; exact hq

theorem slBoxOf_grow (hq : ops.qConst < m) (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (hN : scale N < m)
    (r : Record) : ExprsGrow m r (slBoxOf ops scale s t N r).1 := by
  unfold slBoxOf
  split
  · exact slUnitBox_grow ops hq r
  · exact slBoxStep_grow ops scale s t N hN r

theorem slIdents_scalarsBelow (m : ℕ) : ∀ (g : ℕ) (l : List ℕ), ScalarsBelow m (slIdents g l)
  | _, [] => by simp [slIdents]
  | _, [q] => by simp [slIdents, scalarsBelow_cons]
  | g, q :: q' :: qs => by
      rw [slIdents]
      refine scalarsBelow_cons.2 ⟨by simp, scalarsBelow_append.2 ⟨slIdents_scalarsBelow m (g + 1) (q' :: qs), ?_⟩⟩
      simp [scalarsBelow_cons]

theorem slRegroup_grow (cs : List (ℕ × Bool)) (rf : Record × BVForm) : ExprsGrow m rf.1 (slRegroup cs rf).1 := by
  unfold slRegroup
  split
  · exact ExprsGrow.refl m rf.1
  · refine ExprsGrow.congr_left rfl (ExprsGrow.pushExprs _ ?_)
    refine scalarsBelow_append.2 ⟨scalarsBelow_append.2 ⟨slIdents_scalarsBelow m _ _, slIdents_scalarsBelow m _ _⟩, ?_⟩
    simp [scalarsBelow_cons]

theorem cupAtStep_grow (k p : ℕ) (rf : Record × BVForm) : ExprsGrow m rf.1 (cupAtStep k p rf).1 :=
  ExprsGrow.pushExprs _ (by simp [cupNodes, scalarsBelow_cons])

theorem slCupChain_grow (ws : WordProgram) :
    ∀ (l : List (ℕ × ℕ × ℕ × Bool)) (rf : Record × BVForm), ExprsGrow m rf.1 (slCupChain ws l rf).1
  | [], rf => ExprsGrow.refl m rf.1
  | (_, _, _, _) :: rest, _ => (ExprsGrow.congr_left rfl (cupAtStep_grow _ _ _)).trans (slCupChain_grow ws rest _)

theorem slStubCloses_grow :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (rf : Record × BVForm), ExprsGrow m rf.1 (slStubCloses l its rf).1
  | [], _, rf => ExprsGrow.refl m rf.1
  | (_, _, _) :: rest, _, _ => (ExprsGrow.congr_left rfl (closeStep_grow _ _ _)).trans (slStubCloses_grow rest _ _)

theorem slRegroupOut_grow (V : List (ℕ × Bool)) :
    ∀ (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm), ExprsGrow m rf.1 (slRegroupOut V cf rf).1
  | none, rf => ExprsGrow.refl m rf.1
  | some _, rf => slRegroup_grow _ rf

/-- **The retirement of a closed tree grows the expressions** below a bound of the fixed scalars of the operations of
the kit on forms and of the scalar of the wire of its box. -/
theorem slRetire_grow (hc : ops.ConstsBelow m) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ) (hN : scale N < m)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
    (rf : Record × BVForm) : ExprsGrow m rf.1 (slRetire ops scale s t t₀ N stubs V nX cf rf).1 := by
  unfold slRetire
  dsimp only
  refine ExprsGrow.back (slCloseItems_grow _ _ _) ?_
  refine ExprsGrow.back (slRotItems_grow ops hc.rot _ _) ?_
  refine ExprsGrow.back (slJuxtStep_grow ops hc.gather _ _) ?_
  refine ExprsGrow.congr_right
    (r₂ := (slRegroupOut V cf (slCupChain rf.1.program _ (slRegroup _ (slBoxOf ops scale s t N rf.1)))).1) rfl ?_
  refine ExprsGrow.back (slRegroupOut_grow _ _ _) ?_
  refine ExprsGrow.back (slCupChain_grow _ _ _) ?_
  refine ExprsGrow.back (slRegroup_grow _ _) ?_
  exact slBoxOf_grow ops hc.q scale s t N hN rf.1

/-! ## The move -/

/-- **The shaded doubled leaf grows the expressions** below a bound of the fixed scalars of the operations of the kit
on forms and of the scalars of the wires the box test returns. -/
theorem shadedLeafOpAt_grow (hc : ops.ConstsBelow m) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale : ℕ → ℕ) (hs : ∀ y N, test y = some N → scale N < m) {r r' : Record} {d : ℕ}
    (hop : shadedLeafOpAt ops test scale r d = some r') : ExprsGrow m r r' := by
  unfold shadedLeafOpAt at hop
  dsimp only at hop
  split at hop
  · exact absurd hop (by simp)
  · next N hN =>
      split at hop
      · split at hop
        · exact absurd hop (by simp)
        · next N' hN' =>
            simp only [Option.some.injEq] at hop
            subst hop
            refine ExprsGrow.congr_right rfl ?_
            refine ExprsGrow.back (slRetire_grow ops hc scale _ _ _ N' (hs _ _ hN') _ _ _ _ _) ?_
            refine ExprsGrow.back (slRetire_grow ops hc scale _ _ _ N (hs _ _ hN) _ _ _ _ _) ?_
            refine ExprsGrow.back (slRotItems_grow ops hc.rot _ _) ?_
            refine ExprsGrow.back (slRotItems_grow ops hc.rot _ _) ?_
            exact ExprsGrow.of_exprs rfl
      · simp only [Option.some.injEq] at hop
        subst hop
        refine ExprsGrow.congr_right rfl ?_
        refine ExprsGrow.back (slStubCloses_grow _ _ _) ?_
        refine ExprsGrow.back (slRotItems_grow ops hc.rot _ _) ?_
        refine ExprsGrow.back (slRetire_grow ops hc scale _ _ _ N (hs _ _ hN) _ _ _ _ _) ?_
        refine ExprsGrow.back (slRotItems_grow ops hc.rot _ _) ?_
        refine ExprsGrow.back (slRotItems_grow ops hc.rot _ _) ?_
        exact ExprsGrow.of_exprs rfl

section Clauses

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt'.dim ℂ}

/-- **The shaded doubled leaf writes no new fixed scalar beyond `m`** (proof of Lemma 14.23) when the fixed scalars of
the operations of the kit on forms and the scalars of the wires the box test returns lie below `m`. -/
theorem shadedLeafOp_scalars (hc : ops.ConstsBelow m) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale : ℕ → ℕ) (hs : ∀ y N, test y = some N → scale N < m) :
    MoveSpecScalars D K' Kt' letters' decs PM .shadedLeaf (shadedLeafOp ops test scale) m :=
  moveSpecScalars_of_grow fun _ _ _ hop => shadedLeafOpAt_grow ops hc test scale hs hop

end Clauses

end SymPlGH.Paper.Section14Record
