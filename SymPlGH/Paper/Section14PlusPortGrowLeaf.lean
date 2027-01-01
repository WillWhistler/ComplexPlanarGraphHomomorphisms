module

public import SymPlGH.Paper.Section14PlusPortGrowSteps

/-!
# The local tensors in the ports at the shaded doubled leaf (Section 14.10, Lemma 14.43, (C1))

The steps on a node with its form of the shaded doubled leaf grow the expressions with bounded ports. The box of a
closed tree applies its scaled map to a base vector written just before it (`slBox_portBlock`); its form, and the
form of the number `n` of a box without legs, are bounded (`FormPort`: the map and the node are bounded nodes). The
regrouping of a box composes the map and the node of its form with identities, so it grows the expressions with
bounded ports when the form is bounded, and the regrouped form is bounded again (`slRegroup_port`); so do the cups of
the removed crossings (`slCupChain_port`). The juxtaposition, the rotations and the closings write no construction on
an earlier node. So the retirement of a closed tree (`slRetire_portGrow`) and the shaded doubled leaf
(`shadedLeafOpAt_portGrow`) grow the expressions with bounded ports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **A bounded form** in a list of nodes: its map and its node are bounded. -/
def FormPort (es : List ENode) (f : BVForm) : Prop := PortBound es f.map ∧ PortBound es f.node

theorem FormPort.append {es : List ENode} {f : BVForm} (h : FormPort es f) (l : List ENode) : FormPort (es ++ l) f :=
  ⟨h.1.append l, h.2.append l⟩

/-- A node of an appended block with no local tensor in its port when its earlier nodes have none, a composite in
particular, is bounded. -/
theorem portBound_block_zero {es l : List ENode} {k : ℕ} {e : ENode} (hk : l[k]? = some e)
    (h : ∀ env : ℕ → ℕ, e.portLocals env = 0) : PortBound (es ++ l) (es.length + k) :=
  portBound_block hk (by rw [h]; omega)

theorem slIdents_noC1 : ∀ (g : ℕ) (l : List ℕ), ∀ e ∈ slIdents g l, e.isC1 = false
  | _, [] => by simp [slIdents]
  | _, [q] => by simp [slIdents, ENode.isC1]
  | g, q :: q' :: qs => by
      rw [slIdents]
      intro e he
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
      rcases he with rfl | he | rfl
      · rfl
      · exact slIdents_noC1 (g + 1) (q' :: qs) e he
      · rfl

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-! ## The steps on a node with its form -/

theorem slRotItem_portGrow (x : ℕ × Bool) (rf : Record × BVForm) : PortGrow rf.1 (slRotItem ops x rf).1 :=
  PortGrow.congr_left rfl (PortGrow.pushExprs _ (rotateNodes_portBlock ops _ _ _ _))

theorem slRotItems_portGrow : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm), PortGrow rf.1 (slRotItems ops l rf).1
  | [], rf => PortGrow.refl rf.1
  | x :: xs, rf => (slRotItem_portGrow ops x rf).trans (slRotItems_portGrow xs _)

theorem closeStep_portGrow (i p : ℕ) (rf : Record × BVForm) : PortGrow rf.1 (closeStep i p rf).1 :=
  PortGrow.pushFree _ (by simp [ENode.isC1])

theorem slCloseItems_portGrow (i₀ : ℕ) :
    ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm), PortGrow rf.1 (slCloseItems i₀ l rf).1
  | [], rf => PortGrow.refl rf.1
  | _ :: xs, _ => (PortGrow.congr_left rfl (closeStep_portGrow _ _ _)).trans (slCloseItems_portGrow i₀ xs _)

theorem slJuxtStep_portGrow (f₂ : BVForm) (rf : Record × BVForm) : PortGrow rf.1 (slJuxtStep ops f₂ rf).1 :=
  PortGrow.congr_left rfl (PortGrow.pushExprs _ (juxtNodes_portBlock _ _ _ _ _ _ _))

/-- **The nodes of the box of a closed tree have bounded ports**: the application applies the scaled map of the box
to the base vector written first. -/
theorem slBox_portBlock (es : List ENode) (b pw c : ℕ) (t : RTree) (N : ℕ) :
    PortBlock es [.fixed b [] [pw], .detached t N, .scalar c (es.length + 1), .apply (es.length + 2) es.length] where
  applies j m a hj := by
    rcases j with _ | _ | _ | _ | j <;> simp at hj
    obtain ⟨-, rfl⟩ := hj
    exact portBound_block (k := 0) rfl (by simp [ENode.portLocals])
  comps j a b hj := by
    rcases j with _ | _ | _ | _ | j <;> simp at hj

/-- **The box of a closed tree** grows the expressions with bounded ports, and its form is bounded. -/
theorem slBoxStep_port (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record) :
    PortGrow r (slBoxStep ops scale s t N r).1 ∧
      FormPort (slBoxStep ops scale s t N r).1.exprs (slBoxStep ops scale s t N r).2 := by
  refine ⟨PortGrow.congr_left rfl (PortGrow.pushExprs _ (slBox_portBlock _ _ _ _ _ _)), ?_⟩
  simp only [slBoxStep, Record.pushExprs_eq]
  refine ⟨portBound_block (k := 2) rfl ?_, portBound_block_zero (k := 3) rfl fun _ => rfl⟩
  simp [ENode.portLocals, exprsPortLocals_block]

/-- **The number `n` as a box** grows the expressions with bounded ports, and its form is bounded. -/
theorem slUnitBox_port (r : Record) :
    PortGrow r (slUnitBox ops r).1 ∧ FormPort (slUnitBox ops r).1.exprs (slUnitBox ops r).2 := by
  refine ⟨PortGrow.pushFree _ (by simp [ENode.isC1]), ?_⟩
  simp only [slUnitBox, Record.pushExprs_eq]
  refine ⟨portBound_block (k := 1) rfl ?_, portBound_block (k := 3) rfl ?_⟩
  · simp [ENode.portLocals, exprsPortLocals_block_zero]
  · simp [ENode.portLocals, exprsPortLocals_block]

theorem slBoxOf_port (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record) :
    PortGrow r (slBoxOf ops scale s t N r).1 ∧
      FormPort (slBoxOf ops scale s t N r).1.exprs (slBoxOf ops scale s t N r).2 := by
  unfold slBoxOf
  split
  · exact slUnitBox_port ops r
  · exact slBoxStep_port ops scale s t N r

/-- **The regrouping of a box with a bounded form** grows the expressions with bounded ports, and the regrouped form
is bounded: the map and the node of the form are composed with identities. -/
theorem slRegroup_port (cs : List (ℕ × Bool)) (rf : Record × BVForm) (hf : FormPort rf.1.exprs rf.2) :
    PortGrow rf.1 (slRegroup cs rf).1 ∧ FormPort (slRegroup cs rf).1.exprs (slRegroup cs rf).2 := by
  unfold slRegroup
  split
  · exact ⟨PortGrow.refl rf.1, hf⟩
  dsimp only
  set g := rf.1.exprs.length with hg
  set A := slIdents g (slRegroupNodes rf.1.program cs).1
  set B := slIdents (g + A.length) (slRegroupNodes rf.1.program cs).1
  set C : List ENode := [.mcomp rf.2.map (g + A.length - 1), .mcomp rf.2.node (g + A.length + B.length - 1)]
  have hAB : ∀ e ∈ A ++ B, e.isC1 = false := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact slIdents_noC1 _ _ e he
    · exact slIdents_noC1 _ _ e he
  have hblock : PortBlock rf.1.exprs (A ++ B ++ C) := by
    refine (PortBlock.of_free _ hAB).append ⟨fun j m a hj => ?_, fun j a b hj => ?_⟩
    · rcases j with _ | _ | j <;> simp [C] at hj
    · rcases j with _ | _ | j <;> simp [C] at hj
      · obtain ⟨rfl, -⟩ := hj; exact (hf.1.append (A ++ B)).append C
      · obtain ⟨rfl, -⟩ := hj; exact (hf.2.append (A ++ B)).append C
  refine ⟨PortGrow.congr_left rfl (PortGrow.pushExprs _ hblock), ?_⟩
  rw [Record.pushExprs_eq]
  dsimp only
  have e₁ : g + A.length + B.length = rf.1.exprs.length + (A ++ B).length := by simp [hg]; omega
  have e₂ : g + A.length + B.length + 1 = rf.1.exprs.length + ((A ++ B).length + 1) := by simp [hg]; omega
  refine ⟨?_, ?_⟩
  · rw [e₁]
    exact portBound_block_zero (e := .mcomp rf.2.map (g + A.length - 1))
      (by rw [List.getElem?_append_right (by omega), Nat.sub_self]; rfl) fun _ => rfl
  · rw [e₂]
    exact portBound_block_zero (e := .mcomp rf.2.node (g + A.length + B.length - 1))
      (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl) fun _ => rfl

theorem cupAtStep_port (k p : ℕ) (rf : Record × BVForm) :
    PortGrow rf.1 (cupAtStep k p rf).1 ∧ FormPort (cupAtStep k p rf).1.exprs (cupAtStep k p rf).2 := by
  refine ⟨PortGrow.pushFree _ (by simp [cupNodes, ENode.isC1]), ?_⟩
  simp only [cupAtStep, closeForm, Record.pushExprs_eq]
  exact ⟨portBound_block_zero (k := 0) rfl fun _ => rfl, portBound_block_zero (k := 1) rfl fun _ => rfl⟩

/-- **The cups of the removed crossings** grow the expressions with bounded ports and keep the form bounded. -/
theorem slCupChain_port (ws : WordProgram) :
    ∀ (l : List (ℕ × ℕ × ℕ × Bool)) (rf : Record × BVForm), PortGrow rf.1 (slCupChain ws l rf).1 ∧
      (FormPort rf.1.exprs rf.2 → FormPort (slCupChain ws l rf).1.exprs (slCupChain ws l rf).2)
  | [], rf => ⟨PortGrow.refl rf.1, id⟩
  | (_, k, p, inv) :: rest, rf => by
      have h₁ := cupAtStep_port k (slNearNode rf.1.program p inv).1
        ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2)
      have h₂ := slCupChain_port ws rest (cupAtStep k (slNearNode rf.1.program p inv).1
        ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2))
      exact ⟨(PortGrow.congr_left rfl h₁.1).trans h₂.1, fun _ => h₂.2 h₁.2⟩

theorem slStubCloses_portGrow :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (rf : Record × BVForm), PortGrow rf.1 (slStubCloses l its rf).1
  | [], _, rf => PortGrow.refl rf.1
  | (_, _, _) :: rest, _, _ => (PortGrow.congr_left rfl (closeStep_portGrow _ _ _)).trans (slStubCloses_portGrow rest _ _)

theorem slRegroupOut_port (V : List (ℕ × Bool)) :
    ∀ (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm), FormPort rf.1.exprs rf.2 →
      PortGrow rf.1 (slRegroupOut V cf rf).1
  | none, rf, _ => PortGrow.refl rf.1
  | some _, rf, hf => (slRegroup_port _ rf hf).1

/-- **The retirement of a closed tree grows the expressions with bounded ports.** -/
theorem slRetire_portGrow (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ) (stubs : List (ℕ × ℕ × Bool))
    (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm) :
    PortGrow rf.1 (slRetire ops scale s t t₀ N stubs V nX cf rf).1 := by
  unfold slRetire
  dsimp only
  refine PortGrow.back (slCloseItems_portGrow _ _ _) ?_
  refine PortGrow.back (slRotItems_portGrow ops _ _) ?_
  refine PortGrow.back (slJuxtStep_portGrow ops _ _) ?_
  have hb := slBoxOf_port ops scale s t N rf.1
  have hg := slRegroup_port t₀.clearStubs.contour.reverse _ hb.2
  have hc := slCupChain_port rf.1.program (slStubCups rf.1.program t₀ stubs)
    (slRegroup t₀.clearStubs.contour.reverse (slBoxOf ops scale s t N rf.1))
  have ho := slRegroupOut_port V cf _ (hc.2 hg.2)
  exact PortGrow.congr_right rfl (((hb.1.trans hg.1).trans hc.1).trans ho)

/-! ## The move -/

/-- **The shaded doubled leaf read at `d` grows the expressions with bounded ports** (Lemma 14.9(b) with Lemma 14.16
on records). -/
theorem shadedLeafOpAt_portGrow (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r r' : Record}
    {d : ℕ} (hop : shadedLeafOpAt ops test scale r d = some r') : PortGrow r r' := by
  unfold shadedLeafOpAt at hop
  dsimp only at hop
  split at hop
  · exact absurd hop (by simp)
  · split at hop
    · split at hop
      · exact absurd hop (by simp)
      · simp only [Option.some.injEq] at hop
        subst hop
        refine PortGrow.congr_right rfl ?_
        refine PortGrow.back (slRetire_portGrow ops scale _ _ _ _ _ _ _ _ _) ?_
        refine PortGrow.back (slRetire_portGrow ops scale _ _ _ _ _ _ _ _ _) ?_
        refine PortGrow.back (slRotItems_portGrow ops _ _) ?_
        refine PortGrow.back (slRotItems_portGrow ops _ _) ?_
        exact PortGrow.of_exprs rfl
    · simp only [Option.some.injEq] at hop
      subst hop
      refine PortGrow.congr_right rfl ?_
      refine PortGrow.back (slStubCloses_portGrow _ _ _) ?_
      refine PortGrow.back (slRotItems_portGrow ops _ _) ?_
      refine PortGrow.back (slRetire_portGrow ops scale _ _ _ _ _ _ _ _ _) ?_
      refine PortGrow.back (slRotItems_portGrow ops _ _) ?_
      refine PortGrow.back (slRotItems_portGrow ops _ _) ?_
      exact PortGrow.of_exprs rfl

/-- **The shaded doubled leaf grows the expressions with bounded ports.** -/
theorem shadedLeafOp_portGrow (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r r' : Record}
    {d : ℕ} (hop : shadedLeafOp ops test scale r d = some r') : PortGrow r r' :=
  shadedLeafOpAt_portGrow ops test scale hop

end SymPlGH.Paper.Section14Record
