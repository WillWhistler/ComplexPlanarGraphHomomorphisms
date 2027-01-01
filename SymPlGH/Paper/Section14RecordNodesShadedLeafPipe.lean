module

public import SymPlGH.Paper.Section14RecordNodesShadedPipe
public import SymPlGH.Paper.Section14RecordMoveShadedLeafOp

/-!
# The duals written by the operations of the shaded doubled leaf on contents (Lemma 14.39 (b))

The operations of the shaded doubled leaf on a content with its form write to the program only letters and duals of
single nodes (`ProgAdds`): the node of the near side of an item (`slNearNode`), so the rotations, the closings, the
cups of the removed crossings and the regroupings of a box by the duals of the nodes of their items
(`slRotItems_progAdds`, `slCloseItems_progAdds`, `slCupChain_progAdds`, `slRegroup_progAdds`), the box and the
juxtaposition only letters (`slBoxOf_progAdds`, `slJuxtStep_progAdds`); so the retirement of a closed tree writes the
duals of the nodes of the entries of its contour, of its removed crossings and of its output list
(`slRetire_progAdds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem slNearNode_progAdds (ws : WordProgram) (p : ℕ) (inv : Bool) :
    ProgAdds ws (slNearNode ws p inv).2 fun a => a = p := by
  unfold slNearNode
  split
  · exact ProgAdds.refl _
  · exact ProgAdds.dual _ p rfl

section Ops

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem slRotItem_progAdds (x : ℕ × Bool) (rf : Record × BVForm) :
    ProgAdds rf.1.program (slRotItem ops x rf).1.program fun a => a = x.1 := by
  unfold slRotItem
  simp only [Record.pushExprs_program]
  exact slNearNode_progAdds _ _ _

theorem slRotItems_progAdds : ∀ (xs : List (ℕ × Bool)) (rf : Record × BVForm),
    ProgAdds rf.1.program (slRotItems ops xs rf).1.program fun a => ∃ x ∈ xs, x.1 = a
  | [], rf => ProgAdds.refl _
  | x :: xs, rf => by
    simp only [slRotItems]
    exact ((slRotItem_progAdds ops x rf).mono fun a ha => ⟨x, List.mem_cons_self, ha.symm⟩).trans
      ((slRotItems_progAdds xs _).mono fun a ⟨y, hy, h⟩ => ⟨y, List.mem_cons_of_mem _ hy, h⟩)

theorem slCloseItems_progAdds (i₀ : ℕ) : ∀ (xs : List (ℕ × Bool)) (rf : Record × BVForm),
    ProgAdds rf.1.program (slCloseItems i₀ xs rf).1.program fun a => ∃ x ∈ xs, x.1 = a
  | [], rf => ProgAdds.refl _
  | x :: xs, rf => by
    simp only [slCloseItems]
    refine ((slNearNode_progAdds rf.1.program x.1 x.2).mono fun a ha => ⟨x, List.mem_cons_self, ha.symm⟩).trans ?_
    have h := (slCloseItems_progAdds i₀ xs (closeStep (i₀ + slLetters rf.1.program xs)
      (slNearNode rf.1.program x.1 x.2).1 ({ rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 }, rf.2))).mono
      (S' := fun a => ∃ y ∈ x :: xs, y.1 = a) fun a ⟨y, hy, h⟩ => ⟨y, List.mem_cons_of_mem _ hy, h⟩
    simpa [closeStep, Record.pushExprs_program] using h

theorem slCupChain_progAdds (ws : WordProgram) : ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) (rf : Record × BVForm),
    ProgAdds rf.1.program (slCupChain ws cs rf).1.program fun a => ∃ c ∈ cs, c.2.2.1 = a
  | [], rf => ProgAdds.refl _
  | (i, k, p, inv) :: rest, rf => by
    simp only [slCupChain]
    refine ((slNearNode_progAdds rf.1.program p inv).mono
      fun a ha => ⟨(i, k, p, inv), List.mem_cons_self, ha.symm⟩).trans ?_
    have h := (slCupChain_progAdds ws rest (cupAtStep k (slNearNode rf.1.program p inv).1
      ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2))).mono
      (S' := fun a => ∃ c ∈ (i, k, p, inv) :: rest, c.2.2.1 = a) fun a ⟨c, hc, h⟩ => ⟨c, List.mem_cons_of_mem _ hc, h⟩
    simpa [cupAtStep, Record.pushExprs_program] using h

theorem slRegroupNodes_progAdds : ∀ (ws : WordProgram) (cs : List (ℕ × Bool)),
    ProgAdds ws (slRegroupNodes ws cs).2 fun a => ∃ x ∈ cs, x.1 = a
  | ws, [] => ProgAdds.refl _
  | ws, x :: xs => by
    simp only [slRegroupNodes]
    exact ((slNearNode_progAdds ws x.1 x.2).mono fun a ha => ⟨x, List.mem_cons_self, ha.symm⟩).trans
      ((slRegroupNodes_progAdds _ xs).mono fun a ⟨y, hy, h⟩ => ⟨y, List.mem_cons_of_mem _ hy, h⟩)

theorem slRegroup_progAdds (cs : List (ℕ × Bool)) (rf : Record × BVForm) :
    ProgAdds rf.1.program (slRegroup cs rf).1.program fun a => ∃ x ∈ cs, x.1 = a := by
  unfold slRegroup
  split
  · exact ProgAdds.refl _
  · simpa [Record.pushExprs_program] using slRegroupNodes_progAdds rf.1.program cs

theorem slRegroupOut_progAdds (V : List (ℕ × Bool)) (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm) :
    ProgAdds rf.1.program (slRegroupOut V cf rf).1.program fun a =>
      (∃ C, cf = some C ∧ ∃ x ∈ C, x.1 = a) ∨ ∃ x ∈ V, x.1 = a := by
  cases cf with
  | none => exact ProgAdds.refl _
  | some C =>
    refine (slRegroup_progAdds _ rf).mono fun a ⟨x, hx, h⟩ => ?_
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact .inl ⟨C, rfl, y, hy, h⟩
    · exact .inr ⟨x, List.mem_reverse.mp hx, h⟩

theorem slBoxOf_progAdds (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record) {S : ℕ → Prop} :
    ProgAdds r.program (slBoxOf ops scale s t N r).1.program S := by
  unfold slBoxOf
  split
  · simpa [slUnitBox, Record.pushExprs_program] using ProgAdds.refl (S := S) r.program
  · simpa [slBoxStep, Record.pushExprs_program] using ProgAdds.letter (S := S) r.program _ _

theorem slJuxtStep_progAdds (f₂ : BVForm) (rf : Record × BVForm) {S : ℕ → Prop} :
    ProgAdds rf.1.program (slJuxtStep ops f₂ rf).1.program S := by
  unfold slJuxtStep
  simp only [Record.pushExprs_program]
  refine ⟨_, rfl, fun w hw => ?_⟩
  simp only [slWireNodes, List.mem_map] at hw
  obtain ⟨b, -, rfl⟩ := hw
  exact ⟨fun a b h => (by cases h), fun a h => (by cases h)⟩

theorem slRotItems_true : ∀ (qs : List ℕ) (rf : Record × BVForm),
    (slRotItems ops (qs.map fun q => (q, true)) rf).1.program = rf.1.program
  | [], rf => rfl
  | q :: qs, rf => by
    simp only [List.map_cons, slRotItems]
    rw [slRotItems_true qs]
    simp [slRotItem, slNearNode, Record.pushExprs_program]

theorem slCloseItems_true (i₀ : ℕ) : ∀ (qs : List ℕ) (rf : Record × BVForm),
    (slCloseItems i₀ (qs.map fun q => (q, true)) rf).1.program = rf.1.program
  | [], rf => rfl
  | q :: qs, rf => by
    simp only [List.map_cons, slCloseItems]
    rw [slCloseItems_true i₀ qs]
    simp [slNearNode, closeStep, Record.pushExprs_program]

/-- **The retirement of a closed tree** writes letters and the duals of the nodes of the entries of the contour of the
tree before its normal form without its removed crossings, of the removed crossings, of the output list and of the
block `V`. -/
theorem slRetire_progAdds (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ) (stubs : List (ℕ × ℕ × Bool))
    (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm) :
    ProgAdds rf.1.program (slRetire ops scale s t t₀ N stubs V nX cf rf).1.program fun a =>
      (∃ x ∈ t₀.clearStubs.contour, x.1 = a) ∨ (∃ x ∈ stubs, x.2.1 = a) ∨
        (∃ C, cf = some C ∧ ∃ x ∈ C, x.1 = a) ∨ ∃ x ∈ V, x.1 = a := by
  unfold slRetire
  simp only
  rw [slCloseItems_true, slRotItems_true]
  have h₁ := slBoxOf_progAdds ops scale s t N rf.1 (S := fun a =>
      (∃ x ∈ t₀.clearStubs.contour, x.1 = a) ∨ (∃ x ∈ stubs, x.2.1 = a) ∨
        (∃ C, cf = some C ∧ ∃ x ∈ C, x.1 = a) ∨ ∃ x ∈ V, x.1 = a)
  have h₃ := fun (rf' : Record × BVForm) => (slCupChain_progAdds rf.1.program
    (slStubCups rf.1.program t₀ stubs) rf').mono (S' := fun a =>
      (∃ x ∈ t₀.clearStubs.contour, x.1 = a) ∨ (∃ x ∈ stubs, x.2.1 = a) ∨
        (∃ C, cf = some C ∧ ∃ x ∈ C, x.1 = a) ∨ ∃ x ∈ V, x.1 = a) fun a ⟨c, hc, h⟩ => by
    unfold slStubCups at hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    have hx' := (List.mem_filter.mp ((List.mergeSort_perm _ _).subset hx)).1
    exact .inr (.inl ⟨x, hx', h⟩)
  have h₄ := fun (rf' : Record × BVForm) => (slRegroupOut_progAdds V cf rf').mono (S' := fun a =>
      (∃ x ∈ t₀.clearStubs.contour, x.1 = a) ∨ (∃ x ∈ stubs, x.2.1 = a) ∨
        (∃ C, cf = some C ∧ ∃ x ∈ C, x.1 = a) ∨ ∃ x ∈ V, x.1 = a) fun a ha => by
    rcases ha with ha | ha
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ha))
  exact h₁.trans (((slRegroup_progAdds _ _).mono fun a ⟨x, hx, h⟩ => .inl ⟨x, List.mem_reverse.mp hx, h⟩).trans
    ((h₃ _).trans ((h₄ _).trans
    (((slRegroupNodes_progAdds _ V).mono fun a ha => .inr (.inr (.inr ha))).trans
    (slJuxtStep_progAdds ops _ _)))))

theorem slStubCloses_progAdds : ∀ (st : List (ℕ × ℕ × Bool)) (its : List RItem) (rf : Record × BVForm),
    ProgAdds rf.1.program (slStubCloses st its rf).1.program fun a => ∃ x ∈ st, x.2.1 = a
  | [], its, rf => ProgAdds.refl _
  | (key, p, inv) :: rest, its, rf => by
    simp only [slStubCloses]
    refine ((slNearNode_progAdds rf.1.program p inv).mono
      fun a ha => ⟨(key, p, inv), List.mem_cons_self, ha.symm⟩).trans ?_
    have h := (slStubCloses_progAdds rest (its.filter fun it => decide (it.key ≠ key))
      (closeStep (slLetters rf.1.program ((its.takeWhile fun it => decide (it.key ≠ key)).map fun it =>
        ({ rf.1 with program := rf.1.program } : Record).slItemFlag it)) (slNearNode rf.1.program p inv).1
        ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2))).mono
      (S' := fun a => ∃ x ∈ (key, p, inv) :: rest, x.2.1 = a) fun a ⟨c, hc, h⟩ => ⟨c, List.mem_cons_of_mem _ hc, h⟩
    simpa [closeStep, Record.pushExprs_program] using h

end Ops

end SymPlGH.Paper.Section14Record
