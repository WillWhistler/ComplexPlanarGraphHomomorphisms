module

public import SymPlGH.Paper.Section14RecordPlusRunsFormPipeSteps
public import SymPlGH.Paper.Section14RecordMoveShadedLeafOp

/-!
# The runs of the forms through the steps of the shaded doubled leaf (Lemma 14.22, Lemma 14.23, Lemma 14.40)

The steps of the pipeline of the shaded doubled leaf carry the runs of the map of a form against its node
(`FormStepX`): the regrouping of the box along the entries of the contour (`FormStepX.slRegroup`), the cups of the
removed crossings (`FormStepX.slCupChain`), the closings of a list of items against their duals
(`FormStepX.slCloseItems`) and of the removed crossings (`FormStepX.slStubCloses`). The box of a closed tree writes
a new form (`formStartX_slBoxOf`). A rotation by the letters of one item being a step (`SLRotSteps`), so are the
rotations by the letters of a list of items (`FormStepX.slRotItems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The map and the node of a form lie below the expressions. -/
def FormBelow (rf : Record × BVForm) : Prop := rf.2.map < rf.1.exprs.length ∧ rf.2.node < rf.1.exprs.length

theorem FormStartX.then {rf rf' : Record × BVForm} (h : FormStartX Cat K rf) (s : FormStepX Cat K rf rf') :
    FormStartX Cat K rf' := fun R hR hE hsh => by
  obtain ⟨hsh', hs⟩ := s.runs R hR hE hsh
  exact hs (h R (slExt_trans s.ext hR) hE hsh')

namespace FormStepX

/-- The near node of a crossing grows the program alone. -/
theorem near (p : ℕ) (inv : Bool) (rf : Record × BVForm) :
    FormStepX Cat K rf ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2) :=
  program' (slNearNode_grow rf.1.program p inv)

theorem closeStep_below (i p : ℕ) {rf : Record × BVForm} (h : FormBelow rf) :
    FormBelow (Section14Record.closeStep i p rf) := by
  unfold FormBelow Section14Record.closeStep
  simp [Record.pushExprs_exprs]

theorem cupAtStep_below (k p : ℕ) {rf : Record × BVForm} (h : FormBelow rf) :
    FormBelow (Section14Record.cupAtStep k p rf) := by
  unfold FormBelow Section14Record.cupAtStep closeForm
  simp [Record.pushExprs_exprs, cupNodes]

/-- **The closings of a list of items against their duals** are steps. -/
theorem slCloseItems (i₀ : ℕ) : ∀ (l : List (ℕ × Bool)) {rf : Record × BVForm}, FormBelow rf →
    FormStepX Cat K rf (Section14Record.slCloseItems i₀ l rf) ∧ FormBelow (Section14Record.slCloseItems i₀ l rf)
  | [], _, h => ⟨refl _, h⟩
  | x :: xs, rf, h => by
    simp only [Section14Record.slCloseItems]
    have h₀ := near (Cat := Cat) (K := K) x.1 x.2 rf
    have hb : FormBelow ({ rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 }, rf.2) := h
    have h₁ := closeStep (Cat := Cat) (K := K) (i₀ + slLetters rf.1.program xs) (slNearNode rf.1.program x.1 x.2).1
      hb.1 hb.2
    obtain ⟨h₂, hb₂⟩ := slCloseItems i₀ xs (closeStep_below (i₀ + slLetters rf.1.program xs)
      (slNearNode rf.1.program x.1 x.2).1 hb)
    exact ⟨h₀.trans (h₁.trans h₂), hb₂⟩

/-- **The closings of the removed crossings** are steps. -/
theorem slStubCloses : ∀ (cs : List (ℕ × ℕ × Bool)) (its : List RItem) {rf : Record × BVForm}, FormBelow rf →
    FormStepX Cat K rf ((Section14Record.slStubCloses cs its rf).1, (Section14Record.slStubCloses cs its rf).2.1) ∧
      FormBelow ((Section14Record.slStubCloses cs its rf).1, (Section14Record.slStubCloses cs its rf).2.1)
  | [], _, _, h => ⟨refl _, h⟩
  | (key, p, inv) :: rest, its, rf, h => by
    simp only [Section14Record.slStubCloses]
    have h₀ := near (Cat := Cat) (K := K) p inv rf
    have hb : FormBelow ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2) := h
    set i := slLetters rf.1.program ((its.takeWhile fun it => decide (it.key ≠ key)).map fun it =>
        ({ rf.1 with program := rf.1.program } : Record).slItemFlag it)
    have h₁ := closeStep (Cat := Cat) (K := K) i (slNearNode rf.1.program p inv).1 hb.1 hb.2
    obtain ⟨h₂, hb₂⟩ := slStubCloses rest (its.filter fun it => decide (it.key ≠ key))
      (closeStep_below i (slNearNode rf.1.program p inv).1 hb)
    exact ⟨h₀.trans (h₁.trans h₂), hb₂⟩

/-- **The cups of the removed crossings** are steps. -/
theorem slCupChain (ws : WordProgram) : ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) {rf : Record × BVForm}, FormBelow rf →
    FormStepX Cat K rf (Section14Record.slCupChain ws cs rf) ∧ FormBelow (Section14Record.slCupChain ws cs rf)
  | [], _, h => ⟨refl _, h⟩
  | (_, k, p, inv) :: rest, rf, h => by
    simp only [Section14Record.slCupChain]
    have h₀ := near (Cat := Cat) (K := K) p inv rf
    have hb : FormBelow ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2) := h
    have h₁ := cupAtStep (Cat := Cat) (K := K) k (slNearNode rf.1.program p inv).1 hb.1 hb.2
    obtain ⟨h₂, hb₂⟩ := slCupChain ws rest (cupAtStep_below k (slNearNode rf.1.program p inv).1 hb)
    exact ⟨h₀.trans (h₁.trans h₂), hb₂⟩

/-- **The regrouping of a box along a list of entries** is a step. -/
theorem slRegroup (cs : List (ℕ × Bool)) {rf : Record × BVForm} (h : FormBelow rf) :
    FormStepX Cat K rf (Section14Record.slRegroup cs rf) ∧ FormBelow (Section14Record.slRegroup cs rf) := by
  by_cases hcs : cs = []
  · have e : Section14Record.slRegroup cs rf = rf := by unfold Section14Record.slRegroup; rw [if_pos hcs]
    rw [e]; exact ⟨refl _, h⟩
  set qs := (slRegroupNodes rf.1.program cs).1 with hqs
  have hqne : qs ≠ [] := by
    intro h'; have := slRegroupNodes_fst_length rf.1.program cs; rw [← hqs, h'] at this
    exact hcs (List.length_eq_zero_iff.mp this.symm)
  obtain ⟨q₀, qs₀, hq₀⟩ := List.exists_cons_of_ne_nil hqne
  set r₁ : Record := { rf.1 with program := (slRegroupNodes rf.1.program cs).2 } with hr₁
  set g := r₁.exprs.length with hg
  set n₁ := (slIdents g qs).length with hn₁
  set n₂ := (slIdents (g + n₁) qs).length with hn₂
  have hn₁p : 0 < n₁ := by rw [hn₁, hq₀]; exact slIdents_length_pos g q₀ qs₀
  have hn₂p : 0 < n₂ := by rw [hn₂, hq₀]; exact slIdents_length_pos (g + n₁) q₀ qs₀
  set N : List ENode := slIdents g qs ++ slIdents (g + n₁) qs ++ [.mcomp rf.2.map (g + n₁ - 1),
    .mcomp rf.2.node (g + n₁ + n₂ - 1)] with hN
  have e : Section14Record.slRegroup cs rf =
      (r₁.pushExprs N, ⟨g + n₁ + n₂ + 1, rf.2.right, rf.2.left, g + n₁ + n₂⟩) := by
    unfold Section14Record.slRegroup; rw [if_neg hcs]
  rw [e]
  have hgl : g = rf.1.exprs.length := rfl
  have hlenN : N.length = n₁ + n₂ + 2 := by
    rw [hN]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  obtain ⟨hm0, hn0⟩ := h
  have hc : (r₁.pushExprs N).exprs[g + (n₁ + n₂ + 1)]? = some (.mcomp rf.2.node (g + n₁ + n₂ - 1)) := by
    refine pushExprs_getElem? r₁ N _ _ ?_
    rw [hN, List.getElem?_append_right (by simp [← hn₁, ← hn₂])]
    simp [← hn₁, ← hn₂]
  have hm : (r₁.pushExprs N).exprs[g + (n₁ + n₂)]? = some (.mcomp rf.2.map (g + n₁ - 1)) := by
    refine pushExprs_getElem? r₁ N _ _ ?_
    rw [hN, List.getElem?_append_right (by simp [← hn₁, ← hn₂])]
    simp [← hn₁, ← hn₂]
  have hA : ∀ i (e : ENode), (slIdents g qs)[i]? = some e → (r₁.pushExprs N).exprs[g + i]? = some e := by
    intro i e hi
    refine pushExprs_getElem? r₁ N _ _ ?_
    rw [hN, List.getElem?_append_left (by simp [← hn₁]; have := (List.getElem?_eq_some_iff.mp hi).1; omega),
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
    exact hi
  have hB : ∀ i (e : ENode), (slIdents (g + n₁) qs)[i]? = some e → (r₁.pushExprs N).exprs[g + n₁ + i]? = some e := by
    intro i e hi
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    rw [show g + n₁ + i = g + (n₁ + i) by omega]
    refine pushExprs_getElem? r₁ N _ _ ?_
    rw [hN, List.getElem?_append_left (by simp [← hn₁]; omega), List.getElem?_append_right (by omega)]
    have h' : n₁ + i - (slIdents g qs).length = i := by rw [← hn₁]; omega
    rw [h']; exact hi
  have hext : rf.1.Extends (r₁.pushExprs N) := by
    obtain ⟨more, hmore⟩ := slRegroupNodes_grow rf.1.program cs
    exact slExt_trans (r' := r₁) ⟨⟨more, hmore⟩, ⟨[], (List.append_nil _).symm⟩⟩ (pushExprs_extends_sl r₁ N)
  have hlenR : (r₁.pushExprs N).exprs.length = g + (n₁ + n₂ + 2) := by
    rw [Record.pushExprs_exprs, List.length_append, hlenN]
  refine ⟨⟨hext, fun R hR hE hsh => ?_⟩, by
    show g + n₁ + n₂ < _ ∧ g + n₁ + n₂ + 1 < _; rw [hlenR]; omega⟩
  have hRl := hR.length_le
  rw [hlenR] at hRl
  obtain ⟨hl₁, hp₁⟩ := plusAt_slIdents Cat K qs g hqne fun i e hi => hR.getElem?_mg (hA i e hi)
  obtain ⟨hl₂, hp₂⟩ := plusAt_slIdents Cat K qs (g + n₁) hqne fun i e hi => hR.getElem?_mg (hB i e hi)
  rw [← hn₁] at hl₁ hp₁
  rw [← hn₂] at hl₂ hp₂
  have hc' := hR.getElem?_mg hc
  have hm' := hR.getElem?_mg hm
  rw [show g + (n₁ + n₂ + 1) = g + n₁ + n₂ + 1 by omega] at hc'
  rw [show g + (n₁ + n₂) = g + n₁ + n₂ by omega] at hm'
  show Record.NoShOcc Cat K R (Record.nodeTagged Cat K R rf.2.node) ∧
    (Record.FormAtX Cat K R rf.2.map rf.2.node → Record.FormAtX Cat K R (g + n₁ + n₂) (g + n₁ + n₂ + 1))
  have hsh' : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (g + n₁ + n₂ + 1)) := hsh
  refine ⟨?_, fun H => formAtX_mcompIdents hE.toExpOK hqne hm' hc' (by omega) (by omega) (by omega) (by omega)
    hp₁ hp₂ hl₁ hl₂ H hsh'⟩
  obtain ⟨s, t, hl, -⟩ := hE.typed rf.2.node (by omega)
  obtain ⟨-, hp⟩ := plusAt_mcomp_sl Cat K hE.typed hc' (by omega) (by omega) (hE.plusAt hl) hp₂ hl hl₂
  have := hsh'
  rw [nodeTagged_eq_of_plusAt hp] at this
  exact this.comp_left

end FormStepX

/-! ## The boxes -/

/-- **The box of a closed tree with a leg writes a new form.** -/
theorem formStartX_slBoxStep {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record) :
    FormStartX Cat K (slBoxStep ops scale s t N r) ∧ FormBelow (slBoxStep ops scale s t N r) ∧
      r.Extends (slBoxStep ops scale s t N r).1 := by
  set r₁ : Record := { r with program := r.program ++ [.letter (K.wire N).1 (K.wire N).2] } with hr₁
  set n := r.exprs.length with hn
  set L : List ENode := [.fixed (ops.baseTag N) [] [r.program.length], .detached t N, .scalar (scale N) (n + 1),
    .apply (n + 2) n] with hL
  have e : slBoxStep ops scale s t N r =
      (r₁.pushExprs L, ⟨n + 3, if s then some N else none, if s then none else some N, n + 2⟩) := rfl
  have hlen : (r₁.pushExprs L).exprs.length = n + 4 := by
    rw [Record.pushExprs_exprs]; simp [hL]; rfl
  rw [e]
  refine ⟨fun R hR hE hsh => ?_, by show n + 2 < _ ∧ n + 3 < _; rw [hlen]; omega,
    slExt_trans (r' := r₁) ⟨⟨_, rfl⟩, ⟨[], (List.append_nil _).symm⟩⟩ (pushExprs_extends_sl r₁ L)⟩
  have g : ∀ i (e : ENode), L[i]? = some e → R.exprs[n + i]? = some e := fun i e hi =>
    hR.getElem?_mg (pushExprs_getElem? r₁ L i e hi)
  exact formAtX_box hE.toExpOK (g 0 _ rfl) (g 1 _ rfl) (g 2 _ rfl) (g 3 _ rfl) hE.pos hsh

/-- **The box of a closed tree with no legs writes a new form.** -/
theorem formStartX_slUnitBox {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (r : Record) :
    FormStartX Cat K (slUnitBox ops r) ∧ FormBelow (slUnitBox ops r) ∧ r.Extends (slUnitBox ops r).1 := by
  set n := r.exprs.length with hn
  set L : List ENode := [.fixed ops.unitTag [] [], .scalar ops.qConst n, .fixed ops.unitTag [] [],
    .scalar ops.qConst (n + 2)] with hL
  have e : slUnitBox ops r = (r.pushExprs L, ⟨n + 3, none, none, n + 1⟩) := rfl
  have hlen : (r.pushExprs L).exprs.length = n + 4 := by
    rw [Record.pushExprs_exprs]; simp [hL]; rfl
  rw [e]
  refine ⟨fun R hR hE _ => ?_, by show n + 1 < _ ∧ n + 3 < _; rw [hlen]; omega, pushExprs_extends_sl r L⟩
  have g : ∀ i (e : ENode), L[i]? = some e → R.exprs[n + i]? = some e := fun i e hi =>
    hR.getElem?_mg (pushExprs_getElem? r L i e hi)
  exact formAtX_unitBox hE.toExpOK (g 0 _ rfl) (g 1 _ rfl) (g 2 _ rfl) (g 3 _ rfl) hE.pos

/-- **The box of a closed tree writes a new form.** -/
theorem formStartX_slBoxOf {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) (r : Record) :
    FormStartX Cat K (slBoxOf ops scale s t N r) ∧ FormBelow (slBoxOf ops scale s t N r) ∧
      r.Extends (slBoxOf ops scale s t N r).1 := by
  unfold slBoxOf
  split
  · exact formStartX_slUnitBox ops r
  · exact formStartX_slBoxStep ops scale s t N r

/-! ## The rotations -/

section Rot

variable {Kt : OpenKit} {letters : List ℕ} {Gen : NVal → Prop}

variable (Cat K) in
/-- **A rotation by the letters of one item is a step of the runs of the form.** -/
def SLRotSteps {bank : Bool → ℕ → Prop} (ops : KitFormOps K Kt letters bank Gen) : Prop :=
  ∀ (x : ℕ × Bool) (rf : Record × BVForm), FormBelow rf → x.1 < rf.1.program.length →
    FormStepX Cat K rf (slRotItem ops x rf)

theorem slRotItem_below {bank : Bool → ℕ → Prop} (ops : KitFormOps K Kt letters bank Gen) (x : ℕ × Bool)
    (rf : Record × BVForm) : FormBelow (slRotItem ops x rf) := by
  unfold FormBelow slRotItem rotateForm
  simp [Record.pushExprs_exprs, rotateNodes]

theorem slRotItem_program {bank : Bool → ℕ → Prop} (ops : KitFormOps K Kt letters bank Gen) (x : ℕ × Bool)
    (rf : Record × BVForm) : rf.1.program.length ≤ (slRotItem ops x rf).1.program.length := by
  unfold slRotItem
  rw [Record.pushExprs_program]
  exact slNearNode_length_le rf.1.program x.1 x.2

namespace FormStepX

/-- **The rotations by the letters of a list of items** are steps. -/
theorem slRotItems {bank : Bool → ℕ → Prop} {ops : KitFormOps K Kt letters bank Gen} (hrot : SLRotSteps Cat K ops) :
    ∀ (l : List (ℕ × Bool)) {rf : Record × BVForm}, FormBelow rf → (∀ x ∈ l, x.1 < rf.1.program.length) →
      FormStepX Cat K rf (Section14Record.slRotItems ops l rf) ∧ FormBelow (Section14Record.slRotItems ops l rf)
  | [], _, h, _ => ⟨refl _, h⟩
  | x :: xs, rf, h, hl => by
    have h₁ := hrot x rf h (hl x List.mem_cons_self)
    obtain ⟨h₂, hb⟩ := slRotItems hrot xs (slRotItem_below ops x rf)
      (fun y hy => lt_of_lt_of_le (hl y (List.mem_cons_of_mem _ hy)) (slRotItem_program ops x rf))
    exact ⟨h₁.trans h₂, hb⟩

end FormStepX

end Rot

end SymPlGH.Paper.Section14Record
