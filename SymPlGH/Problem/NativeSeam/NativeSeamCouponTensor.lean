module

public import SymPlGH.Core.Finite.FinitePinnedAssignmentSum
public import SymPlGH.Problem.NativeSeam.NativeSeamLocalWeight
public import SymPlGH.Problem.NativeSeam.NativeSeamPieceReindex
public import SymPlGH.Problem.NativeSeam.NativeSeamRosterNames
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedPins

/-!
# Boundary values of individual sewn coupons

A shared colouring fixes the actual named sockets of each coupon.
Summing its private colours gives the ordered tensor on precisely
those sockets, with the original edge and vertex mark weights.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamGraph

open scoped Classical BigOperators

private def FitsPins {V X : Type} (pin : V → Option X) (a : V → X) : Prop :=
  ∀ v x, x ∈ pin v → a v = x

private def fillPins {V X : Type} (pin : V → Option X)
    (free : {v // pin v = none} → X) (v : V) : X :=
  if h : pin v = none then free ⟨v,h⟩
  else (pin v).get (Option.isSome_iff_ne_none.mpr h)

private theorem fillPins_some {V X : Type} {pin : V → Option X}
    (free : {v // pin v = none} → X) {v : V} {x : X} (hit : pin v = some x) :
    fillPins pin free v = x := by
  rw [fillPins,dite_eq_right (by rw [hit]; exact Option.some_ne_none _)]
  exact Option.get_of_eq_some _ hit

private def pinChart {V X : Type} (pin : V → Option X) :
    ({v // pin v = none} → X) ≃ {a : V → X // FitsPins pin a} where
  toFun free := ⟨fillPins pin free,by
    intro v x hit
    have exactPin : pin v = some x := by simpa only [Option.mem_def] using hit
    exact fillPins_some free exactPin⟩
  invFun a v := a.val v.val
  left_inv free := by
    funext v
    change fillPins pin free v.val = free v
    rw [fillPins,dite_eq_left v.property]
  right_inv a := by
    apply Subtype.ext
    funext v
    change fillPins pin (fun w => a.val w.val) v = a.val v
    cases h : pin v with
    | none => rw [fillPins,dite_eq_left h]
    | some x =>
        have eq := a.property v x (by simp [h])
        exact (fillPins_some _ h).trans eq.symm

private theorem prod_pinnedMarks {V X F K : Type} [Fintype V] [DecidableEq X] [CommSemiring K]
    (read : F → X → K) (marks : V → List F) (pin : V → Option X) (a : V → X) :
    (∏ v, pinnedMarkWeight read (marks v) (pin v) (a v)) =
      if FitsPins pin a then ∏ v, ((marks v).map fun i => read i (a v)).prod else 0 := by
  classical
  by_cases fits : FitsPins pin a
  · rw [ite_eq_left fits]
    exact Finset.prod_congr rfl fun v _ => ite_eq_left (fits v)
  · rw [ite_eq_right fits]
    unfold FitsPins at fits
    push Not at fits
    obtain ⟨v,x,hit,wrong⟩ := fits
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    exact ite_eq_right (fun read => wrong (read x hit))

variable {l r : ℕ} {P : Presentation l r} {C Wire : Type} {Port : C → Type}
    (A : NativeSeamGraph P Port Wire)

/-- Each named wire is assigned a colour on its indicated shore. -/
def sharedColour (state : A.SharedAssignment) (w : Wire) : Fin l ⊕ Fin r :=
  if left : A.side w = false then .inl (state.1 ⟨w,left⟩)
  else .inr (state.2 ⟨w,Bool.eq_true_of_ne_false left⟩)

/-- Under a shared assignment, a left wire gets the left colour assigned to it. -/
theorem sharedColour_left (state : A.SharedAssignment) (w : A.TypedWire false) :
    A.sharedColour state w = .inl (state.1 w) := dite_eq_left w.property

/-- Under a shared assignment, a right wire gets the right colour assigned to it. -/
theorem sharedColour_right (state : A.SharedAssignment) (w : A.TypedWire true) :
    A.sharedColour state w = .inr (state.2 w) :=
  dite_eq_right (by rw [w.property]; decide)

/-- A shared assignment colours each wire on its own shore. -/
theorem sharedColour_shore (state : A.SharedAssignment) (w : Wire) :
    shoreSide (A.sharedColour state w) = A.side w := by
  unfold sharedColour
  split
  · rename_i left
    exact left.symm
  · rename_i right
    exact (Bool.eq_true_of_ne_false right).symm

variable (c : C) (shared : A.SharedAssignment)

private def leftPin (v : Fin (A.input c).graph.val.leftVertices) : Option (Fin l) :=
  (if h : Sum.inl v ∈ Set.range (A.ports c) then
    some (shared.1 ⟨A.seam c (Classical.choose h),
      (A.type_agrees c (Classical.choose h)).symm.trans (congrArg shoreSide (Classical.choose_spec h))⟩)
  else none)

private def rightPin (v : Fin (A.input c).graph.val.rightVertices) : Option (Fin r) :=
  (if h : Sum.inr v ∈ Set.range (A.ports c) then
    some (shared.2 ⟨A.seam c (Classical.choose h),
      (A.type_agrees c (Classical.choose h)).symm.trans (congrArg shoreSide (Classical.choose_spec h))⟩)
  else none)

private theorem leftPin_free (v : Fin (A.input c).graph.val.leftVertices) :
    A.leftPin c shared v = none ↔ Sum.inl v ∉ Set.range (A.ports c) := by
  unfold leftPin
  split <;> simp_all

private theorem rightPin_free (v : Fin (A.input c).graph.val.rightVertices) :
    A.rightPin c shared v = none ↔ Sum.inr v ∉ Set.range (A.ports c) := by
  unfold rightPin
  split <;> simp_all

private def freeLeft : {v // A.leftPin c shared v = none} ≃ A.TypedPrivate false c :=
  Equiv.ofBijective (fun v => ⟨⟨.inl v.val,(A.leftPin_free c shared v.val).mp v.property⟩,rfl⟩) (by
    constructor
    · intro a b eq
      apply Subtype.ext
      exact Sum.inl.inj (congrArg (fun z : A.TypedPrivate false c => z.val.val) eq)
    · rintro ⟨⟨v,free⟩,side⟩
      cases v with
      | inl v => exact ⟨⟨v,(A.leftPin_free c shared v).mpr free⟩,rfl⟩
      | inr v => cases side)

private def freeRight : {v // A.rightPin c shared v = none} ≃ A.TypedPrivate true c :=
  Equiv.ofBijective (fun v => ⟨⟨.inr v.val,(A.rightPin_free c shared v.val).mp v.property⟩,rfl⟩) (by
    constructor
    · intro a b eq
      apply Subtype.ext
      exact Sum.inr.inj (congrArg (fun z : A.TypedPrivate true c => z.val.val) eq)
    · rintro ⟨⟨v,free⟩,side⟩
      cases v with
      | inl v => cases side
      | inr v => exact ⟨⟨v,(A.rightPin_free c shared v).mpr free⟩,rfl⟩)

private theorem complete_left (privateColours : A.PrivateAssignment c)
    (v : Fin (A.input c).graph.val.leftVertices) :
    fillPins (A.leftPin c shared) (privateColours.1 ∘ A.freeLeft c shared) v =
      A.readLeft c shared privateColours v := by
  unfold readLeft
  by_cases hit : Sum.inl v ∈ Set.range (A.ports c)
  · rw [dite_eq_left hit]
    apply fillPins_some
    rw [leftPin,dite_eq_left hit]
    rfl
  · rw [dite_eq_right hit,fillPins,dite_eq_left ((A.leftPin_free c shared v).mpr hit)]
    rfl

private theorem completeRight (privateColours : A.PrivateAssignment c)
    (v : Fin (A.input c).graph.val.rightVertices) :
    fillPins (A.rightPin c shared) (privateColours.2 ∘ A.freeRight c shared) v =
      A.readRight c shared privateColours v := by
  unfold readRight
  by_cases hit : Sum.inr v ∈ Set.range (A.ports c)
  · rw [dite_eq_left hit]
    apply fillPins_some
    rw [rightPin,dite_eq_left hit]
    rfl
  · rw [dite_eq_right hit,fillPins,dite_eq_left ((A.rightPin_free c shared v).mpr hit)]
    rfl

private theorem pinnedValue_eq_sum [Fintype C] [Fintype Wire] :
    (A.input c).pinnedValue (A.leftPin c shared) (A.rightPin c shared) =
      ∑ a : A.PrivateAssignment c, A.localFactor shared c a := by
  classical
  let leftChart := ((A.freeLeft c shared).arrowCongr (Equiv.refl (Fin l))).symm.trans
    (pinChart (A.leftPin c shared))
  let rightChart := ((A.freeRight c shared).arrowCongr (Equiv.refl (Fin r))).symm.trans
    (pinChart (A.rightPin c shared))
  have expansion : (A.input c).pinnedValue (A.leftPin c shared) (A.rightPin c shared) =
      ∑ a : Fin (A.input c).graph.val.leftVertices → Fin l,
      ∑ b : Fin (A.input c).graph.val.rightVertices → Fin r,
        if FitsPins (A.leftPin c shared) a ∧ FitsPins (A.rightPin c shared) b then
          A.localWeight c a b else 0 := by
    unfold FieldedInput.pinnedValue weightedEdgeTableValue
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [prod_pinnedMarks,prod_pinnedMarks]
    by_cases lp : FitsPins (A.leftPin c shared) a <;> by_cases rp : FitsPins (A.rightPin c shared) b <;>
      simp only [lp,rp,true_and,false_and,and_false,ite_true,ite_false,mul_zero,zero_mul,localWeight]
  rw [expansion]
  have restrictLeft (a : Fin (A.input c).graph.val.leftVertices → Fin l) :
      (∑ b : Fin (A.input c).graph.val.rightVertices → Fin r,
        if FitsPins (A.leftPin c shared) a ∧ FitsPins (A.rightPin c shared) b then
          A.localWeight c a b else 0) =
      if FitsPins (A.leftPin c shared) a then
        ∑ b : {b // FitsPins (A.rightPin c shared) b}, A.localWeight c a b.val else 0 := by
    by_cases fits : FitsPins (A.leftPin c shared) a
    · simp only [fits,true_and,ite_true]
      exact SymPlGH.Core.finite_predicate_sum _ _
    · simp only [fits,false_and,ite_false,Finset.sum_const_zero]
  simp_rw [restrictLeft]
  rw [SymPlGH.Core.finite_predicate_sum,Fintype.sum_prod_type]
  apply Fintype.sum_equiv leftChart.symm
  intro a
  apply Fintype.sum_equiv rightChart.symm
  intro b
  have leftRead : (fun v => fillPins (A.leftPin c shared) ((leftChart.symm a) ∘ A.freeLeft c shared) v) = a.val :=
    congrArg Subtype.val (leftChart.apply_symm_apply a)
  have rightRead : (fun v => fillPins (A.rightPin c shared) ((rightChart.symm b) ∘ A.freeRight c shared) v) = b.val :=
    congrArg Subtype.val (rightChart.apply_symm_apply b)
  rw [funext (A.complete_left c shared (leftChart.symm a,rightChart.symm b))] at leftRead
  rw [funext (A.completeRight c shared (leftChart.symm a,rightChart.symm b))] at rightRead
  exact congrArg₂ (A.localWeight c) leftRead.symm rightRead.symm

variable {R : ResiduePalette P} (wireAt : (c : C) → Port c → Wire) (side : Wire → Bool)
    (pieces : (c : C) → NativeOrderedRailPiece R (Port c) (side ∘ wireAt c))

local notation "Sewing" => NativeSeamGraph.ofOrderedPieces wireAt side pieces

private theorem leftPin_agrees (shared : (Sewing).SharedAssignment) (c : C)
    (v : Fin (pieces c).gadget.input.graph.val.leftVertices) :
    (Sewing).leftPin c shared v = boundaryLeftPin (pieces c).gadget.ports
      ((Sewing).sharedColour shared ∘ wireAt c ∘ (pieces c).order) v := by
  by_cases hit : Sum.inl v ∈ Set.range ((Sewing).ports c)
  · let p := Classical.choose hit
    let i := (pieces c).order.symm p
    have atPort : (pieces c).gadget.ports i = Sum.inl v := Classical.choose_spec hit
    have shore : side (wireAt c p) = false :=
      ((Sewing).type_agrees c p).symm.trans (congrArg shoreSide atPort)
    let selected := shared.1 ⟨wireAt c p,shore⟩
    have chosen : (Sewing).leftPin c shared v = some selected := dite_eq_left hit
    refine chosen.trans ?_
    symm
    unfold boundaryLeftPin
    have pinned : portState (pieces c).gadget.ports
        (fun j => (Sewing).sharedColour shared (wireAt c ((pieces c).order j))) (Sum.inl v) =
        some ((Sewing).sharedColour shared (wireAt c ((pieces c).order i))) := by
      exact (congrArg (portState (pieces c).gadget.ports _) atPort.symm).trans (portState_atPort _ _ _)
    change (portState (pieces c).gadget.ports
      (fun j => (Sewing).sharedColour shared (wireAt c ((pieces c).order j))) (Sum.inl v)).bind leftState =
        some selected
    rw [pinned,show (pieces c).order i = p from (pieces c).order.apply_symm_apply p,
      (Sewing).sharedColour_left shared ⟨wireAt c p,shore⟩]
    rfl
  · have missing : (Sewing).leftPin c shared v = none := dite_eq_right hit
    refine missing.trans ?_
    symm
    apply (boundaryLeftPin_eq_none_iff _ _ (fun i => ?_) v).mpr
    · rintro ⟨i,read⟩
      apply hit
      refine ⟨(pieces c).order i,?_⟩
      change (pieces c).gadget.ports ((pieces c).order.symm ((pieces c).order i)) = _
      rw [Equiv.symm_apply_apply]
      exact read
    · exact ((Sewing).sharedColour_shore shared _).trans ((pieces c).gadget.typed i).symm

private theorem rightPin_agrees (shared : (Sewing).SharedAssignment) (c : C)
    (v : Fin (pieces c).gadget.input.graph.val.rightVertices) :
    (Sewing).rightPin c shared v = boundaryRightPin (pieces c).gadget.ports
      ((Sewing).sharedColour shared ∘ wireAt c ∘ (pieces c).order) v := by
  by_cases hit : Sum.inr v ∈ Set.range ((Sewing).ports c)
  · let p := Classical.choose hit
    let i := (pieces c).order.symm p
    have atPort : (pieces c).gadget.ports i = Sum.inr v := Classical.choose_spec hit
    have shore : side (wireAt c p) = true :=
      ((Sewing).type_agrees c p).symm.trans (congrArg shoreSide atPort)
    let selected := shared.2 ⟨wireAt c p,shore⟩
    have chosen : (Sewing).rightPin c shared v = some selected := dite_eq_left hit
    refine chosen.trans ?_
    symm
    unfold boundaryRightPin
    have pinned : portState (pieces c).gadget.ports
        (fun j => (Sewing).sharedColour shared (wireAt c ((pieces c).order j))) (Sum.inr v) =
        some ((Sewing).sharedColour shared (wireAt c ((pieces c).order i))) := by
      exact (congrArg (portState (pieces c).gadget.ports _) atPort.symm).trans (portState_atPort _ _ _)
    change (portState (pieces c).gadget.ports
      (fun j => (Sewing).sharedColour shared (wireAt c ((pieces c).order j))) (Sum.inr v)).bind rightState =
        some selected
    rw [pinned,show (pieces c).order i = p from (pieces c).order.apply_symm_apply p,
      (Sewing).sharedColour_right shared ⟨wireAt c p,shore⟩]
    rfl
  · have missing : (Sewing).rightPin c shared v = none := dite_eq_right hit
    refine missing.trans ?_
    symm
    apply (boundaryRightPin_eq_none_iff _ _ (fun i => ?_) v).mpr
    · rintro ⟨i,read⟩
      apply hit
      refine ⟨(pieces c).order i,?_⟩
      change (pieces c).gadget.ports ((pieces c).order.symm ((pieces c).order i)) = _
      rw [Equiv.symm_apply_apply]
      exact read
    · exact ((Sewing).sharedColour_shore shared _).trans ((pieces c).gadget.typed i).symm

variable [Fintype C] [Fintype Wire]

/-- Sum only the private vertices. The shared state remains pinned at
each named socket of the actual marked coupon. -/
theorem sum_localFactor_eq_socketTensor (shared : (Sewing).SharedAssignment) (c : C) :
    (∑ a : (Sewing).PrivateAssignment c, (Sewing).localFactor shared c a) =
      (pieces c).socketTensor ((Sewing).sharedColour shared ∘ wireAt c) := by
  let pins i := (Sewing).sharedColour shared (wireAt c ((pieces c).order i))
  change _ = (pieces c).gadget.tensor pins
  rw [← (Sewing).pinnedValue_eq_sum c shared]
  have typed (i) : shoreSide (pins i) = (side ∘ wireAt c ∘ (pieces c).order) i :=
    (Sewing).sharedColour_shore shared _
  rw [(pieces c).gadget.tensor_eq_boundaryPins pins typed]
  exact congrArg₂ ((Sewing).input c).pinnedValue
    (funext (leftPin_agrees wireAt side pieces shared c))
    (funext (rightPin_agrees wireAt side pieces shared c))

end SymPlGH.TwoSorted.NativeSeamGraph
