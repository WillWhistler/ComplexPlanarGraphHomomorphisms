module

public import SymPlGH.Problem.Masked.MaskedAnnulusDegrees
public import SymPlGH.Problem.Marked.MarkedBoundaryCurrent

/-!
# Charge cancellation at the inner rim

A host with the alternating four currents becomes private at
its old boundary. The annulus has the opposite currents there
and reproduces the host's four currents at the new boundary.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.MaskedAnnulusLayer

open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (H : ResidueBoundaryGadget R (fun _ : Fin 4 => false))
  (mask : Fin P.rightFields.length)

abbrev MaskedAnnulusCharge.order := R.leftOrder
open MaskedAnnulusCharge

/-- The two occurrences at each sector leave exactly the radial
current in the degree residue. -/
def AlternatingCurrent : Prop :=
  ∀ i, (H.portCurrent i).1 = (copies (order (R := R)) (.radial i true) : ZMod (order (R := R)))

private theorem outerCopies_add_innerDegree (period : ℕ) (positive : 0 < period) (i : Fin 4) :
    copies period (.radial i true) + addedDegree period (.inner i) = 2*period := by
  rw [addedDegree_eq period positive]
  by_cases even : Even i.val <;> simp [copies,conjugated,even] <;> omega

private theorem outerDegree_current (i : Fin 4) :
    (addedDegree (order (R := R)) (.outer i) : ZMod (order (R := R))) =
      copies (order (R := R)) (.radial i true) := by
  rw [addedDegree_eq _ R.leftPositive,Nat.cast_add,ZMod.natCast_self,zero_add]

private theorem draw_old_left_current (i : Fin 4) (x : Fin H.input.graph.val.leftVertices)
    (location : H.ports i = .inl x) :
    (H.portCurrent i).1 = (H.input.graph.val.leftDegree x : ZMod (order (R := R))) -
      ((H.input.leftMarks x).map R.left_grade).sum := by
  simp only [ResidueBoundaryGadget.portCurrent,ResiduePalette.vertexCurrent,location,
    ResiduePalette.currentAt,boundaryVertexDegree,Sum.elim_inl]

theorem leftNeutral_away (current : AlternatingCurrent H)
    (v : Site H) (fits : side H v = false)
    (privateSite : v ∉ Set.range (outerPorts (OldSite H))) :
    (boundaryVertexDegree (bundledInput H (order (R := R)) mask).graph.val
        ((occurrenceGraph H).vertexNumber v) : ZMod (order (R := R))) -
      ((leftWord H v).map R.left_grade).sum = 0 := by
  rcases v with (x | y) | (i | i | i)
  · by_cases hit : Sum.inl x ∈ Set.range H.ports
    · obtain ⟨i,atPort⟩ := hit
      have old := current i
      rw [draw_old_left_current H i x atPort] at old
      have count := writtenDegree_oldTerminal H (order (R := R)) mask i
      rw [atPort] at count
      rw [count]
      change (((H.input.graph.val.leftDegree x + addedDegree (order (R := R)) (.inner i) : ℕ) :
        ZMod (order (R := R)))) - ((H.input.leftMarks x).map R.left_grade).sum = 0
      rw [Nat.cast_add,add_sub_right_comm,old,← Nat.cast_add,outerCopies_add_innerDegree _ R.leftPositive,
        Nat.cast_mul,ZMod.natCast_self,mul_zero]
    · rw [writtenDegree_oldPrivate H (order (R := R)) mask _ hit]
      apply sub_eq_zero.mpr
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (H.legal.1 x hit)).symm
  · cases fits
  · exact (privateSite ⟨i,rfl⟩).elim
  · cases fits
  · cases fits

theorem rightNeutral_away (common : R.rightOrder = R.leftOrder)
    (neutralMask : R.right_grade mask = 0) (v : Site H) (fits : side H v = true) :
    (boundaryVertexDegree (bundledInput H (order (R := R)) mask).graph.val
        ((occurrenceGraph H).vertexNumber v) : ZMod R.rightOrder) -
      ((rightWord H mask v).map R.right_grade).sum = 0 := by
  rcases v with (x | y) | (i | i | i)
  · cases fits
  · have privateSite : Sum.inr y ∉ Set.range H.ports := by
      rintro ⟨i,atPort⟩
      have shape := H.typed i
      rw [atPort] at shape
      cases shape
    rw [writtenDegree_oldPrivate H (order (R := R)) mask _ privateSite]
    apply sub_eq_zero.mpr
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (H.legal.2 y privateSite)).symm
  · cases fits
  · rw [writtenDegree_new H (order (R := R)) mask (.radial i),addedDegree_eq _ R.leftPositive]
    change ((R.leftOrder : ℕ) : ZMod R.rightOrder) - ([mask].map R.right_grade).sum = 0
    simp only [← common,ZMod.natCast_self,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      neutralMask,Nat.cast_zero,zero_add,sub_zero]
  · rw [writtenDegree_new H (order (R := R)) mask (.sector i),addedDegree_eq _ R.leftPositive]
    change ((2*R.leftOrder : ℕ) : ZMod R.rightOrder) -
      (([] : List (Fin P.rightFields.length)).map R.right_grade).sum = 0
    simp only [← common,Nat.cast_mul,ZMod.natCast_self,mul_zero,List.map_nil,List.sum_nil,Nat.cast_zero,sub_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Replace the old boundary by a new four-site boundary in the
same palette. Both the graph and the mark rows are literal. -/
def attach (common : R.rightOrder = R.leftOrder) (neutralMask : R.right_grade mask = 0)
    (current : AlternatingCurrent H) : ResidueBoundaryGadget R (fun _ : Fin 4 => false) := by
  refine ⟨bundledInput H (order (R := R)) mask,bundledPorts H,bundledPorts_left H,
    bundledInput_ordered H (order (R := R)) mask,?_⟩
  let G := occurrenceGraph H
  constructor
  · intro i off
    let v := G.vertexNumber.symm (.inl i)
    have numbered : G.vertexNumber v = .inl i := G.vertexNumber.apply_symm_apply (.inl i)
    have fit : side H v = false := (G.vertexNumber_side v).symm.trans
      (congrArg shoreSide numbered)
    have priv : v ∉ Set.range (outerPorts (OldSite H)) := by
      rintro ⟨j,equal⟩
      apply off
      exact ⟨j,(congrArg G.vertexNumber equal).trans numbered⟩
    have read := leftNeutral_away H mask current v fit priv
    change _ ≡ _ [MOD R.leftOrder]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have degreeAt : boundaryVertexDegree (bundledInput H (order (R := R)) mask).graph.val
        (G.vertexNumber v) = (bundledInput H (order (R := R)) mask).graph.val.leftDegree i :=
      congrArg (boundaryVertexDegree (bundledInput H (order (R := R)) mask).graph.val) numbered
    rw [degreeAt] at read
    exact (sub_eq_zero.mp read).symm
  · intro i _
    let v := G.vertexNumber.symm (.inr i)
    have numbered : G.vertexNumber v = .inr i := G.vertexNumber.apply_symm_apply (.inr i)
    have fit : side H v = true := (G.vertexNumber_side v).symm.trans
      (congrArg shoreSide numbered)
    have read := rightNeutral_away H mask common neutralMask v fit
    change _ ≡ _ [MOD R.rightOrder]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have degreeAt : boundaryVertexDegree (bundledInput H (order (R := R)) mask).graph.val
        (G.vertexNumber v) = (bundledInput H (order (R := R)) mask).graph.val.rightDegree i :=
      congrArg (boundaryVertexDegree (bundledInput H (order (R := R)) mask).graph.val) numbered
    rw [degreeAt] at read
    exact (sub_eq_zero.mp read).symm

set_option backward.isDefEq.respectTransparency false in
/-- When the two shore orders agree and the mask has zero right grade, attaching the annulus layer
    to a gadget with alternating current gives a gadget with alternating current. -/
theorem attach_alternatingCurrent (common : R.rightOrder = R.leftOrder) (neutralMask : R.right_grade mask = 0)
    (current : AlternatingCurrent H) : AlternatingCurrent (attach H mask common neutralMask current) := by
  intro i
  let v : Site H := .inr (.outer i)
  let G := occurrenceGraph H
  have atLeft : shoreSide (G.vertexNumber v) = false := bundledPorts_left H i
  obtain ⟨left,read⟩ : ∃ x, G.vertexNumber v = Sum.inl x := by
    cases which : G.vertexNumber v with
    | inl x => exact ⟨x,rfl⟩
    | inr x => simp [which,shoreSide] at atLeft
  have row : (bundledInput H (order (R := R)) mask).leftMarks left = [] := by
    change leftWord H (G.vertexNumber.symm (Sum.inl left)) = []
    rw [← read,Equiv.symm_apply_apply]
    rfl
  have degrees := writtenDegree_new H (order (R := R)) mask (.outer i)
  change boundaryVertexDegree (bundledInput H (order (R := R)) mask).graph.val (G.vertexNumber v) = _ at degrees
  rw [read] at degrees
  have whichPort : (attach H mask common neutralMask current).ports i = Sum.inl left := read
  rw [draw_old_left_current _ i left whichPort]
  change ((bundledInput H (order (R := R)) mask).graph.val.leftDegree left : ZMod (order (R := R))) -
    ((bundledInput H (order (R := R)) mask).leftMarks left |>.map R.left_grade).sum = _
  first | rw [row,List.map_nil,List.sum_nil,Nat.cast_zero,sub_zero] | (rw [row]; dsimp only; rw [List.map_nil, List.sum_nil, Nat.cast_zero, sub_zero])
  exact (congrArg (fun k : ℕ => (k : ZMod (order (R := R)))) degrees).trans (outerDegree_current i)

end SymPlGH.TwoSorted.MaskedAnnulusLayer
