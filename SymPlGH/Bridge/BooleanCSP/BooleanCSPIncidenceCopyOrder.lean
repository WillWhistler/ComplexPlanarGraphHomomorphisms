module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPIncidenceBaseCode

/-!
# Copy-port order induced by a planar Boolean CSP incidence order

The variable row in the base incidence map uses `localIndex`. Its
copy replacement keeps those occurrence ports in that exact order and
puts the additional marker port last. This order is the one needed
when a fixed-copy spider replaces the direct high-arity copy row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {R : Type}
variable (problem : WeightedInstance R 2)

def unitFinOne : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv x := by cases x; rfl
  right_inv x := by fin_cases x; rfl

/-- The copy arity of a variable is one more than its number of occurrences. -/
theorem booleanCopyArity_eq_succ
    (v : problem.Variable) :
    Fintype.card (BooleanCopySlot problem v) =
      Fintype.card {port : BooleanOccurrencePort problem //
        port.variable problem = v} + 1 := by
  simp [BooleanCopySlot, add_comm]

/-- The occurrence ports retain their supplied base cyclic order;
the one extra marker is appended after them. -/
noncomputable def BooleanCSPIncidenceCodeOrder.copyPortOrder
    (numbering : BooleanCSPIncidenceCodeOrder problem) :
    BooleanCopyPortOrder problem :=
  fun v =>
    (Equiv.sumComm Unit _).trans
      ((Equiv.sumCongr (numbering.localIndex v)
        unitFinOne).trans
        (finSumFinEquiv.trans
          (finCongr (booleanCopyArity_eq_succ problem v).symm)))

/-- In the copy port order of a variable `v`, an occurrence of `v` sits at its local index. -/
theorem BooleanCSPIncidenceCodeOrder.copyPortOrder_occurrence_val
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (v : problem.Variable)
    (occurrence : {port : BooleanOccurrencePort problem //
      port.variable problem = v}) :
    ((numbering.copyPortOrder problem v)
      (Sum.inr occurrence)).val =
      (numbering.localIndex v occurrence).val := by
  simp [BooleanCSPIncidenceCodeOrder.copyPortOrder,
    finSumFinEquiv_apply_left, finCongr_apply]

/-- In the copy port order of a variable `v`, the marker sits at position equal to the number of
    occurrence ports of `v`. -/
theorem BooleanCSPIncidenceCodeOrder.copyPortOrder_marker_val
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (v : problem.Variable) :
    ((numbering.copyPortOrder problem v)
      (Sum.inl ())).val =
      Fintype.card {port : BooleanOccurrencePort problem //
        port.variable problem = v} := by
  simp [BooleanCSPIncidenceCodeOrder.copyPortOrder,
    unitFinOne, finSumFinEquiv_apply_right, finCongr_apply]

/-- The old local port number is unchanged by appending the marker. -/
theorem BooleanCSPIncidenceCodeOrder.copyPortOrder_occurrence_eq
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (v : problem.Variable)
    (occurrence : {port : BooleanOccurrencePort problem //
      port.variable problem = v}) :
    (numbering.copyPortOrder problem v) (Sum.inr occurrence) =
      (finCongr (booleanCopyArity_eq_succ problem v).symm)
        (numbering.localIndex v occurrence).castSucc := by
  apply Fin.ext
  simpa only [finCongr_apply, Fin.val_cast, Fin.val_castSucc] using
    numbering.copyPortOrder_occurrence_val problem v occurrence

/-- The new marker is exactly the final port after the old
occurrence block. -/
theorem BooleanCSPIncidenceCodeOrder.copyPortOrder_marker_eq
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (v : problem.Variable) :
    (numbering.copyPortOrder problem v) (Sum.inl ()) =
      (finCongr (booleanCopyArity_eq_succ problem v).symm)
        (Fin.last (Fintype.card {port : BooleanOccurrencePort problem //
          port.variable problem = v})) := by
  apply Fin.ext
  simpa only [finCongr_apply, Fin.val_cast, Fin.val_last] using
    numbering.copyPortOrder_marker_val problem v

/-- At the copied occurrence port, the public left incidence still
names that exact CSP occurrence wire. -/
theorem BooleanCSPIncidenceCodeOrder.copyPortOrder_leftWire
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (v : problem.Variable)
    (occurrence : {port : BooleanOccurrencePort problem //
      port.variable problem = v}) :
    booleanLeftWire problem (numbering.copyPortOrder problem) v
      ((numbering.copyPortOrder problem v)
        (Sum.inr occurrence)) = Sum.inr occurrence.1 := by
  simp [booleanLeftWire]

/-- The appended port names the marker wire of the same variable. -/
theorem BooleanCSPIncidenceCodeOrder.copyPortOrder_markerWire
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (v : problem.Variable) :
    booleanLeftWire problem (numbering.copyPortOrder problem) v
      ((numbering.copyPortOrder problem v)
        (Sum.inl ())) = Sum.inl v := by
  simp [booleanLeftWire]

/-- In the supplied planar incidence numbering, the first block of
copy ports has precisely the old occurrence-wire sequence. -/
theorem BooleanCSPIncidenceCodeOrder.copyPortOrder_baseWire
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (v : problem.Variable)
    (port : Fin (Fintype.card
      {port : BooleanOccurrencePort problem //
        port.variable problem = v})) :
    booleanLeftWire problem (numbering.copyPortOrder problem) v
      ((finCongr (booleanCopyArity_eq_succ problem v).symm)
        port.castSucc) =
      Sum.inr ((numbering.localIndex v).symm port).1 := by
  have hport :
      (numbering.copyPortOrder problem v)
        (Sum.inr ((numbering.localIndex v).symm port)) =
      (finCongr (booleanCopyArity_eq_succ problem v).symm)
        port.castSucc := by
    simpa only [Equiv.apply_symm_apply] using
      numbering.copyPortOrder_occurrence_eq problem v
        ((numbering.localIndex v).symm port)
  rw [← hport]
  exact numbering.copyPortOrder_leftWire problem v _

/-- In the copy port order of a variable `v`, the left wire at the last position is the marker wire
    `Sum.inl v`. -/
theorem BooleanCSPIncidenceCodeOrder.copyPortOrder_finalWire
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (v : problem.Variable) :
    booleanLeftWire problem (numbering.copyPortOrder problem) v
      ((finCongr (booleanCopyArity_eq_succ problem v).symm)
        (Fin.last (Fintype.card
          {port : BooleanOccurrencePort problem //
            port.variable problem = v}))) = Sum.inl v := by
  rw [← numbering.copyPortOrder_marker_eq problem v]
  exact numbering.copyPortOrder_markerWire problem v

end SymPlGH.Bridge
