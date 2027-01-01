module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBodyBaseChart
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBodyStep
public import SymPlGH.Problem.Marked.MarkedParallelOccurrenceChart
public import SymPlGH.Problem.Fielded.FieldedTurnChart

/-!
# The head and tail of one actual checkerboard split

The parallel product uses the first head and the shorter body
at their original marked addresses. Turning its cut leaves both
components in place and exposes the four shared inputs in order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator NativeRailPiece
open SymPlGH.Record.CheckerboardBodyWire PlanarHom.MultiGraph

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)

abbrev head := D.head.gadget

/-- The private vertices of the head. -/
abbrev HeadPrivate := (head D).PrivateVertex

def headCut : Fin (2+3) ≃ HeadWire :=
  (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin (2+3)).symm.trans
    ((Fin.revPerm.sumCongr (Equiv.refl (Fin 3))).trans (Equiv.sumComm (Fin 2) (Fin 3)))

/-- The vertices of the head: wires and private vertices. -/
def headAddresses : (head D).OldVertex ≃ HeadWire ⊕ HeadPrivate D :=
  (orderedPortVertexEquiv (head D).ports).symm.trans (headCut.sumCongr (Equiv.refl _))

private theorem headAddresses_port (i : Fin (2+3)) :
    headAddresses D ((head D).ports i) = .inl (headCut i) := by
  change (headCut.sumCongr (Equiv.refl (HeadPrivate D)))
    ((orderedPortVertexEquiv (head D).ports).symm ((head D).ports i)) = _
  rw [← orderedPortVertexEquiv_port,Equiv.symm_apply_apply]
  rfl

/-- Head input ports are addressed as the reversed input wires. -/
@[simp] theorem headAddresses_input (i : Fin 2) :
    headAddresses D ((head D).ports (Fin.castAdd 3 i.rev)) = .inl (.inr i) := by
  rw [headAddresses_port]
  change Sum.inl ((Equiv.sumComm (Fin 2) (Fin 3))
    ((Fin.revPerm.sumCongr (Equiv.refl (Fin 3))) (finSumFinEquiv.symm (Fin.castAdd 3 i.rev)))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  exact congrArg (fun j => Sum.inl (Sum.inr j : HeadWire)) (Fin.rev_rev i)

/-- Head output ports are addressed as the output wires. -/
@[simp] theorem headAddresses_output (i : Fin 3) :
    headAddresses D ((head D).ports (Fin.natAdd 2 i)) = .inl (.inl i) := by
  rw [headAddresses_port]
  change Sum.inl ((Equiv.sumComm (Fin 2) (Fin 3))
    ((Fin.revPerm.sumCongr (Equiv.refl (Fin 3))) (finSumFinEquiv.symm (Fin.natAdd 2 i)))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- The private vertices of the right part. -/
abbrev RightPrivate (n : ℕ) := HeadPrivate D ⊕ BodyPrivate D n
/-- The vertices of the right part. -/
abbrev RightVertex (n : ℕ) := RightWire n ⊕ RightPrivate D n

abbrev headGraph :=
  (fieldedOccurrenceGraph (head D).input).reindex (headAddresses D) (Equiv.refl _)

abbrev shuffle (n : ℕ) :=
  Equiv.sumSumSumComm HeadWire (HeadPrivate D) (CheckerboardBodyWire n) (BodyPrivate D n)

/-- The graph of the right part. -/
def rightGraph (n : ℕ) : PlanarHom.MultiGraph (RightVertex D n) ((head D).OldEdge ⊕ (bodyNative D n).Edge) :=
  ((headGraph D).disjointUnion (bodyGraph D n)).reindex (shuffle D n) (Equiv.refl _)

/-- The shore of a right vertex. -/
def rightTag (n : ℕ) (v : RightVertex D n) : Bool :=
  Sum.elim (shoreSide ∘ (headAddresses D).symm) (bodyTag D n) ((shuffle D n).symm v)

/-- The left word of a right vertex. -/
def rightLeftWord (n : ℕ) (v : RightVertex D n) : List (Fin P.leftFields.length) :=
  Sum.elim (leftFieldWord (head D).input ∘ (headAddresses D).symm) (bodyLeftWord D n) ((shuffle D n).symm v)

/-- The right word of a right vertex. -/
def rightRightWord (n : ℕ) (v : RightVertex D n) : List (Fin P.rightFields.length) :=
  Sum.elim (rightFieldWord (head D).input ∘ (headAddresses D).symm) (bodyRightWord D n) ((shuffle D n).symm v)

/-- The parallel product of the head and the body. -/
abbrev rightProduct (n : ℕ) := D.head.parallel (actualBody D n)

variable {n : ℕ} (C : BodyIncidenceChart D n)

def groupIncidence :
    IncidenceEquiv ((fieldedOccurrenceGraph (head D).input).disjointUnion
      (fieldedOccurrenceGraph (actualBody D n).gadget.input)) (rightGraph D n) where
  vertex := ((headAddresses D).sumCongr C.marked.incidence.vertex).trans (shuffle D n)
  edge := (Equiv.refl _).sumCongr C.marked.incidence.edge
  src_eq := by
    rintro (e|e)
    · rfl
    · change (shuffle D n) (.inr ((bodyGraph D n).src (C.marked.incidence.edge e))) =
        (shuffle D n) (.inr (C.marked.incidence.vertex ((fieldedOccurrenceGraph (actualBody D n).gadget.input).src e)))
      rw [C.marked.incidence.src_eq]
  dst_eq := by
    rintro (e|e)
    · rfl
    · change (shuffle D n) (.inr ((bodyGraph D n).dst (C.marked.incidence.edge e))) =
        (shuffle D n) (.inr (C.marked.incidence.vertex ((fieldedOccurrenceGraph (actualBody D n).gadget.input).dst e)))
      rw [C.marked.incidence.dst_eq]

/-- The occurrence chart of the right product. -/
def rightProductChart :
    FieldedOccurrenceChart (rightProduct D n).gadget.input (rightGraph D n)
      (rightTag D n) (rightLeftWord D n) (rightRightWord D n) :=
  (D.head.parallelOccurrenceChart (actualBody D n)).move (groupIncidence D C)
    (by rintro (v|v) <;>
       simp only [groupIncidence,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,Equiv.symm_apply_apply,
         rightTag,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,C.marked.tag])
    (by rintro (v|v) <;>
       simp only [groupIncidence,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,Equiv.symm_apply_apply,
         rightLeftWord,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,C.marked.leftWord])
    (by rintro (v|v) <;>
       simp only [groupIncidence,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,Equiv.symm_apply_apply,
         rightRightWord,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,C.marked.rightWord])

private theorem tail_entry (i : Fin 2) :
    C.marked.incidence.vertex ((actualBody D n).gadget.ports (Fin.castAdd (checkerboardSiteArity n) i.rev)) =
      .inl (work 0 i) := by
  rw [C.exterior,operatorContour,Fin.append_left,Function.comp_apply,Fin.rev_rev]

private theorem tail_exit (i : Fin (checkerboardSiteArity n)) :
    C.marked.incidence.vertex ((actualBody D n).gadget.ports (Fin.natAdd 2 i)) =
      .inl (outputs n i) := by
  rw [C.exterior,operatorContour,Fin.append_right]

private theorem rightProductChart_input (i : Fin 4) :
    (rightProductChart D C).incidence.vertex ((rightProduct D n).gadget.ports
      (Fin.castAdd (3+checkerboardSiteArity n) i.rev)) = .inl (shared n i) := by
  refine Fin.addCases (m := 2) (n := 2) (fun j => ?_) (fun j => ?_) i
  · change (groupIncidence D C).vertex ((D.head.parallelOccurrenceChart (actualBody D n)).incidence.vertex _) = _
    rw [D.head.parallelOccurrenceChart_in_left]
    change (shuffle D n) (.inl (headAddresses D ((head D).ports (Fin.castAdd 3 j.rev)))) = _
    rw [headAddresses_input,shared,Fin.addCases_left]
    rfl
  · change (groupIncidence D C).vertex ((D.head.parallelOccurrenceChart (actualBody D n)).incidence.vertex _) = _
    rw [D.head.parallelOccurrenceChart_in_right]
    change (shuffle D n) (.inr (C.marked.incidence.vertex _)) = _
    rw [tail_entry,shared,Fin.addCases_right]
    rfl

private theorem rightProductChart_output (i : Fin (3+checkerboardSiteArity n)) :
    (rightProductChart D C).incidence.vertex ((rightProduct D n).gadget.ports (Fin.natAdd 4 i)) =
      .inl (rightOutput n i) := by
  refine Fin.addCases (m := 3) (n := checkerboardSiteArity n) (fun j => ?_) (fun j => ?_) i
  · change (groupIncidence D C).vertex ((D.head.parallelOccurrenceChart (actualBody D n)).incidence.vertex _) = _
    rw [D.head.parallelOccurrenceChart_out_left]
    change (shuffle D n) (.inl (headAddresses D ((head D).ports (Fin.natAdd 2 j)))) = _
    rw [headAddresses_output,rightOutput,Fin.addCases_left]
    rfl
  · change (groupIncidence D C).vertex ((D.head.parallelOccurrenceChart (actualBody D n)).incidence.vertex _) = _
    rw [D.head.parallelOccurrenceChart_out_right]
    change (shuffle D n) (.inr (C.marked.incidence.vertex _)) = _
    rw [tail_exit,rightOutput,Fin.addCases_right]
    rfl

/-- The right product turned at its cut. -/
abbrev rightTurn (n : ℕ) := (rightProduct D n).gadget.turnOperatorCut
  (a := 4) (b := 3+checkerboardSiteArity n)

/-- The turned product has the same occurrence addresses and marks. -/
def rightTurnChart :
    FieldedOccurrenceChart (rightTurn D n).input (rightGraph D n)
      (rightTag D n) (rightLeftWord D n) (rightRightWord D n) :=
  (rightProduct D n).gadget.turnOccurrenceChart (rightProductChart D C)

set_option maxHeartbeats 600000 in
private theorem turned_vertex (i : Fin ((3+checkerboardSiteArity n)+4)) :
    (rightTurnChart D C).incidence.vertex ((rightTurn D n).ports i) =
      (rightProductChart D C).incidence.vertex ((rightProduct D n).gadget.ports
        ((Fin.cast (Nat.add_comm (3+checkerboardSiteArity n) 4) i).rev)) :=
  (rightProduct D n).gadget.turnOccurrenceChart_port (rightProductChart D C) i

/-- The right turn chart sends the `i`-th kept port of the right turn to the right numbering of
    kept input `i`. -/
theorem rightTurnChart_kept (i : Fin (3+checkerboardSiteArity n)) :
    (rightTurnChart D C).incidence.vertex ((rightTurn D n).ports (Fin.castAdd 4 i)) =
      rightNumber n (RightPrivate D n) (.inl i) := by
  have index : (Fin.cast (Nat.add_comm (3+checkerboardSiteArity n) 4) (Fin.castAdd 4 i)).rev =
      Fin.natAdd 4 i.rev := by
    apply Fin.ext
    simp only [Fin.val_rev,Fin.val_cast,Fin.val_castAdd,Fin.val_natAdd]
    omega
  rw [turned_vertex,index,rightProductChart_output,rightNumber_kept]

/-- The right turn chart sends the `i`-th shared port of the right turn to the right numbering of
    shared input `i`. -/
theorem rightTurnChart_shared (i : Fin 4) :
    (rightTurnChart D C).incidence.vertex ((rightTurn D n).ports
      (Fin.natAdd (3+checkerboardSiteArity n) i)) =
      rightNumber n (RightPrivate D n) (.inr (.inl i)) := by
  have index : (Fin.cast (Nat.add_comm (3+checkerboardSiteArity n) 4)
      (Fin.natAdd (3+checkerboardSiteArity n) i)).rev =
      Fin.castAdd (3+checkerboardSiteArity n) i.rev := by
    apply Fin.ext
    simp only [Fin.val_rev,Fin.val_cast,Fin.val_castAdd,Fin.val_natAdd]
    omega
  rw [turned_vertex,index,rightProductChart_input,rightNumber_shared]

end SymPlGH.Record.CheckerboardSiteCoupon
