module

public import SymPlGH.Problem.Marked.MarkedSignedEqualityPath
public import SymPlGH.Problem.Marked.MarkedBinaryPower

/-!
# A neutral equality wire on the physical Hadamard shore

The two signs of the unit-current equality path have the same
read. Joining them on their two ordered ports cancels both
currents and multiplies their nonzero exact field scalars.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin 2 → Bool}
  (G H : ResidueBoundaryGadget R word)

set_option backward.isDefEq.respectTransparency false in
/-- Parallel gluing of marked binary discs adds the current on each
left port, including the grades of the concatenated mark words. -/
theorem joinParallel_leftCurrent (i : Fin 2) (left : word i = false) :
    ((G.joinParallel H).portCurrent i).1 = (G.portCurrent i).1 + (H.portCurrent i).1 := by
  let O := G.parallelOccurrence H
  let port := binaryStripPorts (G.ParallelPrivate H) i
  let joined := G.joinParallel H
  have place : joined.ports i = O.vertexNumber port := rfl
  have side : shoreSide (O.vertexNumber port) = false := by
    rw [← place,joined.typed,left]
  have marks :
      Sum.elim joined.input.leftMarks (fun _ => []) (joined.ports i) =
        G.stripLeftRows (binaryStripPorts G.StripPrivate i) ++
          H.stripLeftRows (binaryStripPorts H.StripPrivate i) := by
    rw [place]
    rcases atPort : O.vertexNumber port with a | b
    · change joined.input.leftMarks a = _
      change G.parallelLeftRows H (O.vertexNumber.symm (.inl a)) = _
      rw [← atPort,Equiv.symm_apply_apply]
      exact G.parallelLeftRows_port H (finTwoEquiv i)
    · rw [atPort] at side
      cases side
  change ((boundaryVertexDegree joined.input.graph.val (joined.ports i) : ZMod R.leftOrder) -
      ((Sum.elim joined.input.leftMarks (fun _ => []) (joined.ports i)).map R.left_grade).sum) =
    (G.portCurrent i).1 + (H.portCurrent i).1
  rw [G.joinParallel_portDegree H i,marks,List.map_append,List.sum_append,Nat.cast_add]
  simp only [stripLeftRows,stripVertex_port,portCurrent,ResiduePalette.vertexCurrent,ResiduePalette.currentAt,Nat.cast_add,sub_eq_add_neg,neg_add_rev]
  ac_rfl

end SymPlGH.TwoSorted.ResidueBoundaryGadget

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Matrix Classical

/-- A torsion Hadamard interaction supplies a literal neutral
identity on the full physical left shore. -/
theorem exists_nativeNeutralLeftIdentity_of_hadamard {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)
    (positive : 0 < q) (period : ℕ) (periodPos : 0 < period)
    (right : R.rightOrder ∣ period) (left : R.leftOrder ∣ period)
    (torsion : ∀ x y, P.block x y ^ period = 1)
    (hadamard : Matrix.IsHadamard (fun x y => P.field.complexEmbedding (P.block x y))) :
    ∃ U : MarkedRectangularOperator R (fun _ : Fin 1 => false) (fun _ : Fin 1 => false)
      (fun _ => 0) (fun _ => 0),
      ∃ t : P.field.K, t ≠ 0 ∧
        ∀ i j : Fin q, U.table (fun _ => Sum.inl i) (fun _ => Sum.inl j) = if i = j then t else 0 := by
  obtain ⟨A,B,readA,readB⟩ := exists_signedLeftPaths_of_hadamard R period periodPos right left torsion hadamard
  have leftPort (i : Fin 2) : operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) i = false := by
    fin_cases i <;> rfl
  let U : MarkedRectangularOperator R (fun _ : Fin 1 => false) (fun _ : Fin 1 => false)
      (fun _ => 0) (fun _ => 0) :=
    { gadget := A.gadget.joinParallel B.gadget
      entry := by
        intro i
        have a := A.entry i
        have b := B.entry i
        change (A.gadget.portCurrent (Fin.castAdd 1 i.rev)).1 + 1 = 0 at a
        change (B.gadget.portCurrent (Fin.castAdd 1 i.rev)).1 + (-1) = 0 at b
        change ((A.gadget.joinParallel B.gadget).portCurrent (Fin.castAdd 1 i.rev)).1 + 0 = 0
        rw [add_zero,joinParallel_leftCurrent _ _ _ (leftPort _)]
        linear_combination a + b
      exit := by
        intro i
        have a := A.exit i
        have b := B.exit i
        change (A.gadget.portCurrent (Fin.natAdd 1 i)).1 - 1 = 0 at a
        change (B.gadget.portCurrent (Fin.natAdd 1 i)).1 - (-1) = 0 at b
        change ((A.gadget.joinParallel B.gadget).portCurrent (Fin.natAdd 1 i)).1 - 0 = 0
        rw [sub_zero,joinParallel_leftCurrent _ _ _ (leftPort _)]
        linear_combination a + b }
  refine ⟨U,(q : P.field.K)^2 * (q : P.field.K)^2,?_,?_⟩
  · have live : (q : P.field.K) ≠ 0 := by
      intro zero
      have complex := congrArg P.field.complexEmbedding zero
      rw [map_natCast,map_zero] at complex
      exact (Nat.cast_ne_zero.mpr positive.ne' : (q : ℂ) ≠ 0) complex
    exact mul_ne_zero (pow_ne_zero _ live) (pow_ne_zero _ live)
  · intro i j
    change (A.gadget.joinParallel B.gadget).tensor (operatorContour (fun _ : Fin 1 => Sum.inl j)
      (fun _ : Fin 1 => Sum.inl i)) = _
    rw [joinParallel_tensor]
    change A.table (fun _ => Sum.inl i) (fun _ => Sum.inl j) *
      B.table (fun _ => Sum.inl i) (fun _ => Sum.inl j) = _
    rw [readA,readB]
    by_cases eq : i = j <;> simp [eq,shoreSide]

end SymPlGH.TwoSorted
