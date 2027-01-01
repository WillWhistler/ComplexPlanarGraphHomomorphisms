module

public import SymPlGH.Problem.Marked.MarkedCodeProjectionFan
public import SymPlGH.Problem.Marked.MarkedInputCopy
public import SymPlGH.Problem.Marked.MarkedCopyGatheringValue

/-!
# A COPY product from the original neutral wire

Place two copies of the wire and identify their adjacent
output vertices. Pinning the common output multiplies the
two binary reads on the distinct original inputs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.UniformNeutralMarkedOperator

open SymPlGH (copyGatherPins)
open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  (wire : UniformNeutralMarkedOperator R side 1 1)

abbrev MarkedWireCopyProduct.pair := parallel wire wire
open MarkedWireCopyProduct

def gatheredWireOutput :=
  (pair wire).contour.gatherMarkedCopy (a := 2) (b := 1) side (fun _ => rfl)

theorem wire_copy_word :
    copyGatherWord (a := 2) (b := 1) (fun _ : Fin 4 => side) side = fun _ : Fin 3 => side := by
  funext i
  fin_cases i <;> rfl

private theorem gatheredWireOutput_neutral (i : Fin 3) :
    R.CurrentNeutral side ((gatheredWireOutput wire).portCurrent i) := by
  let G := (pair wire).contour
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have neutral : G.CopyGatherNeutral side :=
      G.copyGatherNeutral_of_portCurrentSum side (R.currentNeutral_sum side Finset.univ _
        (fun j _ => (pair wire).contour_neutral (Fin.natAdd 2 j)))
    have balance := G.gatherMarkedCopy_balanced side (fun _ => rfl) neutral
    let H := gatheredWireOutput wire
    have tag : shoreSide (H.ports (Fin.last 2)) = side :=
      (H.typed (Fin.last 2)).trans (congrFun wire_copy_word _)
    change R.CurrentNeutral side (H.portCurrent (Fin.last 2))
    unfold ResidueBoundaryGadget.portCurrent
    rcases atPort : H.ports (Fin.last 2) with x | y
    · have h := balance.1 x atPort
      have left : side = false := tag.symm.trans (congrArg shoreSide atPort)
      have zero : R.CurrentNeutral false (R.vertexCurrent H.input (.inl x)) := by
        change (H.input.graph.val.leftDegree x : ZMod R.leftOrder) -
          ((H.input.leftMarks x).map R.left_grade).sum = 0
        exact sub_eq_zero.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mpr h).symm
      exact (congrArg (fun s => R.CurrentNeutral s (R.vertexCurrent H.input (.inl x))) left.symm).mp zero
    · have h := balance.2 y atPort
      have right : side = true := tag.symm.trans (congrArg shoreSide atPort)
      have zero : R.CurrentNeutral true (R.vertexCurrent H.input (.inr y)) := by
        change (H.input.graph.val.rightDegree y : ZMod R.rightOrder) -
          ((H.input.rightMarks y).map R.right_grade).sum = 0
        exact sub_eq_zero.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mpr h).symm
      exact (congrArg (fun s => R.CurrentNeutral s (R.vertexCurrent H.input (.inr y))) right.symm).mp zero
  · change R.CurrentNeutral side ((gatheredWireOutput wire).portCurrent (Fin.castAdd 1 j))
    rw [gatheredWireOutput,gatherMarkedCopy_keptCurrent]
    exact (pair wire).contour_neutral (Fin.castAdd 2 j)

def wireCopyContour : ResidueBoundaryGadget R (fun _ : Fin 3 => side) :=
  wire_copy_word ▸ gatheredWireOutput wire

theorem wireCopyContour_neutral : (wireCopyContour wire).HasNeutralPorts := by
  intro i
  change R.CurrentNeutral side ((wireCopyContour wire).portCurrent i)
  rw [wireCopyContour,castMarkedWord_current]
  exact gatheredWireOutput_neutral wire i

/-- The neighbouring outputs are gathered in the original
palette with both input ports left separate. -/
def wireCopyProduct : UniformNeutralMarkedOperator R side 2 1 :=
  ofUniformContour (wireCopyContour wire) (wireCopyContour_neutral wire)

/-- Both inputs keep their original labels and both wire
scalars contribute to the fused output. -/
theorem table_wireCopyProduct (x y z : Fin 1 → Fin l ⊕ Fin r) :
    (wireCopyProduct wire).table z (Fin.append x y) = wire.table z x * wire.table z y := by
  rw [show (wireCopyProduct wire).table z (Fin.append x y) =
    (wireCopyContour wire).tensor (Fin.append (Fin.append x y ∘ Fin.rev) z) from
      table_ofUniformContour (a := 2) (b := 1) (wireCopyContour wire)
        (wireCopyContour_neutral wire) z (Fin.append x y)]
  rw [wireCopyContour,castMarkedWord_tensor,
    gatheredWireOutput,gatherMarkedCopy_tensor]
  have expanded :
      copyGatherPins (a := 2) (b := 1) (Fin.append (Fin.append x y ∘ Fin.rev) z) =
        Fin.append (Fin.append y x) (Fin.append z z) := by
    funext i
    fin_cases i <;> rfl
  rw [expanded,contour_tensor_append (pair wire) (Fin.append y x) (Fin.append z z)]
  have reversed : Fin.append y x ∘ Fin.rev = Fin.append x y := by
    funext i
    fin_cases i <;> rfl
  rw [reversed]
  exact table_parallel wire wire x y z z

end SymPlGH.TwoSorted.UniformNeutralMarkedOperator
