module

public import SymPlGH.Problem.Marked.MarkedInputCopy
public import SymPlGH.Problem.Marked.MarkedRectangularParallel

/-!
# A native rank-one matrix leaf on a signed cut

The primal and dual arms meet the same colour at a neutral
COPY centre. A neutral identity arm keeps that colour at the
input of the leaf. The two ordered outputs retain opposite
currents and their literal marks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
variable {site target : Bool} {p q : R.PortCurrent}

local notation "one[" s "]" => (fun _ : Fin 1 => s)
local notation "Colour" => Fin l ⊕ Fin r

variable (unit : MarkedRectangularOperator R one[site] one[site] one[0] one[0])
variable (primal : MarkedRectangularOperator R one[site] one[target] one[p] one[q])
variable (dual : MarkedRectangularOperator R one[site] one[target] one[-p] one[-q])

abbrev leafFan := unit.parallel (primal.parallel dual)

theorem leafFan_shore : ∀ i : Fin 3, Fin.append one[site] (Fin.append one[site] one[site]) i = site := by
  intro i
  fin_cases i <;> rfl

theorem leafFan_neutral : R.CurrentNeutral site (∑ i : Fin 3,
    Fin.append (one[0] : Fin 1 → R.PortCurrent) (Fin.append one[p] one[-p]) i) := by
  have charges : Fin.append (one[0] : Fin 1 → R.PortCurrent) (Fin.append one[p] one[-p]) = ![0,p,-p] := by
    funext i
    fin_cases i <;> rfl
  rw [charges,Fin.sum_univ_three]
  cases site <;> simp [ResiduePalette.CurrentNeutral]

theorem leaf_fan_contour : Fin.append one[site] (Fin.append one[target] one[target]) =
    operatorContour one[site] (Fin.append one[target] one[target]) := rfl

/-- A literal marked gadget with one neutral input and the
primal-then-dual output cut. -/
def nativeCheckerboardLeaf : MarkedRectangularOperator R one[site]
    (Fin.append one[target] one[target]) one[0] (Fin.append one[q] one[-q]) where
  gadget := leaf_fan_contour ▸ (leafFan unit primal dual).copyInputs site leafFan_shore leafFan_neutral
  entry i := by
    rw [ResidueBoundaryGadget.castMarkedWord_current leaf_fan_contour
      ((leafFan unit primal dual).copyInputs site leafFan_shore leafFan_neutral),copyInputs_current]
    simpa only [Fin.append_left,add_zero,sub_zero] using
      (leafFan unit primal dual).exit (Fin.castAdd 2 i.rev)
  exit i := by
    rw [ResidueBoundaryGadget.castMarkedWord_current leaf_fan_contour
      ((leafFan unit primal dual).copyInputs site leafFan_shore leafFan_neutral),copyInputs_current]
    simpa only [Fin.append_right] using (leafFan unit primal dual).exit (Fin.natAdd 1 i)

private theorem packed_leaf_colour (x : Colour) : (fun _ : Fin 3 => x) =
    Fin.append (fun _ : Fin 1 => x) (Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => x)) := by
  funext i
  fin_cases i <;> rfl

/-- At a typed input the actual physical leaf is the outer
product of the two supplied columns, with the identity scale. -/
theorem table_nativeCheckerboardLeaf (scale : P.field.K)
    (unitRead : ∀ x z : Colour, unit.table (fun _ => x) (fun _ => z) =
      if z = x ∧ shoreSide x = site then scale else 0)
    (x row col : Colour) (typed : shoreSide x = site) :
    (nativeCheckerboardLeaf unit primal dual).table
      (Fin.append (fun _ : Fin 1 => row) (fun _ : Fin 1 => col)) (fun _ => x) =
      scale * (primal.table (fun _ => row) (fun _ => x) * dual.table (fun _ => col) (fun _ => x)) := by
  change (leaf_fan_contour ▸ (leafFan unit primal dual).copyInputs site leafFan_shore leafFan_neutral :
    ResidueBoundaryGadget R (operatorContour one[site] (Fin.append one[target] one[target]))).tensor
      (Fin.append (fun _ : Fin 1 => x) (Fin.append (fun _ : Fin 1 => row) (fun _ : Fin 1 => col))) = _
  rw [ResidueBoundaryGadget.castMarkedWord_tensor leaf_fan_contour
    ((leafFan unit primal dual).copyInputs site leafFan_shore leafFan_neutral),copyInputs_tensor]
  simp_rw [packed_leaf_colour,leafFan,table_parallel,unitRead]
  rw [Finset.sum_eq_single x]
  · simp [typed]
  · intro z _ distinct
    simp [distinct]
  · simp

end SymPlGH.TwoSorted.MarkedRectangularOperator
