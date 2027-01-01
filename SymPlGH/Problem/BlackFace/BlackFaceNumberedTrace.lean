module

public import SymPlGH.Problem.BlackFace.BlackFaceOriginalWireRead
public import SymPlGH.Problem.BlackFace.BlackFaceHostRead

/-!
# Trace tables on a numbered word

A closed product patch has one matrix-unit label at each port.
Its table tests the cyclic adjacent indices. On a word of rank-one
columns, the same patch computes the product of adjacent overlaps.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open Matrix SymPlGH SymPlGH.Diagram.OrderedGadget
open scoped BigOperators Classical

variable {K C : Type} [Field K] [Fintype C] [DecidableEq C] {d n : ℕ}

/-- The trace of the ordered product of these matrix units. -/
def numberedFaceTrace (basis : Domain d ≃ C × C) (pins : Fin n → Domain d) : K :=
  ∏ i : Fin n, if (basis (pins i)).2 = (basis (pins (finRotate n i))).1 then 1 else 0

private theorem cycleNext_eq_rotate (n : ℕ) (i : Fin (n+1)) :
    labelledCycleNext n i = finRotate (n+1) i := by
  by_cases last : i.val = n
  · rw [show i = Fin.last n from Fin.ext last,finRotate_last]
    simp [labelledCycleNext]
  · rw [labelledCycleNext,dite_eq_right last]
    exact (finRotate_of_lt (show i.val < n by omega)).symm

/-- The actual ordered product and counit patch reads the table
of the reference face, with its closing pair in the same order. -/
theorem numberedFaceTrace_eq_hostPatch (basis : Domain d ≃ C × C) (n : ℕ)
    (pins : Fin (n+1) → Domain d) :
    numberedFaceTrace (K := K) basis pins =
      (blackFaceClosedHostPatch (hostProductTensor basis) (hostTraceTensor basis) n).evaluate pins := by
  let number : C ≃ Domain (Fintype.card C) := Fintype.equivFin C
  rw [blackFaceClosedHostPatch_matrixUnit_value,
    ← cyclicFaceWires_matrixUnit_value basis number]
  rw [faceMatrixUnitPins,cyclicFaceWires_evaluate]
  simp only [numberedFaceTrace,Equiv.apply_eq_iff_eq,cycleNext_eq_rotate]

/-- Contraction of the table with rank-one leaves keeps the
cyclic pairing of the dual leaf at a port and the primal leaf
at the next port. The length-one and empty words are included. -/
theorem numberedFaceTrace_rankOne (basis : Domain d ≃ C × C)
    (primal dual : Fin n → C → K) :
    (∑ pins : Fin n → Domain d,
      numberedFaceTrace (K := K) basis pins * ∏ i, primal i (basis (pins i)).1 * dual i (basis (pins i)).2) =
      ∏ i : Fin n, ∑ x, dual i x * primal (finRotate n i) x := by
  cases n with
  | zero => simp [numberedFaceTrace]
  | succ n =>
    simp_rw [numberedFaceTrace_eq_hostPatch]
    let leaves (i : Fin (n+1)) := Matrix.vecMulVec (primal i) (dual i)
    calc
      _ = ∑ colours : Fin (n+1) → C, ∏ i, leaves i (colours i) (colours (labelledCycleNext n i)) := by
        exact blackFaceClosedHostPatch_eq_cycle basis n leaves
      _ = Matrix.trace ((List.ofFn leaves).prod) := labelledCycleContraction_eq_trace n leaves
      _ = _ := by simpa only [cycleNext_eq_rotate] using blackFace_rankOneTrace n primal dual

/-- Reindex the pins of a face by an order-preserving choice of
numbered positions. The closed trace uses the new names only
for the external pins, leaving the original contour unchanged. -/
theorem numberedFaceTrace_rankOne_reindex {I : Type} [Fintype I] [DecidableEq I]
    (position : I ≃ Fin n) (basis : Domain d ≃ C × C) (primal dual : Fin n → C → K) :
    (∑ pins : I → Domain d,
      numberedFaceTrace (K := K) basis (pins ∘ position.symm) *
        ∏ i, primal (position i) (basis (pins i)).1 * dual (position i) (basis (pins i)).2) =
      ∏ i : Fin n, ∑ x, dual i x * primal (finRotate n i) x := by
  rw [← numberedFaceTrace_rankOne basis primal dual]
  apply Fintype.sum_equiv (position.arrowCongr (Equiv.refl (Domain d)))
  intro pins
  change _ = numberedFaceTrace basis (pins ∘ position.symm) *
    ∏ i : Fin n, primal i (basis (pins (position.symm i))).1 * dual i (basis (pins (position.symm i))).2
  let factor (i : Fin n) := primal i (basis (pins (position.symm i))).1 *
    dual i (basis (pins (position.symm i))).2
  refine congrArg (fun x : K => numberedFaceTrace basis (pins ∘ position.symm) * x) ?_
  refine (Finset.prod_congr rfl (fun i _ => ?_)).trans (position.prod_comp factor)
  change _ = primal (position i) (basis (pins (position.symm (position i)))).1 *
    dual (position i) (basis (pins (position.symm (position i)))).2
  rw [position.symm_apply_apply]

end SymPlGH.Record
