module

public import SymPlGH.Problem.BlackFace.BlackFaceCyclicWires
public import SymPlGH.Problem.BlackFace.BlackFaceProductPatchProgram
public import SymPlGH.Problem.BlackFace.BlackFaceNumberedPayload
public import SymPlGH.Problem.BlackFace.BlackFaceClosedValue
public import SymPlGH.Problem.BlackFace.BlackFaceHostPatchValue
/-!
# Reading the original cyclic host from its physical pins

Unbundle the matrix-unit coordinates into the two ordered ports
of each occurrence. The original wires impose precisely the
closing matrix-index equalities. This supplies the trace table
read of the actual face replacement.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH Matrix SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget
open scoped BigOperators

variable {K C : Type} [Field K] [Fintype C] [DecidableEq C] {d c : ℕ}

/-- Split a bundled word of matrix units into its physical
row and column pins. -/
def faceMatrixUnitPins (basis : Domain d ≃ C × C) (number : C ≃ Domain c)
    {n : ℕ} (word : Fin n → Domain d) : Fin (2*n) → Domain c :=
  faceMatrixPins (fun i => number (basis (word i)).1) (fun i => number (basis (word i)).2)

omit [Fintype C] in
private theorem unit_vecMulVec (a b : C) :
    Matrix.vecMulVec (fun x => if a = x then (1 : K) else 0)
        (fun y => if b = y then (1 : K) else 0) =
      Matrix.single a b 1 := by
  ext x y
  simp only [Matrix.vecMulVec_apply,Matrix.single_apply]
  by_cases first : a = x <;> by_cases second : b = y <;> simp [first,second]

private theorem coordinate_pairing (a b : C) :
    (∑ x : C, (if a = x then (1 : K) else 0) * (if b = x then 1 else 0)) =
      if a = b then 1 else 0 := by
  calc
    _ = ∑ x : C, if a = x then (if b = a then (1 : K) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases equal : a = x
      · subst x
        simp
      · simp [equal]
    _ = _ := by simp [eq_comm]

/-- The actual cyclic wires evaluate a word of matrix units to its
ordered product trace, including the closing edge and length one. -/
theorem cyclicFaceWires_matrixUnit_value (basis : Domain d ≃ C × C) (number : C ≃ Domain c)
    (n : ℕ) (word : Fin (n+1) → Domain d) :
    (cyclicFaceWires K c n).evaluate (faceMatrixUnitPins basis number word) =
      Matrix.trace (labelledPathProduct n (fun i => hostMatrixUnit basis (word i))) := by
  unfold faceMatrixUnitPins
  rw [cyclicFaceWires_evaluate,labelledPathProduct_eq_listProd]
  let left (i : Fin (n+1)) (x : C) := if (basis (word i)).1 = x then (1 : K) else 0
  let right (i : Fin (n+1)) (x : C) := if (basis (word i)).2 = x then (1 : K) else 0
  have table (i : Fin (n+1)) :
      Matrix.vecMulVec (left i) (right i) = hostMatrixUnit basis (word i) :=
    unit_vecMulVec _ _
  have trace := blackFace_rankOneTrace n left right
  simp only [table] at trace
  rw [trace]
  apply Finset.prod_congr rfl
  intro i _
  simp only [number.apply_eq_iff_eq]
  exact (coordinate_pairing _ _).symm

end SymPlGH.Record
