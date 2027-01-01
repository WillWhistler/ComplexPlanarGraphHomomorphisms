module

public import SymPlGH.Problem.Ordinary.OrdinaryScaledPlacement

/-!
# Trace the first slot of an ordinary three-slot rectangle

The first input and output are adjacent on the contour. An
equality path closes those two ports. The four surviving
ports then return to the original rectangular cut order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH.TwoSorted (operatorContour)
open scoped Matrix Classical

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]
  {tables : Set (Matrix C C K)} {embed : K →+* ℂ}

local notation "One" => Fin 1 → C
local notation "Two" => Fin 2 → C
local notation "Three" => Fin 3 → C
local notation "axis[" x "]" => (fun _ : Fin 1 => x)

omit [DecidableEq C] [Field K] in
/-- The partial trace over the first original numbered slot. -/
def traceFirstOfThree (M : Matrix Three Three ℂ) : Matrix Two Two ℂ :=
  Matrix.of fun y x => ∑ z : C, M (Fin.append axis[z] y) (Fin.append axis[z] x)

local notation "firstCut" => (finAddFlip : Fin (4+2) ≃ Fin (2+4))
local notation "outerCut" => (finAddFlip : Fin (2+2) ≃ Fin (2+2))

omit [Fintype C] [DecidableEq C] [Field K] in
theorem trace_pins (x y : Two) (z : Two) :
    (Fin.append (m := 4) (n := 2)
      (fun i => (operatorContour x y ∘ outerCut) (Fin.castAdd 0 i)) z) ∘ firstCut =
      operatorContour (Fin.append axis[z 0] x) (Fin.append axis[z 1] y) := by
  funext j
  fin_cases j <;> rfl

/-- Close the adjacent pair of a normalized three-slot operator
with the original equality path. The other four original
positions and their values are kept exactly. -/
def PlacedRectangular.traceFirstOfThree {L : OrderedTensorLibrary C K}
    {A : Matrix Three Three ℂ}
    (F : PlacedRectangular L embed A)
    (wire : PlacedRectangular L embed (1 : Matrix One One ℂ)) :
    PlacedRectangular L embed (traceFirstOfThree A) := by
  let old := ordinaryRectangularTensor (a := 3) (b := 3) F.table
  let equality := ordinaryRectangularTensor (a := 1) (b := 1) wire.table
  let moved (p : Fin 6 → C) := old (p ∘ firstCut)
  have movedActual : moved ∈ L.values 6 :=
    L.rotateBlocks (a := 4) (b := 2) F.actual
  let joined := boundarySeamContraction (a := 4) (b := 2) (c := 0) moved equality
  have joinedActual : joined ∈ L.values 4 :=
    L.joinSeam (a := 4) (b := 2) (c := 0) movedActual wire.actual
  let result (p : Fin 4 → C) := joined (p ∘ outerCut)
  have resultActual : result ∈ L.values 4 :=
    L.rotateBlocks (a := 2) (b := 2) joinedActual
  let traced := ordinaryRectangularTable (a := 2) (b := 2) result
  refine ⟨traced, L.rectangular_of_boundary (a := 2) (b := 2) result resultActual,
    F.scale * wire.scale, mul_ne_zero F.nonzero wire.nonzero, ?_⟩
  ext y x
  change embed (joined (operatorContour x y ∘ outerCut)) =
    (F.scale * wire.scale) * ∑ z : C, A (Fin.append axis[z] y) (Fin.append axis[z] x)
  unfold joined boundarySeamContraction
  rw [map_sum]
  have coeff (u v : C) : embed (wire.table axis[v] axis[u]) =
      wire.scale * (if v = u then 1 else 0) := by
    have h := congrArg (fun M : Matrix One One ℂ => M axis[v] axis[u]) wire.read
    have same : axis[v] = axis[u] ↔ v = u :=
      ⟨fun e => congrFun e 0, fun e => funext (fun _ => e)⟩
    simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, same] using h
  have summand (z : Two) :
      embed (moved (Fin.append (fun i => (operatorContour x y ∘ outerCut) (Fin.castAdd 0 i)) z) *
        equality (Fin.append (m := 0) (n := 2) (fun j : Fin 0 => (operatorContour x y ∘ outerCut) (Fin.natAdd 4 j.rev)) z)) =
      (F.scale * wire.scale) *
        (A (Fin.append axis[z 1] y) (Fin.append axis[z 0] x) * (if z 1 = z 0 then 1 else 0)) := by
    have turn : Fin.append (m := 0) (n := 2) (fun j : Fin 0 => (operatorContour x y ∘ outerCut) (Fin.natAdd 4 j.rev)) z =
        operatorContour (a := 1) (b := 1) axis[z 0] axis[z 1] := by
      funext j
      fin_cases j <;> rfl
    change embed (old ((Fin.append (fun i => (operatorContour x y ∘ outerCut) (Fin.castAdd 0 i)) z) ∘ firstCut) *
      equality _) = _
    rw [trace_pins, turn, map_mul]
    dsimp only [old, equality]
    rw [ordinaryRectangularTensor_contour, ordinaryRectangularTensor_contour, coeff]
    have read := congrArg (fun M : Matrix Three Three ℂ =>
      M (Fin.append axis[z 1] y) (Fin.append axis[z 0] x)) F.read
    change embed (F.table _ _) = F.scale * A _ _ at read
    rw [read]
    ring
  simp_rw [summand]
  rw [← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ p : C × C,
          A (Fin.append axis[p.2] y) (Fin.append axis[p.1] x) *
            (if p.2 = p.1 then 1 else 0) :=
      Fintype.sum_equiv (finTwoArrowEquiv C) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Trace on the original unmarked palette. -/
def OrdinaryScaledPlacement.traceFirstOfThree
    {A : Matrix Three Three ℂ}
    (F : OrdinaryScaledPlacement tables embed A)
    (wire : OrdinaryScaledPlacement tables embed (1 : Matrix One One ℂ)) :
    OrdinaryScaledPlacement tables embed (traceFirstOfThree A) :=
  PlacedRectangular.traceFirstOfThree F wire

end SymPlGH
