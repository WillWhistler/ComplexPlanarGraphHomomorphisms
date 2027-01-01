module

public import SymPlGH.Problem.Ordinary.OrdinaryScaledPlacement
public import SymPlGH.Problem.Native.NativeSaturatedReader

/-!
# Ordinary matrix-host multiplication on four original slots

Two equality paths carry the outer colours. The middle equality
path is read as a cap, so the joined cut reads ordinary matrix
multiplication with three copies of the wire's scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH.TwoSorted (matrixHostProductMatrix operatorContour)
open scoped Matrix Classical Kronecker

variable {C K : Type} [Fintype C] [Field K]

/-- Group four numbered physical slots into their adjacent pairs. -/
def ordinaryFourSlotEquiv (C : Type) : (Fin 4 → C) ≃ (C × C) × (C × C) :=
  (Fin.appendEquiv 2 2).symm.trans ((finTwoArrowEquiv C).prodCongr (finTwoArrowEquiv C))

omit [Fintype C] in
/-- The four-slot equivalence groups the slots in pairs. -/
@[simp] theorem ordinaryFourSlotEquiv_apply (x : Fin 4 → C) :
    ordinaryFourSlotEquiv C x = ((x 0, x 1), (x 2, x 3)) := rfl

variable [DecidableEq C] {L : OrderedTensorLibrary C K} {embed : K →+* ℂ}

def matrixHostCap :
    Matrix (Fin 0 → C) (Fin 2 → C) ℂ :=
  Matrix.of fun _ x => (1 : Matrix C C ℂ) (x 1) (x 0)

def matrixHostCapPlacement
    (wire : PlacedRectangular L embed (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ)) :
    PlacedRectangular L embed matrixHostCap where
  table := ordinaryRectangularTable (a := 2) (b := 0) (ordinaryRectangularTensor (a := 1) (b := 1) wire.table)
  actual := L.rectangular_of_boundary (a := 2) (b := 0) _ wire.actual
  scale := wire.scale
  nonzero := wire.nonzero
  read := by
    ext y x
    let l : Fin 1 → C := fun _ => x 1
    let r : Fin 1 → C := fun _ => x 0
    have pins : operatorContour x y = operatorContour l r := by
      funext i
      fin_cases i <;> rfl
    change embed (ordinaryRectangularTensor (a := 1) (b := 1) wire.table
      (operatorContour (a := 2) (b := 0) x y)) =
      wire.scale * (1 : Matrix C C ℂ) (x 1) (x 0)
    rw [pins, ordinaryRectangularTensor_contour]
    have h := congrArg (fun M : Matrix (Fin 1 → C) (Fin 1 → C) ℂ => M r l) wire.read
    change embed (wire.table r l) = wire.scale * (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ) r l at h
    have same : r = l ↔ x 1 = x 0 :=
      ⟨fun h => (congrFun h 0).symm, fun h => funext fun _ => h.symm⟩
    simpa only [Matrix.one_apply, same] using h

/-- Bend the actual equality strand into the original ordered cap. -/
def PlacedRectangular.equalityCap
    (wire : PlacedRectangular L embed (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ)) :
    PlacedRectangular L embed
      (Matrix.of fun (_ : Fin 0 → C) (x : Fin 2 → C) => (1 : Matrix C C ℂ) (x 1) (x 0)) :=
  matrixHostCapPlacement wire

/-- The equality cap has the wire scale. -/
@[simp]
theorem PlacedRectangular.equalityCap_scale
    (wire : PlacedRectangular L embed (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ)) :
    (wire.equalityCap).scale = wire.scale := rfl

variable {tables : Set (Matrix C C K)}

/-- Bend the original equality wire in the ordinary graph library. -/
def ordinaryEqualityCapPlacement
    (wire : OrdinaryScaledPlacement tables embed (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ)) :
    OrdinaryScaledPlacement tables embed
      (Matrix.of fun (_ : Fin 0 → C) (x : Fin 2 → C) => (1 : Matrix C C ℂ) (x 1) (x 0)) :=
  wire.equalityCap

/-- The equality cap placement has the wire scale. -/
@[simp]
theorem ordinaryEqualityCapPlacement_scale
    (wire : OrdinaryScaledPlacement tables embed (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ)) :
    (ordinaryEqualityCapPlacement wire).scale = wire.scale := wire.equalityCap_scale

end SymPlGH
