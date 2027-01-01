module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMerges

/-!
The outer merge of coordinates with no pairs: with zero position pairs the merge is the
identification of the old coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F)

/-- **With no pairs the merge is the identification of the coordinates**: the old coordinates beside the empty
tuple of pairs. -/
theorem mergeCoordOn_zero_apply (c : Fin 0 → PositionPair F O) (a : Fin O.k) (f : Fin 0 → F.X false × F.X true)
    (b : Fin O.k) : mergeCoordOn F O 0 c (a, f) b = if a = b then 1 else 0 := by
  have h0 : mergeCoordOn F O 0 c =
      (Matrix.of fun (x : F.Tup O.sort) (y : Fin O.k × (Fin 0 → F.X false × F.X true)) =>
        adjoinedIotaOn F O 0 x y)ᴴ * O.res.ι := by
    rw [mergeCoordOn_zero]
    show (F.sectorMat O.sort * (Matrix.of fun (x : F.Tup O.sort) (y : Fin O.k × (Fin 0 → F.X false × F.X true)) =>
        adjoinedIotaOn F O 0 x y))ᴴ * (F.sectorMat O.sort * O.res.ι) = _
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F.sectorMat O.sort)ᴴ, F.sectorMat_iso O.sort,
      Matrix.one_mul]
  have hi := congrFun (congrFun O.res.iso a) b
  rw [Matrix.one_apply] at hi
  rw [h0, ← hi]
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : f = default := Subsingleton.elim _ _
  subst e
  have e2 : adjoinedIotaOn F O 0 t (a, default) = O.res.ι t a := by
    show O.res.ι t a * (1 : Matrix (Fin 0 → F.X false × F.X true) (Fin 0 → F.X false × F.X true) ℂ) default default =
      O.res.ι t a
    rw [Matrix.one_apply_eq, mul_one]
  simp only [e2]

end SymPlGH.Evaluation.Odd
