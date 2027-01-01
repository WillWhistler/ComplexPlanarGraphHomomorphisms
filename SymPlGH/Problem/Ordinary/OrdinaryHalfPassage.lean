module

public import SymPlGH.Problem.Ordinary.OrdinaryScaledPlacement
public import SymPlGH.Core.Matrix.MatrixCablePassage

/-!
# An ordinary two-slot carrier crosses one strand

The right adjacent crossing is applied first. The left
adjacent crossing follows. Both spectator wires are in
the original palette and both three-slot cuts keep their
numbered order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH.CopyPartition
open scoped Matrix Classical Kronecker

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]
  {tables : Set (Matrix C C K)} {embed : K →+* ℂ}

local notation "One" => Fin 1 → C
local notation "Pair" => C × C

/-- The first physical slot is read before the adjacent pair. -/
def ordinaryHeadPairEquiv (C : Type) : (Fin 3 → C) ≃ C × (C × C) :=
  (Fin.appendEquiv 1 2).symm.trans
    ((Equiv.funUnique (Fin 1) C).prodCongr (finTwoArrowEquiv C))

/-- The adjacent pair is read before the last slot. -/
def ordinaryPairTailEquiv (C : Type) : (Fin 3 → C) ≃ (C × C) × C :=
  (Fin.appendEquiv 2 1).symm.trans
    ((finTwoArrowEquiv C).prodCongr (Equiv.funUnique (Fin 1) C))

omit [Fintype C] [Field K] in
/-- The first strand's equality path and the arbitrary pair
map keep the head and pair in their original order. -/
theorem ordinary_head_pair_read (T : Matrix Pair Pair ℂ) :
    let e := finTwoArrowEquiv C
    let f := (Fin.appendEquiv (α := C) 1 2).symm
    (((1 : Matrix One One ℂ) ⊗ₖ T.submatrix e e).submatrix f f) =
      (((1 : Matrix C C ℂ) ⊗ₖ T).submatrix (ordinaryHeadPairEquiv C) (ordinaryHeadPairEquiv C)) := by
  intro e f
  ext y x
  have same : (f y).1 = (f x).1 ↔ y 0 = x 0 :=
    (Equiv.funUnique (Fin 1) C).injective.eq_iff.symm
  change ((1 : Matrix One One ℂ) (f y).1 (f x).1) * T (y 1,y 2) (x 1,x 2) =
    ((1 : Matrix C C ℂ) (y 0) (x 0)) * T (y 1,y 2) (x 1,x 2)
  simp only [Matrix.one_apply, same]

omit [Fintype C] [Field K] in
/-- The arbitrary pair map and the trailing equality path
keep the pair and tail in their original order. -/
theorem ordinary_pair_tail_read (T : Matrix Pair Pair ℂ) :
    let e := finTwoArrowEquiv C
    let f := (Fin.appendEquiv (α := C) 2 1).symm
    ((T.submatrix e e ⊗ₖ (1 : Matrix One One ℂ)).submatrix f f) =
      ((T ⊗ₖ (1 : Matrix C C ℂ)).submatrix (ordinaryPairTailEquiv C) (ordinaryPairTailEquiv C)) := by
  intro e f
  ext y x
  have same : (f y).2 = (f x).2 ↔ y 2 = x 2 :=
    (Equiv.funUnique (Fin 1) C).injective.eq_iff.symm
  change T (y 0,y 1) (x 0,x 1) * ((1 : Matrix One One ℂ) (f y).2 (f x).2) =
    T (y 0,y 1) (x 0,x 1) * (1 : Matrix C C ℂ) (y 2) (x 2)
  simp only [Matrix.one_apply, same]

end SymPlGH
