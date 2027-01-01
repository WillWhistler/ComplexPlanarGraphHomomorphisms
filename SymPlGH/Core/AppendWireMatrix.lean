module

public import SymPlGH.Core.CopyLastWireMatrix

/-!
# Appending an identity wire to rectangular matrices

An identity wire after a matrix is the Kronecker product with the
one-wire identity, reindexed by the split at the final port.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {C K : Type*} [Fintype C] [DecidableEq C] [CommSemiring K] {a b c : ℕ}

def splitLastWire (a : ℕ) : (Fin (a + 1) → C) ≃ (Fin a → C) × C :=
  (Fin.snocEquiv (fun _ : Fin (a + 1) => C)).symm.trans (Equiv.prodComm _ _)

/-- Append an identity on one wire on the right of a rectangular box. -/
def appendWireMatrix (M : Matrix (Fin a → C) (Fin b → C) K) :
    Matrix (Fin (a + 1) → C) (Fin (b + 1) → C) K :=
  (M ⊗ₖ (1 : Matrix C C K)).submatrix (splitLastWire a) (splitLastWire b)

omit [Fintype C] in
/-- Appending an identity wire gives the entry of `M` on the first coordinates when the last
    coordinates agree, and zero otherwise. -/
theorem appendWireMatrix_apply (M : Matrix (Fin a → C) (Fin b → C) K)
    (x : Fin (a + 1) → C) (y : Fin (b + 1) → C) :
    appendWireMatrix M x y =
      if x (Fin.last a) = y (Fin.last b) then M (Fin.init x) (Fin.init y) else 0 := by
  change M (Fin.init x) (Fin.init y) * (1 : Matrix C C K) (x (Fin.last a)) (y (Fin.last b)) = _
  rw [Matrix.one_apply]
  split <;> simp

/-- Appending an identity wire is multiplicative. -/
theorem appendWireMatrix_mul (M : Matrix (Fin a → C) (Fin b → C) K)
    (N : Matrix (Fin b → C) (Fin c → C) K) :
    appendWireMatrix (M * N) = appendWireMatrix M * appendWireMatrix N := by
  unfold appendWireMatrix
  rw [Matrix.submatrix_mul_equiv _ _ _ (splitLastWire b), ← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [Fintype C] in
/-- Appending an identity wire commutes with conjugate transpose. -/
theorem appendWireMatrix_adjoint [StarRing K] (M : Matrix (Fin a → C) (Fin b → C) K) :
    (appendWireMatrix M)ᴴ = appendWireMatrix Mᴴ := by
  simp only [appendWireMatrix, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- Appending an identity wire is localising the matrix to the first `a` positions. -/
theorem appendWireMatrix_eq_localize (M : Matrix (Fin a → C) (Fin a → C) K) :
    appendWireMatrix M = localizeMatrix Fin.castSuccEmb M := by
  ext x y
  have test : EqualOffPorts (Fin.castSuccEmb : Fin a ↪ Fin (a + 1)) x y ↔
      x (Fin.last a) = y (Fin.last a) := by
    constructor
    · intro all
      exact all _ (fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi)
    · intro last j outside
      have eq : j = Fin.last a := by
        by_contra hn
        exact outside (Fin.eq_castSucc_of_ne_last hn)
      simpa only [eq] using last
  rw [appendWireMatrix_apply, localizeMatrix_apply, test]
  by_cases same : x (Fin.last a) = y (Fin.last a)
  · simp only [same, ite_true]
    rfl
  · simp only [same, ite_false]

local notation "D" => copyLastWireMatrix (C := C) (K := K) (n := a)
local notation "D₊" => copyLastWireMatrix (C := C) (K := K) (n := a + 1)

/-- Copying the last original wire twice is equivalent to copying
it once and then copying that new wire. -/
theorem appendWireMatrix_copyLast_coassoc : appendWireMatrix D * D = D₊ * D := by
  ext y x
  rw [mul_copyLastWireMatrix, mul_copyLastWireMatrix, appendWireMatrix_apply]
  change (if y (Fin.last (a + 2)) = appendLastCopy x (Fin.last a.succ) then
      D (Fin.init y) (Fin.init (appendLastCopy x)) else 0) =
    (if appendLastCopy (appendLastCopy x) = y then (1 : K) else 0)
  simp only [appendLastCopy_init, appendLastCopy_eq_iff]
  by_cases same : Fin.init y = appendLastCopy x
  · have read : y (Fin.last (a + 1)).castSucc = appendLastCopy x (Fin.last (a + 1)) :=
      congrFun same _
    have entry : D (Fin.init y) x = 1 := ite_eq_left same.symm
    rw [read, entry]
    by_cases agrees : y (Fin.last (a + 2)) = appendLastCopy x (Fin.last (a + 1)) <;>
      simp only [same, agrees, and_true, ite_true, ite_false]
  · have entry : D (Fin.init y) x = 0 := ite_eq_right (Ne.symm same)
    rw [entry]
    simp only [same, and_false, ite_false, ite_self]

end SymPlGH.CopyPartition
