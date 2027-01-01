module

public import SymPlGH.Problem.Ordinary.OrdinaryHadamardCycle
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import SymPlGH.Core.Matrix.MatrixCablePassage

/-!
# The two transparent units of the ordinary Hadamard half-passage

The ordinary operator cup is the diagonal in the physical pair.
Its slide sums two orthogonal row products. The uniform
single-site unit slides twice through the four-cycle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH.CopyPartition
open scoped Matrix

variable {q : ℕ} (H : Matrix (Fin q) (Fin q) ℂ)

local notation "R" => ordinaryHadamardFourCycle H
local notation "U" => successiveCablePassage R R
private def pairUnit (q : ℕ) : Fin q × Fin q → ℂ :=
  fun p => (1 : Matrix (Fin q) (Fin q) ℂ) p.1 p.2

local notation "ω" => pairUnit q

variable (symm : ∀ a b, H a b = H b a)
  (phase : ∀ a b, H a b * star (H a b) = 1)
  (gram : H * Hᴴ = (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ))

end SymPlGH
