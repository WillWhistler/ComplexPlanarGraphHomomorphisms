module

public import SymPlGH.Problem.Four.FourPortSpinRotation
public import SymPlGH.Core.SignedPermutationMatrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-!
# Determinants on the four-port parity sectors

A pair flip preserves parity and interchanges the two labels of
either touched bit. The same pairing also partitions a diagonal
phase into one entry of each label per orbit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube)
open SymPlGH.Core
open scoped Classical BigOperators Matrix

variable {K : Type} [Field K]

/-- The parity of the four Fourier indices. -/
def fourPortOdd (s : Cube 4) : Bool :=
  (s 0).xor ((s 1).xor ((s 2).xor (s 3)))

/-- Four-bit words of a given parity. -/
abbrev FourPortParityWord (odd : Bool) := {s : Cube 4 // fourPortOdd s = odd}

/-- The set sign of all four ports at a cube point is the bit sign of its four-port parity. -/
theorem bitSetSign_fourPortOdd (s : Cube 4) :
    bitSetSign (K := K) Finset.univ s = bitSign (fourPortOdd s) := by
  have xorSign (a b : Bool) : bitSign (K := K) (a.xor b) = bitSign a * bitSign b := by
    cases a <;> cases b <;> simp [bitSign]
  simp only [bitSetSign, Fin.prod_univ_four, fourPortOdd, xorSign]
  ring

end SymPlGH.SheetSelector
