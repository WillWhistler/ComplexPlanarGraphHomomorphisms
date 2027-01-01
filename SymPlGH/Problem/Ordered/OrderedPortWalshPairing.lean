module

public import SymPlGH.Problem.Ising.IsingBinaryFourier

/-!
# The Walsh pairing of an ordered port list

The product of the single-colour character orthogonality laws
controls the scalar on any number of paired ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarHom.Boolean (Cube)
open SymPlGH.Core
open scoped BigOperators Classical

variable {K : Type} [Field K] {d n : ℕ}

/-- The Walsh weight of a label in the original port order. -/
def portWalshWeight (s x : Fin n → Cube d) : K :=
  ∏ i, booleanCharacter (s i) (x i)

/-- The unnormalized Walsh coefficient of a table on an ordered list. -/
def portWalshSum (f : (Fin n → Cube d) → K) (s : Fin n → Cube d) : K :=
  ∑ x, portWalshWeight s x * f x

/-- Boolean characters are preserved by ring homomorphisms. -/
theorem booleanCharacter_map {L : Type} [Field L] (map : K →+* L) (s x : Cube d) :
    map (booleanCharacter s x) = booleanCharacter s x := by
  unfold booleanCharacter
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  split_ifs <;> simp

/-- The binary Fourier transform commutes with field homomorphisms. -/
theorem binaryFourier_map {L : Type} [Field L] (map : K →+* L) (A : CubeMatrix d K) :
    binaryFourier (A.map map) = (binaryFourier A).map map := by
  ext i j
  simp [binaryFourier_apply, map_sum, map_mul, booleanCharacter_map, map_ofNat]

end SymPlGH.IsingProbes
