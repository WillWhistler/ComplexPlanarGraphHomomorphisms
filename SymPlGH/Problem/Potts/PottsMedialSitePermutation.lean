module

public import SymPlGH.Problem.Potts.PottsMedialStateFactorization
public import SymPlGH.Source.Permutation.PermutationOrbitSum
public import SymPlGH.Source.Map.MapPermutations
public import Mathlib.Tactic

/-!
# The medial site rotation on source-dart ports

Each source dart has two site ports: its own cable and the cable at its
vertex successor. The four ports around an edge site follow the cyclic
order `(r,own), (r,next), (αr,own), (αr,next)`. Pairing an own port to
the next port at its vertex predecessor creates the medial wires.

The resulting face permutation splits into source-face cycles and
source-vertex cycles. This finite rotation statement is independent of
any signature palette or numerical port encoding.
-/

@[expose] public section

namespace SymPlGH.Problem.PottsMedial

open SymPlGH.Source
open SymPlGH.Source.Permutation

variable {α : Type*}

/-- Rotate the four ports at each source edge site. `false` is the own
port and `true` is the successor port. -/
def siteRotation (pairing : Equiv.Perm α)
    (hinvolutive : Function.Involutive pairing) :
    Equiv.Perm (α × Bool) where
  toFun
    | (dart, false) => (dart, true)
    | (dart, true) => (pairing dart, false)
  invFun
    | (dart, false) => (pairing dart, true)
    | (dart, true) => (dart, false)
  left_inv := by
    rintro ⟨dart, side⟩
    cases side <;> simp [hinvolutive dart]
  right_inv := by
    rintro ⟨dart, side⟩
    cases side <;> simp [hinvolutive dart]

/-- Pair site ports along the medial strands around source vertices. -/
def wirePairing (rotation : Equiv.Perm α) :
    Equiv.Perm (α × Bool) where
  toFun
    | (dart, false) => (rotation.symm dart, true)
    | (dart, true) => (rotation dart, false)
  invFun
    | (dart, false) => (rotation.symm dart, true)
    | (dart, true) => (rotation dart, false)
  left_inv := by
    rintro ⟨dart, side⟩
    cases side <;> simp
  right_inv := by
    rintro ⟨dart, side⟩
    cases side <;> simp

/-- The wire pairing is an involution. -/
theorem wirePairing_involutive (rotation : Equiv.Perm α) :
    Function.Involutive (wirePairing rotation) := by
  rintro ⟨dart, side⟩
  cases side <;> simp [wirePairing]

/-- The wire pairing has no fixed points. -/
theorem wirePairing_fixedPointFree
    (rotation : Equiv.Perm α) (port : α × Bool) :
    wirePairing rotation port ≠ port := by
  rcases port with ⟨dart, side⟩
  cases side <;> simp [wirePairing]

/-- The own-port face cycles count the source faces, because they
traverse the same permutation in reverse. -/
theorem reverseFace_orbitCount
    [Fintype α] [DecidableEq α]
    (rotation pairing : Equiv.Perm α)
    (hinvolutive : Function.Involutive pairing) :
    orbitCount (pairing * rotation.symm) =
      orbitCount (rotation * pairing) := by
  have hpairInv : pairing⁻¹ = pairing := by
    ext dart
    have h := hinvolutive (pairing⁻¹ dart)
    simpa using h.symm
  calc
    orbitCount (pairing * rotation.symm) =
        orbitCount (rotation * pairing)⁻¹ := by
      congr 1
      ext dart
      simp [Equiv.Perm.mul_apply, hpairInv]
    _ = orbitCount (rotation * pairing) := orbitCount_inv _

end SymPlGH.Problem.PottsMedial
