module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualEvenDSquared
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualBinaryPairFlip

/-!
# Ordered adjacent action of the actual D-squared table

The turned physical four-port boundary has input order `(v,u)` and
output order `(x,y)`. Its two disequalities send the final pair
`(u,v)` of an arbitrary open boundary to the complemented pair
`(x,y)`, preserving every earlier ordered port and charging the
double-one coefficient once.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Exact adjacent two-bit contraction in the orientation of the
published planar D-squared block. This identity includes an empty
prefix and does not assume anything about the host's table. -/
theorem caiFuDSquared_adjacentLastTensor
    (n : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n+2) => false))
    (block : PaletteFormalBoundary palette
      (fun _ : Fin 4 => true))
    (scalar : K)
    (hblock : ∀ v u x y : Fin 2,
      (block.rotate).sourceValue ![v,u,x,y] =
        scalar * (if u ≠ x then 1 else 0) *
          (if y ≠ v then 1 else 0))
    (head : Fin n → Fin 2) (x y : Fin 2) :
    (∑ u : Fin 2, ∑ v : Fin 2,
      source.sourceValue (Fin.append head ![u,v]) *
        (block.rotate).sourceValue ![v,u,x,y]) =
      scalar * source.sourceValue
        (Fin.append head ![caiFuPairFlipBit x,
          caiFuPairFlipBit y]) := by
  simp_rw [hblock]
  fin_cases x <;> fin_cases y <;>
    simp [Fin.sum_univ_two, caiFuPairFlipBit, mul_comm]

end SymPlGH.Bridge
