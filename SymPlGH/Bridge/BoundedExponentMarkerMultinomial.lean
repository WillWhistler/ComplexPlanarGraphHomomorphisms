module

public import SymPlGH.Complexity.Structured.UnaryMultinomial
public import SymPlGH.Core.BoundedMonomialRowPowerTable

/-!
# Marker multinomial for a fixed coordinate set

A bounded exponent table over a fixed finite coordinate set has one
unary marker block per coordinate. The costed marker multinomial
machine computes exactly the natural factor appearing in the direct
matrix row-power table. This theorem identifies the semantic target
for a later program that prints those marker blocks from the supplied
bounded exponent word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Canonical fixed-coordinate marker table for a bounded exponent. -/
noncomputable def boundedExponentMarkerBlocks
    (power : ℕ) (s : BoundedMonomialExponent X power) :
    List (List Unit) :=
  List.ofFn fun i : Fin (Fintype.card X) =>
    List.replicate (s.1 ((Fintype.equivFin X).symm i)).val ()

/-- An `ofFn` unary marker table has exactly its source coefficient
under the marker multinomial program. -/
private theorem markerMultinomial_ofFn
    {n : ℕ} (f : Fin n → ℕ) :
    markerMultinomial
        (List.ofFn fun i => List.replicate (f i) ()) =
      Nat.multinomial Finset.univ f := by
  rw [markerMultinomial_eq_factorial_quotient]
  simp [Nat.multinomial, List.length_flatten,
    List.map_ofFn, List.sum_ofFn, List.prod_ofFn]

omit [DecidableEq X] in
/-- The source-paid multinomial primitive returns precisely the
multinomial factor of the direct bounded row-power coefficient. -/
theorem boundedExponentMarkerMultinomial_eq
    (power : ℕ) (s : BoundedMonomialExponent X power) :
    multinomialFromMarkerBlocks.run
        (boundedExponentMarkerBlocks power s) =
      Nat.multinomial Finset.univ
        (fun x : X => (s.1 x).val) := by
  rw [multinomialFromMarkerBlocks_run]
  rw [boundedExponentMarkerBlocks,
    markerMultinomial_ofFn]
  simp only [Nat.multinomial]
  rw [Equiv.sum_comp (Fintype.equivFin X).symm
    (fun x : X => (s.1 x).val)]
  rw [Equiv.prod_comp (Fintype.equivFin X).symm
    (fun x : X => (s.1 x).val.factorial)]

end SymPlGH.Bridge
