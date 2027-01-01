module

public import SymPlGH.Encoding.List
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-!
# Uniform bit bound for lists over one fixed finite domain

The witness-table fold keeps a current tuple of constant physical
length while its finite-domain values change. A uniform bound on each
`Fin d` symbol turns that length invariant into a source-paid state
bound, even for empty domains and malformed input tuples.
-/

@[expose] public section

namespace SymPlGH

/-- One fixed-domain bound on the binary length of every state. The
sum avoids a special case for an empty domain. -/
def finBitEncodingUniformBound (d : ℕ) : ℕ :=
  ∑ value : Fin d, (finBitEncoding d).size value

/-- Every element of `Fin d` has encoded size at most a bound depending only on `d`. -/
theorem finBitEncoding_size_le_uniformBound
    (d : ℕ) (value : Fin d) :
    (finBitEncoding d).size value ≤
      finBitEncodingUniformBound d := by
  classical
  have h := Finset.sum_le_sum_of_subset
    (f := fun state : Fin d => (finBitEncoding d).size state)
    (show ({value} : Finset (Fin d)) ⊆ Finset.univ by simp)
  simpa [finBitEncodingUniformBound] using h

/-- The complete framed tuple has a linear bit bound in its physical
length, with a constant depending only on the fixed domain. -/
theorem finListBitEncoding_size_le_uniformBound
    (d : ℕ) (values : List (Fin d)) :
    (listBitEncoding (finBitEncoding d)).size values ≤
      2 * (values.length * (finBitEncodingUniformBound d + 1) + 1) := by
  exact listBitEncoding_size_le (finBitEncoding d) values
    (finBitEncodingUniformBound d)
    (fun value _ => finBitEncoding_size_le_uniformBound d value)

end SymPlGH
