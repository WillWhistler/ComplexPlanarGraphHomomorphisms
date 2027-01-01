module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnLinear
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithContract

/-!
# Ring interpretation of printed cyclic cosets

The public Smith contract prints canonical natural residues. This
module identifies its coordinate equation with the corresponding
equation in `ZMod modulus`, retaining all validity requirements and
the exact printed coefficient list.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical

/-- Evaluate one coordinate of the printed affine generator expression
in the fixed cyclic ring. -/
def ringCosetCoordinate (modulus : ℕ)
    (coset : CosetWord) (coefficients : List ℕ)
    (coordinate : Fin coset.1) : ZMod modulus :=
  ((coset.2.1[coordinate.val]?.getD 0 : ℕ) : ZMod modulus) +
    ((List.range coset.2.2.length).map fun generator =>
      ((coefficients[generator]?.getD 0 : ℕ) : ZMod modulus) *
        (((coset.2.2[generator]?.getD [])[coordinate.val]?.getD 0 : ℕ) :
          ZMod modulus)).sum

/-- Interpret a printed natural list as a total cyclic vector, using
the contract's defaulted coordinate lookup. -/
def wordVector (modulus count : ℕ)
    (word : List ℕ) : Fin count → ZMod modulus :=
  fun coordinate =>
    ((word[coordinate.val]?.getD 0 : ℕ) : ZMod modulus)

/-- Interpret the entire printed affine generator expression as one
cyclic vector. -/
def ringCosetVector (modulus : ℕ)
    (coset : CosetWord) (coefficients : List ℕ) :
    Fin coset.1 → ZMod modulus :=
  wordVector modulus coset.1 coset.2.1 +
    ((List.range coset.2.2.length).map fun generator =>
      (((coefficients[generator]?.getD 0 : ℕ) : ZMod modulus) •
        wordVector modulus coset.1
          (coset.2.2[generator]?.getD []))).sum

private theorem listFunctionSum_apply
    {Index Value : Type} [AddMonoid Value]
    (entries : List (Index → Value)) (index : Index) :
    entries.sum index = (entries.map fun entry => entry index).sum := by
  induction entries with
  | nil => simp
  | cons entry rest ih => simp [ih]

/-- Each coordinate of the coset vector with given coefficients is the corresponding ring coset
    coordinate. -/
theorem ringCosetVector_apply
    (modulus : ℕ) (coset : CosetWord)
    (coefficients : List ℕ)
    (coordinate : Fin coset.1) :
    ringCosetVector modulus coset coefficients coordinate =
      ringCosetCoordinate modulus coset coefficients coordinate := by
  simp [ringCosetVector, ringCosetCoordinate, wordVector,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    listFunctionSum_apply, Function.comp_def]

/-- The public numeric modular equality is exactly the ring equality
when the left label is already a canonical residue. -/
theorem numericCosetCoordinate_iff_ring
    (modulus : ℕ) (coset : CosetWord)
    (labels coefficients : List ℕ)
    (coordinate : Fin coset.1)
    (hlabel : labels[coordinate.val]?.getD 0 < modulus) :
    labels[coordinate.val]?.getD 0 =
        ((coset.2.1[coordinate.val]?.getD 0) +
          ((List.range coset.2.2.length).map fun generator =>
            (coefficients[generator]?.getD 0) *
              ((coset.2.2[generator]?.getD [])[coordinate.val]?.getD 0)).sum) %
          modulus ↔
      (((labels[coordinate.val]?.getD 0 : ℕ) : ZMod modulus) =
        ringCosetCoordinate modulus coset coefficients coordinate) := by
  let lhs := labels[coordinate.val]?.getD 0
  let rhs :=
    (coset.2.1[coordinate.val]?.getD 0) +
      ((List.range coset.2.2.length).map fun generator =>
        (coefficients[generator]?.getD 0) *
          ((coset.2.2[generator]?.getD [])[coordinate.val]?.getD 0)).sum
  have hcast : (rhs : ZMod modulus) =
      ringCosetCoordinate modulus coset coefficients coordinate := by
    simp [rhs, ringCosetCoordinate, Nat.cast_add,
      Nat.cast_mul, Function.comp_def]
  rw [← hcast]
  constructor
  · intro h
    change lhs = rhs % modulus at h
    change (lhs : ZMod modulus) = (rhs : ZMod modulus)
    rw [h]
    exact ZMod.natCast_mod rhs modulus
  · intro h
    change (lhs : ZMod modulus) = (rhs : ZMod modulus) at h
    change lhs = rhs % modulus
    have hmod := (ZMod.natCast_eq_natCast_iff' lhs rhs modulus).1 h
    have hlhs : lhs < modulus := hlabel
    rwa [Nat.mod_eq_of_lt hlhs] at hmod

/-- The same printed coset membership predicate with its coordinate
equations interpreted in `ZMod modulus`. -/
def CosetRingContains (modulus : ℕ)
    (coset : CosetWord) (labels : List ℕ) : Prop :=
  CosetValid modulus coset ∧
    labels.length = coset.1 ∧
    (∀ value ∈ labels, value < modulus) ∧
    ∃ coefficients : List ℕ,
      coefficients.length = coset.2.2.length ∧
      (∀ value ∈ coefficients, value < modulus) ∧
      ∀ coordinate : Fin coset.1,
        (((labels[coordinate.val]?.getD 0 : ℕ) : ZMod modulus) =
          ringCosetCoordinate modulus coset coefficients coordinate)

/-- The printed affine coset equation as an equality of modular
vectors; all numeric validity fields are unchanged. -/
def CosetVectorContains (modulus : ℕ)
    (coset : CosetWord) (labels : List ℕ) : Prop :=
  CosetValid modulus coset ∧
    labels.length = coset.1 ∧
    (∀ value ∈ labels, value < modulus) ∧
    ∃ coefficients : List ℕ,
      coefficients.length = coset.2.2.length ∧
      (∀ value ∈ coefficients, value < modulus) ∧
      wordVector modulus coset.1 labels =
        ringCosetVector modulus coset coefficients

/-- Ring membership in a coset agrees with vector membership. -/
theorem cosetRingContains_iff_vector
    (modulus : ℕ) (coset : CosetWord)
    (labels : List ℕ) :
    CosetRingContains modulus coset labels ↔
      CosetVectorContains modulus coset labels := by
  constructor
  · rintro ⟨hvalid, hlength, hlabels, coefficients,
      hcoeffLength, hcoeffBounds, hcoordinates⟩
    refine ⟨hvalid, hlength, hlabels, coefficients,
      hcoeffLength, hcoeffBounds, ?_⟩
    funext coordinate
    exact (hcoordinates coordinate).trans
      (ringCosetVector_apply modulus coset coefficients coordinate).symm
  · rintro ⟨hvalid, hlength, hlabels, coefficients,
      hcoeffLength, hcoeffBounds, hvector⟩
    refine ⟨hvalid, hlength, hlabels, coefficients,
      hcoeffLength, hcoeffBounds, ?_⟩
    intro coordinate
    exact (congrFun hvector coordinate).trans
      (ringCosetVector_apply modulus coset coefficients coordinate)

/-- Membership in a coset agrees with ring membership. -/
theorem cosetContains_iff_ring
    (modulus : ℕ) (coset : CosetWord)
    (labels : List ℕ) :
    CosetContains modulus coset labels ↔
      CosetRingContains modulus coset labels := by
  constructor
  · rintro ⟨hvalid, hlength, hlabels, coefficients,
      hcoeffLength, hcoeffBounds, hcoordinates⟩
    refine ⟨hvalid, hlength, hlabels, coefficients,
      hcoeffLength, hcoeffBounds, ?_⟩
    intro coordinate
    have hindex : coordinate.val < labels.length := by
      simpa only [hlength] using coordinate.isLt
    have hlabel : labels[coordinate.val]?.getD 0 < modulus := by
      rw [List.getElem?_eq_getElem hindex]
      exact hlabels _ (List.getElem_mem hindex)
    exact (numericCosetCoordinate_iff_ring modulus coset labels
      coefficients coordinate hlabel).1 (hcoordinates coordinate)
  · rintro ⟨hvalid, hlength, hlabels, coefficients,
      hcoeffLength, hcoeffBounds, hcoordinates⟩
    refine ⟨hvalid, hlength, hlabels, coefficients,
      hcoeffLength, hcoeffBounds, ?_⟩
    intro coordinate
    have hindex : coordinate.val < labels.length := by
      simpa only [hlength] using coordinate.isLt
    have hlabel : labels[coordinate.val]?.getD 0 < modulus := by
      rw [List.getElem?_eq_getElem hindex]
      exact hlabels _ (List.getElem_mem hindex)
    exact (numericCosetCoordinate_iff_ring modulus coset labels
      coefficients coordinate hlabel).2 (hcoordinates coordinate)

/-- A label list lies in a coset exactly when it lies in the vector form of the coset. -/
theorem cosetContains_iff_vector
    (modulus : ℕ) (coset : CosetWord)
    (labels : List ℕ) :
    CosetContains modulus coset labels ↔
      CosetVectorContains modulus coset labels :=
  (cosetContains_iff_ring modulus coset labels).trans
    (cosetRingContains_iff_vector modulus coset labels)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
