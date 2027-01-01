module

public import SymPlGH.Core.AffinePolynomialClosure

/-!
# Noetherian stabilization of polynomially closed affine sets

For finitely many coordinates over a field, the polynomial ring is
Noetherian. A descending sequence of sets closed under their own
polynomial equations therefore stabilizes: their vanishing ideals form
an ascending chain. This is the finite-dimensional algebraic step used
in the unit-locus closed-submonoid argument.
-/

@[expose] public section

namespace SymPlGH

variable {ι K : Type*} [Field K] [Finite ι]

/-- Descending chains of polynomially closed finite-coordinate sets
eventually stop. The proof uses Mathlib's Hilbert basis theorem for
finitely many multivariate polynomial variables. -/
theorem polynomialClosed_antitone_stabilizes
    (sets : ℕ → Set (ι → K))
    (hclosed : ∀ n, polynomialClosure (sets n) = sets n)
    (hantitone : Antitone sets) :
    ∃ n, ∀ m, n ≤ m → sets n = sets m := by
  let ideals : ℕ →o Ideal (MvPolynomial ι K) :=
    ⟨fun n => vanishingIdeal (sets n), by
      intro n m hnm p hp x hx
      exact hp x (hantitone hnm hx)⟩
  obtain ⟨n, hn⟩ :=
    (monotone_stabilizes_iff_noetherian.mpr
      (inferInstance : IsNoetherianRing (MvPolynomial ι K))) ideals
  refine ⟨n, ?_⟩
  intro m hnm
  calc
    sets n = polynomialClosure (sets n) := (hclosed n).symm
    _ = polynomialClosure (sets m) :=
      polynomialClosure_eq_of_vanishingIdeal_eq (hn m hnm)
    _ = sets m := hclosed m

/-- Closedness relative to a fixed affine subset. For the unit-locus
argument, the subset is `det ≠ 0`; no openness property is required
for the chain-stabilization proof itself. -/
def RelativelyPolynomialClosed
    (ambient subset : Set (ι → K)) : Prop :=
  ∃ closed : Set (ι → K),
    polynomialClosure closed = closed ∧
      subset = closed ∩ ambient

omit [Finite ι] in
/-- Every relatively closed set is recovered by intersecting its
ambient polynomial closure with the fixed relative domain. -/
theorem relativelyPolynomialClosed_eq_closure_inter
    (ambient subset : Set (ι → K))
    (hclosed : RelativelyPolynomialClosed ambient subset) :
    subset = polynomialClosure subset ∩ ambient := by
  obtain ⟨closed, hclosed', rfl⟩ := hclosed
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hambient⟩
    exact ⟨subset_polynomialClosure _ ⟨hx, hambient⟩, hambient⟩
  · rintro x ⟨hx, hambient⟩
    have hsubset : closed ∩ ambient ⊆ closed := Set.inter_subset_left
    have hxclosed := polynomialClosure_mono hsubset hx
    rw [hclosed'] at hxclosed
    exact ⟨hxclosed, hambient⟩

omit [Finite ι] in
/-- A polynomial automorphism preserving the relative domain sends
relatively closed sets to relatively closed sets. -/
theorem relativelyPolynomialClosed_image_of_polynomialInverse
    (ambient subset : Set (ι → K))
    (hsubset : RelativelyPolynomialClosed ambient subset)
    (forward backward : ι → MvPolynomial ι K)
    (hleft : ∀ x : ι → K,
      polynomialTupleMap backward
          (polynomialTupleMap forward x) = x)
    (hright : ∀ x : ι → K,
      polynomialTupleMap forward
          (polynomialTupleMap backward x) = x)
    (hambient : ∀ x : ι → K,
      x ∈ ambient ↔ polynomialTupleMap forward x ∈ ambient) :
    RelativelyPolynomialClosed ambient
      (polynomialTupleMap forward '' subset) := by
  obtain ⟨closed, hclosed, hsubsetEq⟩ := hsubset
  refine ⟨polynomialTupleMap forward '' closed,
    polynomialTupleMap_image_closed_of_inverse
      forward backward hleft hright closed hclosed, ?_⟩
  rw [hsubsetEq]
  ext point
  constructor
  · rintro ⟨source, ⟨hclosedSource, hambientSource⟩, rfl⟩
    exact ⟨⟨source, hclosedSource, rfl⟩,
      (hambient source).mp hambientSource⟩
  · rintro ⟨⟨source, hclosedSource, rfl⟩, hambientImage⟩
    exact ⟨source,
      ⟨hclosedSource, (hambient source).mpr hambientImage⟩, rfl⟩

/-- Descending chains of sets closed relative to any fixed affine
domain stabilize. In particular this applies to the invertible
determinant locus once its relative closed sets are constructed. -/
theorem relativelyPolynomialClosed_antitone_stabilizes
    (ambient : Set (ι → K))
    (sets : ℕ → Set (ι → K))
    (hclosed : ∀ n, RelativelyPolynomialClosed ambient (sets n))
    (hantitone : Antitone sets) :
    ∃ n, ∀ m, n ≤ m → sets n = sets m := by
  have hambientClosed (n : ℕ) :
      polynomialClosure (polynomialClosure (sets n)) =
        polynomialClosure (sets n) :=
    polynomialClosure_idempotent _
  have hclosureAntitone :
      Antitone (fun n => polynomialClosure (sets n)) := by
    intro n m hnm
    exact polynomialClosure_mono (hantitone hnm)
  obtain ⟨n, hn⟩ := polynomialClosed_antitone_stabilizes
    (fun n => polynomialClosure (sets n))
    hambientClosed hclosureAntitone
  refine ⟨n, ?_⟩
  intro m hnm
  calc
    sets n = polynomialClosure (sets n) ∩ ambient :=
      relativelyPolynomialClosed_eq_closure_inter ambient (sets n) (hclosed n)
    _ = polynomialClosure (sets m) ∩ ambient := by rw [hn m hnm]
    _ = sets m :=
      (relativelyPolynomialClosed_eq_closure_inter ambient (sets m) (hclosed m)).symm

end SymPlGH
