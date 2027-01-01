module

public import SymPlGH.Problem.GridActualClosureOperations
public import SymPlGH.Problem.SymmetricPositiveBinaryPayment
public import SymPlGH.Structure.Tools.Specialization
public import SymPlGH.Problem.Actual.ActualBinaryProjectivePowers

/-!
# Operations on the symmetric binary graph closure

Sections 40 and 18. The binary graph closure of an
ordinary edge contains the edge, is closed under entrywise products, series
composition and nonzero complex scalars (proved for the grid closure in
`SymPlGHGridActualClosureOperations`), and contains every zero-preserving
specialization of each of its points: the positive Hadamard powers of a
point stay in the closure, and the specialization lies in the closure of
those powers (`mem_polynomialClosure_of_specialization`). In particular the
complex conjugate of every point lies in the closure, and so does the image
of a point under a homomorphism of any group carrying its entries, or under
a monoid-with-zero endomorphism of `ℚ` on a rational point.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Structure.Tools
open scoped ComplexConjugate

variable {q : ℕ} (P : Presentation q)

/-- The binary graph closure is the polynomial closure of the grid coordinates. -/
theorem binaryGraphClosure_eq : P.binaryGraphClosure =
    polynomialClosure (embeddedGridActualCoordinates P.field (fun _ : Fin 1 => P.interaction.table)) :=
  rfl

variable {P}

/-- The binary graph closure is closed under entrywise products. -/
theorem hadamard_mem_binaryGraphClosure {A B : Fin q × Fin q → ℂ} (hA : A ∈ P.binaryGraphClosure)
    (hB : B ∈ P.binaryGraphClosure) : A * B ∈ P.binaryGraphClosure :=
  mul_mem_gridActualClosure _ _ hA hB

/-- The binary graph closure is closed under series composition. -/
theorem series_mem_binaryGraphClosure {A B : Fin q × Fin q → ℂ} (hA : A ∈ P.binaryGraphClosure)
    (hB : B ∈ P.binaryGraphClosure) : gridTableSeries A B ∈ P.binaryGraphClosure :=
  series_mem_gridActualClosure _ _ hA hB

/-- The binary graph closure is closed under scalar multiplication. -/
theorem smul_mem_binaryGraphClosure {A : Fin q × Fin q → ℂ} (hA : A ∈ P.binaryGraphClosure)
    (c : ℂ) : (fun i => c * A i) ∈ P.binaryGraphClosure :=
  scaled_mem_gridActualClosure _ _ hA c

variable (P) in
/-- The constant one lies in the binary graph closure. -/
theorem one_mem_binaryGraphClosure : (1 : Fin q × Fin q → ℂ) ∈ P.binaryGraphClosure :=
  subset_polynomialClosure _ (constOne_mem_embeddedGridActualCoordinates _ _)

/-- The binary graph closure is closed under entrywise powers. -/
theorem pow_mem_binaryGraphClosure {A : Fin q × Fin q → ℂ} (hA : A ∈ P.binaryGraphClosure)
    (n : ℕ) : A ^ n ∈ P.binaryGraphClosure := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_binaryGraphClosure P
  | succ n ih => rw [pow_succ]; exact hadamard_mem_binaryGraphClosure ih hA

variable (P) in
/-- The edge itself lies in its binary graph closure. -/
theorem edge_mem_binaryGraphClosure :
    (fun p : Fin q × Fin q => P.field.complexEmbedding (P.interaction.table p.1 p.2)) ∈
      P.binaryGraphClosure := by
  apply subset_polynomialClosure
  refine ⟨fun p => P.interaction.table p.1 p.2,
    ⟨⟨P.interaction.table, SymPlGH.PlanarBinaryGraphValue.of_mem ⟨0, rfl⟩⟩, rfl⟩, rfl⟩

/-- Section 18: a zero-preserving specialization of a point of
the closure lies in the closure. -/
theorem mem_binaryGraphClosure_of_specialization {A B : Fin q × Fin q → ℂ}
    (hA : A ∈ P.binaryGraphClosure) (special : IsZeroPreservingSpecialization A B) :
    B ∈ P.binaryGraphClosure := by
  have closure := mem_polynomialClosure_of_specialization A B special
  rw [binaryGraphClosure_eq, ← polynomialClosure_idempotent]
  refine polynomialClosure_mono ?_ closure
  rintro _ ⟨n, rfl⟩
  have power := pow_mem_binaryGraphClosure hA (n + 1)
  rw [binaryGraphClosure_eq] at power
  convert power using 1

/-- The complex conjugate of a point of the closure lies in the closure. -/
theorem conj_mem_binaryGraphClosure {A : Fin q × Fin q → ℂ} (hA : A ∈ P.binaryGraphClosure) :
    (fun i => conj (A i)) ∈ P.binaryGraphClosure :=
  mem_binaryGraphClosure_of_specialization hA
    (IsZeroPreservingSpecialization.of_monoidWithZeroHom A (starRingEnd ℂ : ℂ →*₀ ℂ))

/-- Entries read through an injective homomorphism of a group: any other
homomorphism of that group gives a point of the closure. -/
theorem mem_binaryGraphClosure_of_groupHom {Γ : Type} [CommGroup Γ] (v : Fin q × Fin q → Γ)
    (ι f : Γ →* ℂ) (injective : Function.Injective ι)
    (hA : (fun i => ι (v i)) ∈ P.binaryGraphClosure) :
    (fun i => f (v i)) ∈ P.binaryGraphClosure := by
  refine mem_binaryGraphClosure_of_specialization hA ⟨fun i h => ?_, fun m n _ same => ?_⟩
  · have unit : ι (v i) * ι (v i)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    change ι (v i) = 0 at h
    rw [h, zero_mul] at unit
    exact absurd unit zero_ne_one
  · have read (g : Γ →* ℂ) (k : Fin q × Fin q → ℕ) :
        ∏ i, g (v i) ^ k i = g (∏ i, v i ^ k i) := by
      rw [map_prod]; simp only [map_pow]
    rw [read, read] at same ⊢
    rw [injective same]

/-- Rational entries: a monoid-with-zero endomorphism of `ℚ` gives a point
of the closure. -/
theorem mem_binaryGraphClosure_of_ratHom (r : Fin q × Fin q → ℚ) (φ : ℚ →*₀ ℚ)
    (hA : (fun i => (r i : ℂ)) ∈ P.binaryGraphClosure) :
    (fun i => ((φ (r i) : ℚ) : ℂ)) ∈ P.binaryGraphClosure := by
  refine mem_binaryGraphClosure_of_specialization hA ⟨fun i h => ?_, fun m n _ same => ?_⟩
  · have : r i = 0 := by change ((r i : ℚ) : ℂ) = 0 at h; exact_mod_cast h
    simp [this]
  · have read (s : Fin q × Fin q → ℚ) (k : Fin q × Fin q → ℕ) :
        ∏ i, ((s i : ℚ) : ℂ) ^ k i = ((∏ i, s i ^ k i : ℚ) : ℂ) := by
      push_cast; rfl
    rw [read, read] at same ⊢
    have equal : ∏ i, r i ^ m i = ∏ i, r i ^ n i := by exact_mod_cast same
    have mapped : ∏ i, φ (r i) ^ m i = ∏ i, φ (r i) ^ n i := by
      have := congrArg φ equal
      simpa only [map_prod, map_pow] using this
    rw [mapped]

end SymPlGH.Structure
