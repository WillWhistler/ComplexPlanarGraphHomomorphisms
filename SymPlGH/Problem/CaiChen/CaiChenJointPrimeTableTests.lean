module

public import SymPlGH.Problem.CaiChen.CaiChenPrimeBOStructural
/-!
# Intrinsic tests inherited from a joint prime purification

The restriction of a jointly chosen prime-coordinate map to one table
need not be a singleton prime-coordinate map. It does satisfy the
same zero, magnitude, product-magnitude, minor, and root-covariance
tests on that table. These are the tests used in the comparison of
legal purifications.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical

variable {d : ℕ}

/-- The intrinsic tests that a table satisfies under a prime purification. -/
structure PrimePurificationTableTests
    (P : Statement.Presentation d)
    (n : ℕ)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pure : P.K → ℂ) : Prop where
  zero_iff : ∀ assignment,
    pure (f assignment) = 0 ↔ f assignment = 0
  norm_eq_iff_rootRatio :
    ∀ first second,
      f first ≠ 0 → f second ≠ 0 →
        (‖pure (f first)‖ = ‖pure (f second)‖ ↔
          ∃ order : ℕ, 0 < order ∧
            (f first / f second) ^ order = 1)
  crossNorm_eq_iff_rootRatio :
    ∀ (left right : Fin n → Fin d)
      (first second : Fin d),
      f (Fin.snoc left first) ≠ 0 →
      f (Fin.snoc right second) ≠ 0 →
      f (Fin.snoc left second) ≠ 0 →
      f (Fin.snoc right first) ≠ 0 →
        (‖pure (f (Fin.snoc left first))‖ *
            ‖pure (f (Fin.snoc right second))‖ =
          ‖pure (f (Fin.snoc left second))‖ *
            ‖pure (f (Fin.snoc right first))‖ ↔
          ∃ order : ℕ, 0 < order ∧
            ((f (Fin.snoc left first) *
                f (Fin.snoc right second)) /
              (f (Fin.snoc left second) *
                f (Fin.snoc right first))) ^ order = 1)
  minor_eq_iff :
    ∀ (left right : Fin n → Fin d)
      (first second : Fin d),
      (f (Fin.snoc left first) *
          f (Fin.snoc right second) =
        f (Fin.snoc left second) *
          f (Fin.snoc right first) ↔
        pure (f (Fin.snoc left first)) *
            pure (f (Fin.snoc right second)) =
          pure (f (Fin.snoc left second)) *
            pure (f (Fin.snoc right first)))
  root_covariance :
    ∀ first second,
      f first ≠ 0 → f second ≠ 0 →
      (∃ order : ℕ, 0 < order ∧
        (f first / f second) ^ order = 1) →
        pure (f first) = pure (f second) *
          presentationComplexEmbedding P
            (f first / f second)

/-- Every component of a jointly prime-purified finite family
satisfies the intrinsic singleton-table tests, without asking the
joint map to be a singleton prime-coordinate map. -/
theorem primeGroupPurification_component_tableTests
    {I : Type*}
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (hpure : IsPrimeGroupPurification P
      (presentationComplexEmbedding P)
      rowArity family pure)
    (index : I) :
    PrimePurificationTableTests P (rowArity index)
      (family index) pure := by
  have hcompatible := primeGroupPurification_rootCompatible
    P (presentationComplexEmbedding P)
      rowArity family pure hpure
  refine {
    zero_iff := ?_
    norm_eq_iff_rootRatio := ?_
    crossNorm_eq_iff_rootRatio := ?_
    minor_eq_iff := ?_
    root_covariance := ?_
  }
  · intro assignment
    constructor
    · intro hz
      by_contra hvalue
      exact (hcompatible.2.1 index assignment hvalue) hz
    · intro hz
      simp [hz, hcompatible.1]
  · intro first second hfirst hsecond
    exact primeGroupPurification_norm_eq_iff_rootRatio
      P (presentationComplexEmbedding P) rowArity family
        pure hpure index index first second hfirst hsecond
  · intro left right first second
      hleftFirst hrightSecond hleftSecond hrightFirst
    let a : FamilyFactor d rowArity :=
      ⟨index, Fin.snoc left first⟩
    let b : FamilyFactor d rowArity :=
      ⟨index, Fin.snoc right second⟩
    let c : FamilyFactor d rowArity :=
      ⟨index, Fin.snoc left second⟩
    let e : FamilyFactor d rowArity :=
      ⟨index, Fin.snoc right first⟩
    have h := primeGroupPurification_productNorm_eq_iff_rootRatio
      P (presentationComplexEmbedding P) rowArity family
        pure hpure [a, b] [c, e]
        (by
          intro factor hfactor
          simp at hfactor
          rcases hfactor with rfl | rfl
          · exact hleftFirst
          · exact hrightSecond)
        (by
          intro factor hfactor
          simp at hfactor
          rcases hfactor with rfl | rfl
          · exact hleftSecond
          · exact hrightFirst)
    simpa [familySourceProduct, familyFactorValue,
      a, b, c, e, norm_mul] using h
  · intro left right first second
    let a : FamilyFactor d rowArity :=
      ⟨index, Fin.snoc left first⟩
    let b : FamilyFactor d rowArity :=
      ⟨index, Fin.snoc right second⟩
    let c : FamilyFactor d rowArity :=
      ⟨index, Fin.snoc left second⟩
    let e : FamilyFactor d rowArity :=
      ⟨index, Fin.snoc right first⟩
    have h := primeGroupPurification_allProducts_eq_iff
      P (presentationComplexEmbedding P) rowArity family
        pure hpure [a, b] [c, e]
    simpa [familySourceProduct, familyFactorValue,
      a, b, c, e] using h
  · intro first second hfirst hsecond hroot
    exact hcompatible.2.2 index index first second
      hfirst hsecond hroot

end SymPlGH.Problem
