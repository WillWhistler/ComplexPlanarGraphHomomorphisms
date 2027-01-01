module

public import SymPlGH.Problem.Nonplanar.NonplanarPrimePurifiedRows
public import SymPlGH.Core.SplitPrimeCharacterField

/-!
# Exact-field lift of prime purification

The finite family of palette values already lies in one presented number
field. Distinct rational primes and the original torsion values lie in
that same field. This file builds the prime purification there and proves
that its complex embedding is exactly the purification used in the row
geometry and value-class theorems.

The group splitting is fixed with the palette, but is not an algorithm
on variable CSP instances. A finite lookup and encoded candidate-list
construction are separate machine obligations.
-/

@[expose] public section

namespace SymPlGH.Problem

variable {d : ℕ} {I : Type*}

/-- The value-group prime character, valued in the original field. -/
noncomputable def fieldPrimeValueGroupCharacter
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (J T : Type*) [Fintype J] [CommGroup T]
    (split : familyValueGroup P rowArity family ≃*
      (J → Multiplicative ℤ) × T) :
    familyValueGroup P rowArity family →* P.Kˣ := by
  letI : CharZero P.K :=
    charZero_of_injective_algebraMap (algebraMap ℚ P.K).injective
  exact Core.splitPrimeCharacterInField (F := P.K) J split
    (Subgroup.subtype (familyValueGroup P rowArity family))

/-- Complexifying the exact-field character gives the original
complex-valued prime character on every generated value. -/
theorem fieldPrimeValueGroupCharacter_toComplex
    (P : Statement.Presentation d)
    (embedding : P.K →+* ℂ)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (J T : Type*) [Fintype J] [CommGroup T]
    (split : familyValueGroup P rowArity family ≃*
      (J → Multiplicative ℤ) × T)
    (g : familyValueGroup P rowArity family) :
    (Units.map embedding.toMonoidHom)
      (fieldPrimeValueGroupCharacter P rowArity family J T split g) =
        Core.splitPrimeCharacter J split
          (embeddedValueGroupCharacter P embedding rowArity family) g := by
  letI : CharZero P.K :=
    charZero_of_injective_algebraMap (algebraMap ℚ P.K).injective
  exact Core.splitPrimeCharacterInField_toComplex
    (F := P.K) J embedding split
      (Subgroup.subtype (familyValueGroup P rowArity family)) g

/-- Extend any exact-field value-group character to a total field-valued
map, using the original value outside the group. Only local palette
values inside the group are used by the later CSP construction. -/
noncomputable def fieldPurificationOfValueGroup
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (character : familyValueGroup P rowArity family →* P.Kˣ) :
    P.K → P.K := by
  classical
  exact fun x =>
    if hx : x = 0 then 0
    else if hmem : Units.mk0 x hx ∈
        familyValueGroup P rowArity family then
      ((character ⟨Units.mk0 x hx, hmem⟩ : P.Kˣ) : P.K)
    else x

/-- On an occurring nonzero family value, the exact purification is
the chosen character of that value in the generated group. -/
theorem fieldPurificationOfValueGroup_family_nonzero
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (character : familyValueGroup P rowArity family →* P.Kˣ)
    (i : I) (assignment : Fin (rowArity i + 1) → Fin d)
    (hnonzero : family i assignment ≠ 0) :
    fieldPurificationOfValueGroup P rowArity family character
      (family i assignment) =
      ((character ⟨Units.mk0 (family i assignment) hnonzero,
        familyValue_mem_group P rowArity family i assignment
          hnonzero⟩ : P.Kˣ) : P.K) := by
  simp [fieldPurificationOfValueGroup, hnonzero,
    familyValue_mem_group P rowArity family i assignment hnonzero]

/-- Complexification commutes with extension of a field-valued
character, including zero and values outside the generated group. -/
theorem fieldPurificationOfValueGroup_toComplex
    (P : Statement.Presentation d)
    (embedding : P.K →+* ℂ)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (character : familyValueGroup P rowArity family →* P.Kˣ)
    (x : P.K) :
    embedding (fieldPurificationOfValueGroup P rowArity family
      character x) =
      purificationOfValueGroup P embedding rowArity family
        ((Units.map embedding.toMonoidHom).comp character) x := by
  by_cases hx : x = 0
  · simp [fieldPurificationOfValueGroup,
      purificationOfValueGroup, hx]
  · by_cases hmem : Units.mk0 x hx ∈
        familyValueGroup P rowArity family
    · simp [fieldPurificationOfValueGroup,
        purificationOfValueGroup, hx, hmem]
    · simp [fieldPurificationOfValueGroup,
        purificationOfValueGroup, hx, hmem]

/-- One exact-field prime purification for a chosen finite-rank
splitting. -/
noncomputable def fieldPrimePurification
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (J T : Type*) [Fintype J] [CommGroup T]
    (split : familyValueGroup P rowArity family ≃*
      (J → Multiplicative ℤ) × T) :
    P.K → P.K :=
  fieldPurificationOfValueGroup P rowArity family
    (fieldPrimeValueGroupCharacter P rowArity family J T split)

/-- The exact-field map has precisely the complex semantics of the
prime purification used in the row and interpolation results. -/
theorem fieldPrimePurification_toComplex
    (P : Statement.Presentation d)
    (embedding : P.K →+* ℂ)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (J T : Type*) [Fintype J] [CommGroup T]
    (split : familyValueGroup P rowArity family ≃*
      (J → Multiplicative ℤ) × T)
    (x : P.K) :
    embedding (fieldPrimePurification P rowArity family J T split x) =
      purificationOfValueGroup P embedding rowArity family
        (Core.splitPrimeCharacter J split
          (embeddedValueGroupCharacter P embedding rowArity family)) x := by
  rw [fieldPrimePurification,
    fieldPurificationOfValueGroup_toComplex]
  congr 1
  ext g
  exact congrArg Units.val
    (fieldPrimeValueGroupCharacter_toComplex
      P embedding rowArity family J T split g)

end SymPlGH.Problem
