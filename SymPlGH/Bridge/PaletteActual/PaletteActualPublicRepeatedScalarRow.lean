module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedFactorScalarProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedTotalInstanceRow
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Costed exact scalar row for unrestricted repeated CSP

The same canonical public input row drives the physical factor and
fixed-field scalar programs. Each scalar is nonzero and equals that
factor's annotation, including nullary constraints and zero tables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The polynomial-time program sending `input` to `input.factorScalar R`. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedScopeScalarProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L) :
    Program (PublicRepeatedScopeInput L) P.K
      (publicRepeatedScopeInputBitEncoding L)
      (valueBitEncoding P) :=
  (presentation_value_encoding_adapters P).toStatementProgram.comp
    ((publicPlacedConstraintScalarProgram P
      R.inverseCrossingScalar R.inverseCurlScalar).comp
        (publicRepeatedRouteInputProgram L))

/-- The scope scalar program returns the factor scalar of the input. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedScopeScalarProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (input : PublicRepeatedScopeInput L) :
    (R.publicRepeatedScopeScalarProgram P).run input =
      input.factorScalar R := by
  change (publicPlacedConstraintScalarProgram P
      R.inverseCrossingScalar R.inverseCurlScalar).run
        input.val = input.factorScalar R
  by_cases hzero : input.val.val.1.firstScope.length = 0
  · unfold PublicRepeatedScopeInput.factorScalar
    rw [dite_eq_left hzero]
    exact R.publicRepeatedZero_factorScalar_eq_program P
      ⟨input, hzero⟩
  · have hpositive : 0 < input.val.val.1.firstScope.length :=
      Nat.pos_of_ne_zero hzero
    unfold PublicRepeatedScopeInput.factorScalar
    rw [dite_eq_right hzero]
    exact R.publicRepeatedPositive_factorScalar_eq_program P
      ⟨input, hpositive⟩

/-- The polynomial-time program sending `source` to `(publicRepeatedInstanceCanonicalInputs L
    source).map (fun input => input.factorScalar R)`. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedScalarRowProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L) :
    Program (PublicRepeatedInstanceInput L) (List P.K)
      (publicRepeatedInstanceInputBitEncoding L)
      (listBitEncoding (valueBitEncoding P)) :=
  (mapFramedList (R.publicRepeatedScopeScalarProgram P)).comp
    (publicRepeatedInstanceCanonicalInputsProgram L)

/-- The scalar row program lists the scalars of a repeated instance. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedScalarRowProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (source : PublicRepeatedInstanceInput L) :
    (R.publicRepeatedScalarRowProgram P).run source =
      (publicRepeatedInstanceCanonicalInputs L source).map
        (fun input => input.factorScalar R) := by
  simp [FixedActualCSPRoutingResources.publicRepeatedScalarRowProgram]

/-- Every scalar of a repeated instance is nonzero. -/
theorem FixedActualCSPRoutingResources.publicRepeatedScalarRow_nonzero
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (source : PublicRepeatedInstanceInput L) :
    ∀ value ∈ (R.publicRepeatedScalarRowProgram P).run source,
      value ≠ 0 := by
  rw [R.publicRepeatedScalarRowProgram_run]
  intro value hvalue
  obtain ⟨input, _, rfl⟩ := List.mem_map.mp hvalue
  exact input.factorScalar_ne_zero R

end SymPlGH.Bridge
