module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedZeroPlacedMatrix
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedPositiveInstanceTrace

/-!
# Semantic word for an unrestricted repeated-scope CSP instance

At positive global width, every raw constraint has exactly one
physical placed factor. Positive first-scope width uses the terminal
permutation route; zero first-scope width uses the already terminal
shrinking fold. This file selects those proved outputs and records
the exact literal factor order. The selector here is a mathematical
function; a costed branch machine is a separate construction.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 2048

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- Select the exact actual placed code for either first-scope width.
The branch proof is erased from the physical output. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedPlacedCode
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedScopeInput L) :
    ActualPaletteAnyWidthOperator P.palette :=
  if hzero : input.val.val.1.firstScope.length = 0 then
    (R.publicRepeatedZeroPlacedProgram P signatureEncoding).run
      ⟨input, hzero⟩
  else
    (R.publicRepeatedPositivePlacedProgram P signatureEncoding).run
      ⟨input, Nat.pos_of_ne_zero hzero⟩

/-- The explicit correction scalar attached to the branch selected
physical code. -/
noncomputable def PublicRepeatedScopeInput.factorScalar
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (input : PublicRepeatedScopeInput L) : F :=
  if hzero : input.val.val.1.firstScope.length = 0 then
    PublicRepeatedZeroInput.factorScalar R
      (⟨input, hzero⟩ : PublicRepeatedZeroInput L)
  else
    PublicRepeatedPositiveInput.factorScalar R
      (⟨input, Nat.pos_of_ne_zero hzero⟩ :
        PublicRepeatedPositiveInput L)

/-- The factor scalar of a public repeated-scope input is nonzero. -/
theorem PublicRepeatedScopeInput.factorScalar_ne_zero
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (input : PublicRepeatedScopeInput L) :
    input.factorScalar R ≠ 0 := by
  unfold PublicRepeatedScopeInput.factorScalar
  split_ifs with hzero
  · exact PublicRepeatedZeroInput.factorScalar_ne_zero R ⟨input, hzero⟩
  · exact PublicRepeatedPositiveInput.factorScalar_ne_zero R
      ⟨input, Nat.pos_of_ne_zero hzero⟩

/-- Either proved physical branch supplies a semantic diagonal letter
with its exact printed code. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedLetter
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedScopeInput L) :
    ∃ letter : ActualDiagonalWordLetter P.palette
        (input.val.val.2 + 1),
      R.publicRepeatedPlacedCode P signatureEncoding input =
        letter.gadget.asAnyWidth ∧
      letter.scalar = input.factorScalar R ∧
      letter.table = input.factorTable := by
  by_cases hzero : input.val.val.1.firstScope.length = 0
  · obtain ⟨letter, hcode, hscalar, htable⟩ :=
      R.exists_publicRepeatedZeroLetter P signatureEncoding
        ⟨input, hzero⟩
    refine ⟨letter, ?_, ?_, htable⟩
    · simpa only [FixedActualCSPRoutingResources.publicRepeatedPlacedCode,
        dite_eq_left hzero] using hcode
    · simpa only [PublicRepeatedScopeInput.factorScalar,
        dite_eq_left hzero] using hscalar
  · obtain ⟨letter, hcode, hscalar, htable⟩ :=
      R.exists_publicRepeatedPositiveLetter P signatureEncoding
        ⟨input, Nat.pos_of_ne_zero hzero⟩
    refine ⟨letter, ?_, ?_, htable⟩
    · simpa only [FixedActualCSPRoutingResources.publicRepeatedPlacedCode,
        dite_eq_right hzero] using hcode
    · simpa only [PublicRepeatedScopeInput.factorScalar,
        dite_eq_right hzero] using hscalar

/-- The unrestricted repeated row retains all nullary and nonnullary
constraints in their original chronological order. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedFactorRow
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    List (ActualPaletteAnyWidthOperator P.palette) :=
  (publicRepeatedInstanceCanonicalInputs L source).map
    (R.publicRepeatedPlacedCode P signatureEncoding)

/-- The factor row of a repeated instance has one entry per constraint. -/
theorem FixedActualCSPRoutingResources.publicRepeatedFactorRow_length
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    (R.publicRepeatedFactorRow P signatureEncoding source).length =
        source.val.constraints.length := by
  have h := congrArg List.length
    (publicRepeatedInstanceCanonicalInputs_items L source)
  simpa only [FixedActualCSPRoutingResources.publicRepeatedFactorRow,
    List.length_map] using h

omit [Field F] in
/-- Every canonical input of a repeated instance has width one less than the number of variables. -/
theorem publicRepeatedInstanceCanonicalInputs_width_of_mem
    {L : WeightedLanguage F d}
    (source : PublicRepeatedInstanceInput L)
    (input : PublicRepeatedScopeInput L)
    (hinput : input ∈ publicRepeatedInstanceCanonicalInputs L source) :
    input.val.val.2 + 1 = source.val.variableCount := by
  have hw : input.val.val.2 + 1 ∈
      (publicRepeatedInstanceCanonicalInputs L source).map
        (fun row => row.val.val.2 + 1) :=
    List.mem_map.mpr ⟨input, hinput, rfl⟩
  rw [publicRepeatedInstanceCanonicalInputs_widths] at hw
  exact (List.mem_replicate.mp hw).2

/-- A physical letter from either branch can be retyped at the
source's single declared global width without changing its code. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedLetter_atWidth
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedScopeInput L)
    {width : ℕ}
    (hwidth : input.val.val.2 + 1 = width) :
    ∃ letter : ActualDiagonalWordLetter P.palette width,
      R.publicRepeatedPlacedCode P signatureEncoding input =
        letter.gadget.asAnyWidth ∧
      letter.scalar = input.factorScalar R ∧
      letter.table = fun assignment =>
        input.factorTable (assignment ∘ Fin.cast hwidth) := by
  cases hwidth
  obtain ⟨letter, hcode, hscalar, htable⟩ :=
    R.exists_publicRepeatedLetter P signatureEncoding input
  exact ⟨letter, hcode, hscalar, htable⟩

/-- One checked semantic letter per literal public constraint,
including the nullary branch and repeated variable IDs. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedInstanceLetters
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    ∃ letters : List (ActualDiagonalWordLetter P.palette
        source.val.variableCount),
      letters.map (fun letter => letter.gadget.asAnyWidth) =
        R.publicRepeatedFactorRow P signatureEncoding source ∧
      List.Forall₂
        (fun letter input =>
          ∃ hwidth : input.val.val.2 + 1 =
              source.val.variableCount,
            letter.scalar = input.factorScalar R ∧
            letter.table = fun assignment =>
              input.factorTable (assignment ∘ Fin.cast hwidth))
        letters
        (publicRepeatedInstanceCanonicalInputs L source) := by
  let inputs := publicRepeatedInstanceCanonicalInputs L source
  have hwidth : ∀ input ∈ inputs,
      input.val.val.2 + 1 = source.val.variableCount := by
    intro input hinput
    exact publicRepeatedInstanceCanonicalInputs_width_of_mem
      source input hinput
  have hmain : ∀ rows : List (PublicRepeatedScopeInput L),
      (∀ input ∈ rows,
        input.val.val.2 + 1 = source.val.variableCount) →
      ∃ letters : List (ActualDiagonalWordLetter P.palette
          source.val.variableCount),
        letters.map (fun letter => letter.gadget.asAnyWidth) =
          rows.map (R.publicRepeatedPlacedCode P
            signatureEncoding) ∧
        List.Forall₂
          (fun letter input =>
            ∃ hwidth : input.val.val.2 + 1 =
                source.val.variableCount,
              letter.scalar = input.factorScalar R ∧
              letter.table = fun assignment =>
                input.factorTable (assignment ∘ Fin.cast hwidth))
          letters rows := by
    intro rows hrows
    induction rows with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons input rest ih =>
        have hw : input.val.val.2 + 1 =
            source.val.variableCount := hrows input (by simp)
        have hrest : ∀ row ∈ rest,
            row.val.val.2 + 1 =
              source.val.variableCount := by
          intro row hrow
          exact hrows row (by simp [hrow])
        obtain ⟨letter, hcode, hscalar, htable⟩ :=
          R.exists_publicRepeatedLetter_atWidth P
            signatureEncoding input hw
        obtain ⟨letters, hcodes, hmatches⟩ := ih hrest
        refine ⟨letter :: letters, ?_, ?_⟩
        · simp only [List.map_cons]
          rw [hcode, hcodes]
        · exact List.Forall₂.cons ⟨hw, hscalar, htable⟩
            hmatches
  obtain ⟨letters, hcodes, hmatches⟩ := hmain inputs hwidth
  exact ⟨letters, hcodes, hmatches⟩

end SymPlGH.Bridge
