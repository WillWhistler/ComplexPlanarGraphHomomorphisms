module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76PhysicalWriter

/-!
# Encoded planar source program for Cai–Fu Corollary 7.6

The numeric physical printer and proof-erased raw-code encoding use
identical bytes on the checked source. The target certificate is then
attached without adding output data or computational cost.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPCaiFuCor76SourceProgram.SourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding
open BooleanCSPCaiFuCor76SourceProgram

/-- The paid numeric map printer is transported to the typed
enlarged `RawCode`, with the exact same physical encoding. -/
noncomputable def caiFuCor76LeafSourceCodeProgram
    (P : Presentation 2)
    (choice : Fin 3 → Fin 4) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76ExceptionalLanguage (K := P.K)))
      RawCode
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76ExceptionalLanguage (K := P.K)))
      rawCodeBitEncoding := by
  let numeric := physicalBooleanCSPBaseNumericProgram.comp
    (caiFuCor76PhysicalPairProgram choice)
  let inputMap :
      FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76ExceptionalLanguage (K := P.K)) →
      RawInstance × RawCode := Subtype.val
  let function :
      FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76ExceptionalLanguage (K := P.K)) →
      RawCode := fun input => caiFuCor76LeafCodeForSource input.val
  have hinput : ∀ input,
      SourceBits.encode (inputMap input) =
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
          (caiFuCor76ExceptionalLanguage (K := P.K))).encode input := by
    intro input
    rfl
  have houtput : ∀ input,
      numericCodeBitEncoding.encode (numeric.run (inputMap input)) =
        rawCodeBitEncoding.encode (function input) := by
    intro input
    rw [show numeric.run (inputMap input) =
      (caiFuCor76LeafCodeForSource input.val).toNumeric from by
        exact caiFuCor76PhysicalNumericProgram_exact P input choice]
    exact rawCode_toNumeric_encode _
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      inputMap function hinput houtput numeric.outputSize
    polytime := PolytimeComputable.transport_encoding
      inputMap function hinput houtput numeric.polytime }

/-- The leaf source code program computes the leaf code of the source. -/
@[simp] theorem caiFuCor76LeafSourceCodeProgram_run
    (P : Presentation 2) (choice : Fin 3 → Fin 4)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76ExceptionalLanguage (K := P.K))) :
    (caiFuCor76LeafSourceCodeProgram P choice).run input =
      caiFuCor76LeafCodeForSource input.val := rfl

/-- One standard-TM2 source program prints the rewritten numeric CSP
and its explicit complete planar incidence code, then adds the
checked target certificate without output bytes. -/
noncomputable def caiFuCor76PlanarSourceProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (imaginary : P.K)
    (choice : Fin 3 → Fin 4) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76ExceptionalLanguage (K := P.K)))
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76TargetLanguage table imaginary))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76ExceptionalLanguage (K := P.K)))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76TargetLanguage table imaginary)) := by
  let source := (Program.identity SourceBits).restrictInput
    (predicate := RawPlanarIncidenceValid P
      (caiFuCor76ExceptionalLanguage (K := P.K)))
  let code := (projectFirst RawInstance.complexityBitEncoding
    rawCodeBitEncoding).comp source
  let rewritten := (caiFuCor76PhysicalRawRewriteProgram choice).comp code
  let target := caiFuCor76LeafSourceCodeProgram P choice
  let pair := rewritten.fanout target
  exact pair.certifyOutput (by
    intro input
    change RawPlanarIncidenceValid P
      (caiFuCor76TargetLanguage table imaginary)
      (caiFuCor76PhysicalRawRewrite choice input.val.1,
        caiFuCor76LeafCodeForSource input.val)
    exact caiFuCor76LeafCodeForSource_valid
      P input table imaginary choice)

/-- The planar source program computes the planar source of each input for a menu choice. -/
@[simp] theorem caiFuCor76PlanarSourceProgram_run_val
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (imaginary : P.K)
    (choice : Fin 3 → Fin 4)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76ExceptionalLanguage (K := P.K))) :
    ((caiFuCor76PlanarSourceProgram
      P table imaginary choice).run input).val =
      (caiFuCor76PhysicalRawRewrite choice input.val.1,
        caiFuCor76LeafCodeForSource input.val) := rfl

end SymPlGH.Bridge
