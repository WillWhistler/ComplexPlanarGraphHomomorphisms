module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedNamedRows
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedSourceCodeProgram

/-!
# Paid planar source for named selected leaves

The target uses only original right-language labels. The program
prints the complete numeric CSP and the physical planar incidence
code, then certifies their fixed-language validity without changing
the output bytes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPCaiFuMixedSelectedNamedSourceProgram.SourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding
open BooleanCSPCaiFuMixedSelectedNamedSourceProgram

/-- Source-paid numeric and physical printers before attaching the
fixed-language target certificate. -/
noncomputable def caiFuMixedSelectedNamedPairProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (resources : CaiFuMixedSelectedNamedRows P) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76MixedLanguage P table))
      (RawInstance × RawCode)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P table))
      SourceBits :=
  ((caiFuMixedSelectedRawRewriteProgram
      P.palette.right.length resources.ternary.val
      (fun port => (resources.unary port).val)).comp
    ((projectFirst RawInstance.complexityBitEncoding
      rawCodeBitEncoding).comp
      ((Program.identity SourceBits).restrictInput
        (predicate := RawPlanarIncidenceValid P
          (caiFuCor76MixedLanguage P table))))).fanout
    (caiFuMixedSelectedLeafSourceCodeProgram P table
      resources.ternary.val (fun port => (resources.unary port).val))

/-- The selected named pair program writes the selected raw rewrite and its geometry. -/
@[simp] theorem caiFuMixedSelectedNamedPairProgram_run
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (resources : CaiFuMixedSelectedNamedRows P)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    (caiFuMixedSelectedNamedPairProgram P table resources).run input =
      (caiFuMixedSelectedRawRewrite P.palette.right.length
          resources.ternary.val
          (fun port => (resources.unary port).val) input.val.1,
        caiFuMixedSelectedLeafCode input.val.1 input.val.2
          P.palette.right.length) := by
  change
    (((caiFuMixedSelectedRawRewriteProgram
          P.palette.right.length resources.ternary.val
          (fun port => (resources.unary port).val)).comp
        ((projectFirst RawInstance.complexityBitEncoding
          rawCodeBitEncoding).comp
          ((Program.identity SourceBits).restrictInput
            (predicate := RawPlanarIncidenceValid P
              (caiFuCor76MixedLanguage P table))))).run input,
      (caiFuMixedSelectedLeafSourceCodeProgram P table
        resources.ternary.val
        (fun port => (resources.unary port).val)).run input) = _
  simp only [Program.comp_run,
    caiFuMixedSelectedRawRewriteProgram_run,
    caiFuMixedSelectedLeafSourceCodeProgram_run,
    projectFirst_run, Program.restrictInput_run,
    Program.identity_run]

/-- One standard-TM2 printer maps the mixed language to a certified
planar source over the original named right labels. This is a syntax
and geometry theorem; exact signature values are separate. -/
noncomputable def caiFuMixedSelectedNamedPlanarSourceProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (resources : CaiFuMixedSelectedNamedRows P) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76MixedLanguage P table))
      (FixedLanguageRawPlanarIncidenceSource P
        (languageOfList P.palette.right))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P table))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList P.palette.right)) := by
  exact (caiFuMixedSelectedNamedPairProgram P table resources).certifyOutput (by
    intro input
    rw [caiFuMixedSelectedNamedPairProgram_run]
    exact resources.target_valid P table input)

/-- The selected named planar source program writes the selected raw rewrite of the instance
    together with its selected leaf code. -/
@[simp] theorem caiFuMixedSelectedNamedPlanarSourceProgram_run_val
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (resources : CaiFuMixedSelectedNamedRows P)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    ((caiFuMixedSelectedNamedPlanarSourceProgram P table resources).run
      input).val =
      (caiFuMixedSelectedRawRewrite P.palette.right.length
          resources.ternary.val
          (fun port => (resources.unary port).val) input.val.1,
        caiFuMixedSelectedLeafCode input.val.1 input.val.2
          P.palette.right.length) := by
  simp [caiFuMixedSelectedNamedPlanarSourceProgram]

end SymPlGH.Bridge
