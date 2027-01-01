module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCor710NumericValue

/-!
# Encoded planar Cai–Fu Corollary 7.10 query

The paid physical writer from Corollary 7.6 adds one unary leaf per
ordered source port. The parity source is re-certified under the
writer's single-ternary input type, with identical encoded bytes.
The exact scalar inverse is computed from the original row count.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev BooleanCSPCaiFuCor710PlanarQuery.SourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding
open BooleanCSPCaiFuCor710PlanarQuery

/-- Re-certify the unchanged encoded parity source word for the
generic physical unary-leaf printer. The underlying machine is the
identity standard-TM2 program on the encoded source pair. -/
noncomputable def caiFuCor710SourceCastProgram
    (P : Presentation 2)
    (source : (Fin 3 → Fin 2) → P.K) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuOneTableLanguage source))
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76ExceptionalLanguage (K := P.K)))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuOneTableLanguage source))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76ExceptionalLanguage (K := P.K))) := by
  let raw := (Program.identity SourceBits).restrictInput
    (predicate := RawPlanarIncidenceValid P
      (caiFuOneTableLanguage source))
  exact raw.certifyOutput (by
    intro input
    exact (caiFuCor710AsExceptionalSource P source input).property)

/-- The source cast program keeps the underlying instance. -/
@[simp] theorem caiFuCor710SourceCastProgram_run_val
    (P : Presentation 2)
    (source : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuOneTableLanguage source)) :
    ((caiFuCor710SourceCastProgram P source).run input).val =
      input.val := rfl

/-- One costed TM2 prints the physically certified target incidence
word, with a literal ternary row and three unary leaves per source
row. The geometry proof is supplied by the reused printer. -/
noncomputable def caiFuCor710PlanarSourceProgram
    (P : Presentation 2)
    (source table : (Fin 3 → Fin 2) → P.K)
    (choice : Fin 3 → Fin 4) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuOneTableLanguage source))
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76TargetLanguage table 0))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuOneTableLanguage source))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76TargetLanguage table 0)) :=
  (caiFuCor76PlanarSourceProgram P table 0 choice).comp
    (caiFuCor710SourceCastProgram P source)

/-- The planar source program writes the physical rewrite and the leaf code. -/
@[simp] theorem caiFuCor710PlanarSourceProgram_run_val
    (P : Presentation 2)
    (source table : (Fin 3 → Fin 2) → P.K)
    (choice : Fin 3 → Fin 4)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuOneTableLanguage source)) :
    ((caiFuCor710PlanarSourceProgram
      P source table choice).run input).val =
      (caiFuCor76PhysicalRawRewrite choice input.val.1,
        caiFuCor76LeafCodeForSource input.val) := by
  simp [caiFuCor710PlanarSourceProgram]

/-- Reuse the paid row-count scalar program after the same
proof-erased source cast. -/
noncomputable def caiFuCor710PlanarRecoveryProgram
    (P : Presentation 2)
    (source : (Fin 3 → Fin 2) → P.K) (scale : P.K) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuOneTableLanguage source) × P.K)
      P.K
      (prodBitEncoding
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
          (caiFuOneTableLanguage source)) P.bitEncoding)
      P.bitEncoding := by
  let sourceEncoding := fixedLanguageRawPlanarIncidenceSourceBitEncoding
    P (caiFuOneTableLanguage source)
  let sourceProgram := projectFirst sourceEncoding P.bitEncoding
  let answerProgram := projectSecond sourceEncoding P.bitEncoding
  let cast := (caiFuCor710SourceCastProgram P source).comp
    sourceProgram
  exact (caiFuCor76PlanarRecoveryProgram P scale).comp
    (cast.fanout answerProgram)

/-- The planar recovery program multiplies the answer by `scale` to the number of constraints. -/
@[simp] theorem caiFuCor710PlanarRecoveryProgram_run
    (P : Presentation 2)
    (source : (Fin 3 → Fin 2) → P.K) (scale : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuOneTableLanguage source))
    (answer : P.K) :
    (caiFuCor710PlanarRecoveryProgram P source scale).run
      (input, answer) =
        scale ^ input.val.1.constraints.length * answer := by
  simp [caiFuCor710PlanarRecoveryProgram]

end SymPlGH.Bridge
