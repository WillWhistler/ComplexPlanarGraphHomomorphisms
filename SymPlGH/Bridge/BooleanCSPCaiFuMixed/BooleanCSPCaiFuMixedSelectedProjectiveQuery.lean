module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedProjectiveTableLaw
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPlanarLift

/-!
# Projective named selective planar query

The selected rows print original labels whose unary tables may carry
nonzero projective scalars. The fixed product of those three scalars
is folded into the source-paid inverse correction once per adjoined
ternary occurrence.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped BigOperators

/-- The scalar product of the selected projective tables is nonzero. -/
theorem CaiFuMixedSelectedProjectiveTables.scalarProduct_ne_zero
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedProjectiveTables P table ω choice) :
    (∏ port : Fin 3, resources.unaryScalar port) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro port _
  exact resources.unaryScalar_ne_zero port

/-- Exact one-query reduction from any mixed ternary source using
projectively scaled named leaves. The query is a certified planar
source over the original right language. -/
noncomputable def CaiFuMixedSelectedProjectiveTables.structuredFiniteQuery
    (P : Presentation 2)
    (sourceTable table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedProjectiveTables P table ω choice)
    (scale : P.K) (hscale0 : scale ≠ 0)
    (hscale : ∀ bits : Fin 3 → Fin 2,
      table bits *
        (∏ port : Fin 3,
          if bits port = 0 then 1 else
            caiFuCor76Menu ω (choice port)) =
          scale * sourceTable bits) :
    StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P sourceTable))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList P.palette.right))
      P.bitEncoding P.bitEncoding
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (caiFuCor76MixedLanguage P sourceTable))
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right)) := by
  let total := (∏ port : Fin 3, resources.unaryScalar port) * scale
  have htotal : total ≠ 0 :=
    mul_ne_zero (resources.scalarProduct_ne_zero P table ω choice)
      hscale0
  let recovery : ProgramRecovery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P sourceTable))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList P.palette.right))
      P.bitEncoding P.bitEncoding
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (caiFuCor76MixedLanguage P sourceTable))
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right)) := {
    transformProgram := caiFuMixedSelectedNamedPlanarSourceProgram P
      sourceTable resources.rows
    recoverProgram := caiFuMixedPlanarRecoveryProgram P sourceTable total
    correct := fun input => by
       rw [caiFuMixedPlanarRecoveryProgram_run]
       have hchecked :
           (caiFuMixedPlanarSourceCheckedProgram P
             sourceTable).run input =
           (⟨input.val.1, input.property.wellFormed⟩ :
             CheckedRawCSP (caiFuCor76MixedLanguage P sourceTable)) := by
         apply Subtype.ext
         exact caiFuMixedPlanarSourceCheckedProgram_run_val P
           sourceTable input
       rw [hchecked]
       rw [resources.planarSourceValue P sourceTable table ω choice
         scale hscale input]
       have hcancel (n : ℕ) (value : P.K) :
           (total⁻¹) ^ n * (total ^ n * value) = value := by
         simp [htotal]
       exact hcancel _ _ }
  exact recovery.toStructuredFiniteQuery 0

/-- The projective selected-leaf construction has one exact planar
query, printed by the fixed named-row source program. -/
@[simp] theorem CaiFuMixedSelectedProjectiveTables.structuredFiniteQuery_queries
    (P : Presentation 2)
    (sourceTable table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedProjectiveTables P table ω choice)
    (scale : P.K) (hscale0 : scale ≠ 0)
    (hscale : ∀ bits : Fin 3 → Fin 2,
      table bits *
        (∏ port : Fin 3,
          if bits port = 0 then 1 else
            caiFuCor76Menu ω (choice port)) =
          scale * sourceTable bits)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P sourceTable)) :
    (resources.structuredFiniteQuery P sourceTable table ω choice
      scale hscale0 hscale).queries input =
      [(caiFuMixedSelectedNamedPlanarSourceProgram P sourceTable
        resources.rows).run input] := rfl

end SymPlGH.Bridge
