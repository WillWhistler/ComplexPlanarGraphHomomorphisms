module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedNamedTableLaw
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPlanarLift

/-!
# One named selective planar query

Each exceptional mixed row is replaced by its named ternary row and
three named unary leaves. The local table identity determines the
answer correction; the source-paid printer carries the complete
planar incidence certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- An exact standard-TM2 query from the mixed exceptional language
to the original named right language. The named row tables and local
projective identity are explicit fixed resource premises. -/
noncomputable def CaiFuMixedSelectedNamedTables.structuredFiniteQuery
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedNamedTables P table ω choice)
    (scale : P.K) (hscalar : scale ≠ 0)
    (hscale : ∀ bits : Fin 3 → Fin 2,
      table bits *
        (∏ port : Fin 3,
          if bits port = 0 then 1 else
            caiFuCor76Menu ω (choice port)) =
          scale * caiFuFourProbeExceptional bits) :
    StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P caiFuFourProbeExceptional))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList P.palette.right))
      P.bitEncoding P.bitEncoding
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (caiFuCor76MixedLanguage P caiFuFourProbeExceptional))
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right)) :=
  ({ transformProgram := caiFuMixedSelectedNamedPlanarSourceProgram P
       caiFuFourProbeExceptional resources.rows
     recoverProgram := caiFuMixedPlanarRecoveryProgram P
       caiFuFourProbeExceptional scale
     correct := fun input => by
       rw [caiFuMixedPlanarRecoveryProgram_run]
       have hchecked :
           (caiFuMixedPlanarSourceCheckedProgram P
             caiFuFourProbeExceptional).run input =
           (⟨input.val.1, input.property.wellFormed⟩ :
             CheckedRawCSP
               (caiFuCor76MixedLanguage P
                 caiFuFourProbeExceptional)) := by
         apply Subtype.ext
         exact caiFuMixedPlanarSourceCheckedProgram_run_val P
           caiFuFourProbeExceptional input
       rw [hchecked]
       rw [resources.planarSourceValue P table ω choice scale
         hscale input]
       simp [hscalar] } :
    ProgramRecovery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P caiFuFourProbeExceptional))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList P.palette.right))
      P.bitEncoding P.bitEncoding
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (caiFuCor76MixedLanguage P caiFuFourProbeExceptional))
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right))).toStructuredFiniteQuery 0

/-- The selective named construction makes exactly one planar query. -/
@[simp] theorem CaiFuMixedSelectedNamedTables.structuredFiniteQuery_queries
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedNamedTables P table ω choice)
    (scale : P.K) (hscalar : scale ≠ 0)
    (hscale : ∀ bits : Fin 3 → Fin 2,
      table bits *
        (∏ port : Fin 3,
          if bits port = 0 then 1 else
            caiFuCor76Menu ω (choice port)) =
          scale * caiFuFourProbeExceptional bits)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P caiFuFourProbeExceptional)) :
    (resources.structuredFiniteQuery P table ω choice scale
      hscalar hscale).queries input =
      [(caiFuMixedSelectedNamedPlanarSourceProgram P
        caiFuFourProbeExceptional resources.rows).run input] := rfl

/-- An exact standard-TM2 query from the mixed exceptional language
to the original named right language. The named row tables and local
projective identity are explicit fixed resource premises. -/
noncomputable def CaiFuMixedSelectedNamedTables.structuredFiniteQueryGeneral
    (P : Presentation 2)
    (sourceTable : (Fin 3 → Fin 2) → P.K)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedNamedTables P table ω choice)
    (scale : P.K) (hscalar : scale ≠ 0)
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
        (languageOfList P.palette.right)) :=
  ({ transformProgram := caiFuMixedSelectedNamedPlanarSourceProgram P
       sourceTable resources.rows
     recoverProgram := caiFuMixedPlanarRecoveryProgram P
       sourceTable scale
     correct := fun input => by
       rw [caiFuMixedPlanarRecoveryProgram_run]
       have hchecked :
           (caiFuMixedPlanarSourceCheckedProgram P
             sourceTable).run input =
           (⟨input.val.1, input.property.wellFormed⟩ :
             CheckedRawCSP
               (caiFuCor76MixedLanguage P
                 sourceTable)) := by
         apply Subtype.ext
         exact caiFuMixedPlanarSourceCheckedProgram_run_val P
           sourceTable input
       rw [hchecked]
       rw [resources.planarSourceValue_general P sourceTable table ω choice scale
         hscale input]
       simp [hscalar] } :
    ProgramRecovery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P sourceTable))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList P.palette.right))
      P.bitEncoding P.bitEncoding
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (caiFuCor76MixedLanguage P sourceTable))
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right))).toStructuredFiniteQuery 0

/-- The selective named construction makes exactly one planar query. -/
@[simp] theorem CaiFuMixedSelectedNamedTables.structuredFiniteQuery_general_queries
    (P : Presentation 2)
    (sourceTable : (Fin 3 → Fin 2) → P.K)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedNamedTables P table ω choice)
    (scale : P.K) (hscalar : scale ≠ 0)
    (hscale : ∀ bits : Fin 3 → Fin 2,
      table bits *
        (∏ port : Fin 3,
          if bits port = 0 then 1 else
            caiFuCor76Menu ω (choice port)) =
          scale * sourceTable bits)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P sourceTable)) :
    (resources.structuredFiniteQueryGeneral P sourceTable table ω choice scale
      hscalar hscale).queries input =
      [(caiFuMixedSelectedNamedPlanarSourceProgram P
        sourceTable resources.rows).run input] := rfl

end SymPlGH.Bridge
