module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricMixedTerminal
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricUnaryEncodedHardInterface
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedSourceQuery
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPlanarTablewiseScale

/-!
# The symmetric unary seed inside the mixed Cai–Fu language

The published symmetric hardness seed uses a normalized unary
`[1,b]`; the fixed language supplies only a named projective unary
`s[1,b]`. This module pays for the per-occurrence scalar, then embeds
both seed symbols into the full mixed language without changing the
ordered incidence code.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

def caiFuSeedScale (P : Presentation 2) (scalar : P.K) :
    Fin 2 → P.K := fun label => if label = 0 then 1 else scalar

theorem caiFuSeedScale_ne_zero
    (P : Presentation 2) (scalar : P.K) (hscalar : scalar ≠ 0) :
    ∀ label, caiFuSeedScale P scalar label ≠ 0 := by
  intro label
  fin_cases label <;> simp [caiFuSeedScale, hscalar]

/-- Preserve the two numeric seed labels while switching from the
list presentation to the printer's two-label presentation. -/
noncomputable def caiFuSymmetricSeedNamedEmbedding
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (b : P.K) :
    CSPFixedLabelEmbedding
      (caiFuTableUnaryLanguage P table b)
      (caiFuCor76NamedPowerTargetLanguage table 1 b) where
  label := id
  arity_eq := by
    intro index
    fin_cases index <;> rfl
  table_eq := by
    intro index bits
    fin_cases index
    · rfl
    · change Fin 1 → Fin 2 at bits
      change (1 : P.K) *
          (if bits 0 = 0 then 1 else b) =
          (if bits 0 = 0 then 1 else b)
      simp

/-- Multiply only the seed unary by its named projective scalar,
keeping both labels and their ordered ports. -/
noncomputable def caiFuSymmetricSeedProjectiveEmbedding
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (b scalar : P.K) :
    CSPFixedLabelEmbedding
      ((caiFuCor76NamedPowerTargetLanguage table 1 b).scaleByLabel
        (caiFuSeedScale P scalar))
      (caiFuCor76NamedPowerTargetLanguage table scalar b) where
  label := id
  arity_eq := by
    intro index
    fin_cases index <;> rfl
  table_eq := by
    intro index bits
    fin_cases index
    · change table bits = (1 : P.K) * table bits
      simp
    · change Fin 1 → Fin 2 at bits
      change scalar * (if bits 0 = 0 then 1 else b) =
          scalar * ((1 : P.K) * (if bits 0 = 0 then 1 else b))
      simp

/-- A standard-TM2 reduction embeds the published normalized
two-symbol symmetric seed into the full original-plus-ternary CSP
language. It pays the named unary's projective scalar once per
occurrence and retains the complete planar incidence certificate. -/
noncomputable def caiFuSymmetricUnaryMixedStructuredFiniteQuery
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (b : P.K)
    (right : CaiFuNamedRightProjectiveUnary P b) :
    StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuTableUnaryLanguage P table b))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P table))
      P.bitEncoding P.bitEncoding
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (caiFuTableUnaryLanguage P table b))
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (caiFuCor76MixedLanguage P table)) := by
  let normalized :=
    (caiFuSymmetricSeedNamedEmbedding P table b).structuredFiniteQuery P
  let scaled := planarTablewiseScaleStructuredFiniteQuery P
    (caiFuCor76NamedPowerTargetLanguage table 1 b)
    (caiFuSeedScale P right.scalar)
    (caiFuSeedScale_ne_zero P right.scalar right.scalar_ne_zero)
  let projective :=
    CSPFixedLabelEmbedding.structuredFiniteQuery P
      (caiFuSymmetricSeedProjectiveEmbedding P table b right.scalar)
  let mixed :=
    (caiFuCor76MixedEmbedding P table b right).structuredFiniteQuery P
  exact mixed.comp (projective.comp (scaled.comp normalized))

end SymPlGH.Bridge
