module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualPowerWellFormed
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualPowerRows
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerEncoding
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualPowerRecovery
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryNumericQuery
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Numeric selective fourth-root menu query

The original fixed right symbols and temporary ternary remain in the
query. Only the four virtual menu unaries are replaced by copies of a
named original unary. Physical planarity is a separate source compiler.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable abbrev BooleanCSPCaiFuCor76MixedVirtualPowerNumericQuery.VirtualLanguage (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K) :=
  languageOfList
    (caiFuCor76MixedVirtualPresentation P table ω).palette.right
open BooleanCSPCaiFuCor76MixedVirtualPowerNumericQuery

/-- The paid numeric row printer, certified against both fixed languages. -/
noncomputable def caiFuCor76MixedVirtualPowerCheckedProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (right : CaiFuNamedRightProjectiveUnary P ω) :
    Program
      (CheckedRawCSP (VirtualLanguage P table ω))
      (CheckedRawCSP (caiFuCor76MixedLanguage P table))
      (checkedRawCSPBitEncoding (VirtualLanguage P table ω))
      (checkedRawCSPBitEncoding (caiFuCor76MixedLanguage P table)) := by
  let raw := caiFuCor76MixedVirtualPowerRewriteProgram
    P.palette.right.length right.label.val
  let output (input : CheckedRawCSP (VirtualLanguage P table ω)) :
      CheckedRawCSP (caiFuCor76MixedLanguage P table) :=
    ⟨caiFuCor76MixedVirtualPowerRewrite
        P.palette.right.length right.label.val input.val,
      caiFuCor76MixedVirtualPowerRewrite_wellFormed
        P table ω right input.val input.property⟩
  have hpoly : PolytimeComputable
      (checkedRawCSPBitEncoding (VirtualLanguage P table ω))
      (checkedRawCSPBitEncoding (caiFuCor76MixedLanguage P table))
      output := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : CheckedRawCSP
        (VirtualLanguage P table ω) => input.val)
      (function := output) (raw := raw.polytime)
    · intro input; rfl
    · intro input
      rw [caiFuCor76MixedVirtualPowerRewriteProgram_run]
      rfl
  exact Program.ofPolytime _ _ output hpoly

/-- The checked mixed virtual power program computes the mixed virtual power rewrite. -/
@[simp] theorem caiFuCor76MixedVirtualPowerCheckedProgram_run_val
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (right : CaiFuNamedRightProjectiveUnary P ω)
    (input : CheckedRawCSP (VirtualLanguage P table ω)) :
    ((caiFuCor76MixedVirtualPowerCheckedProgram
      P table ω right).run input).val =
      caiFuCor76MixedVirtualPowerRewrite
        P.palette.right.length right.label.val input.val := rfl

/-- The reciprocal scalar product reads only public source labels. -/
noncomputable def caiFuCor76MixedVirtualCheckedInverseProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (right : CaiFuNamedRightProjectiveUnary P ω) :
    Program (CheckedRawCSP (VirtualLanguage P table ω)) P.K
      (checkedRawCSPBitEncoding (VirtualLanguage P table ω))
      P.bitEncoding := by
  let raw := caiFuCor76MixedInversePowerTotalProgram
    P right.scalar P.palette.right.length
  have hpoly : PolytimeComputable
      (checkedRawCSPBitEncoding (VirtualLanguage P table ω))
      P.bitEncoding
      (fun input : CheckedRawCSP (VirtualLanguage P table ω) =>
        raw.run input.val) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : CheckedRawCSP
        (VirtualLanguage P table ω) => input.val)
      (function := fun input : CheckedRawCSP
        (VirtualLanguage P table ω) => raw.run input.val)
      (raw := raw.polytime)
    · intro input; rfl
    · intro input; rfl
  exact Program.ofPolytime _ _
    (fun input : CheckedRawCSP (VirtualLanguage P table ω) =>
      raw.run input.val) hpoly

/-- Correct one oracle answer using a source-paid inverse scalar. -/
noncomputable def caiFuCor76MixedVirtualPowerRecoveryProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (right : CaiFuNamedRightProjectiveUnary P ω) :
    Program (CheckedRawCSP (VirtualLanguage P table ω) × P.K) P.K
      (prodBitEncoding
        (checkedRawCSPBitEncoding (VirtualLanguage P table ω))
        P.bitEncoding) P.bitEncoding := by
  let I := checkedRawCSPBitEncoding (VirtualLanguage P table ω)
  let source := projectFirst I P.bitEncoding
  let answer := projectSecond I P.bitEncoding
  let correction :=
    (caiFuCor76MixedVirtualCheckedInverseProgram
      P table ω right).comp source
  exact P.multiplicationProgram.comp (correction.fanout answer)

/-- The mixed virtual power recovery program multiplies the answer by the inverse scalar to the
    total power. -/
@[simp] theorem caiFuCor76MixedVirtualPowerRecoveryProgram_run
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (right : CaiFuNamedRightProjectiveUnary P ω)
    (input : CheckedRawCSP (VirtualLanguage P table ω))
    (answer : P.K) :
    (caiFuCor76MixedVirtualPowerRecoveryProgram
      P table ω right).run (input, answer) =
      right.scalar⁻¹ ^
          caiFuCor76MixedPowerTotal P.palette.right.length input.val *
        answer := by
  simp [caiFuCor76MixedVirtualPowerRecoveryProgram,
    caiFuCor76MixedVirtualCheckedInverseProgram]

end SymPlGH.Bridge
