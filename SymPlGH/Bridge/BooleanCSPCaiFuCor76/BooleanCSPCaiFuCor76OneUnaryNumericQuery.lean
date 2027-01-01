module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryRowsProgram
public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# One named-unary numeric query and source-paid scalar recovery

The raw target word uses only the ternary label and the single original
projective unary label. The recovery multiplies one fixed field factor
per public source label. Its standard-TM2 cost is paid by the source
label list; no derived unary label is accepted as an original symbol.

The planar incidence certificate is a separate obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev N_booleanCSPCaiFuCor76OneUnaryNumericQuery := natBitEncoding
private abbrev C := RawConstraint.bitEncoding
abbrev BooleanCSPCaiFuCor76OneUnaryNumericQuery.Raw := RawInstance.complexityBitEncoding
open BooleanCSPCaiFuCor76OneUnaryNumericQuery

/-- A finite lookup of the reciprocal projective factor contributed
by each source label. The factor is `1` for the ternary label. -/
noncomputable def caiFuCor76InversePowerFactorProgram
    (P : Presentation 2) (scalar : P.K) :
    Program ℕ P.K N_booleanCSPCaiFuCor76OneUnaryNumericQuery P.bitEncoding :=
  lookupPairsProgram P
    [(1, scalar⁻¹ ^ 4), (2, scalar⁻¹ ^ 2),
     (3, scalar⁻¹), (4, scalar⁻¹ ^ 3)] 1

/-- The inverse power factor program returns the inverse scalar to the power count of a label. -/
@[simp] theorem caiFuCor76InversePowerFactorProgram_run
    (P : Presentation 2) (scalar : P.K) (label : ℕ) :
    (caiFuCor76InversePowerFactorProgram P scalar).run label =
      scalar⁻¹ ^ caiFuCor76PowerCountOfLabel label := by
  by_cases h1 : label = 1 <;>
    by_cases h2 : label = 2 <;>
    by_cases h3 : label = 3 <;>
    by_cases h4 : label = 4 <;>
    simp [caiFuCor76InversePowerFactorProgram,
      lookupPairsProgram_run, lookupPairs,
      caiFuCor76PowerCountOfLabel, h1, h2, h3, h4]

/-- Source-paid product of the per-row inverse factors. -/
noncomputable def caiFuCor76InversePowerTotalProgram
    (P : Presentation 2) (scalar : P.K) :
    Program RawInstance P.K Raw P.bitEncoding :=
  P.fieldListProduct.comp
    ((mapFramedList
      ((caiFuCor76InversePowerFactorProgram P scalar).comp
        RawConstraint.labelProgram)).comp
      RawInstance.constraintsFrameProgram)

private theorem caiFuCor76InversePower_product
    {K : Type} [CommMonoid K] (scalar : K)
    (items : List RawConstraint) :
    (items.map fun row =>
      scalar ^ caiFuCor76PowerCountOfLabel row.label).prod =
      scalar ^ (items.map fun row =>
        caiFuCor76PowerCountOfLabel row.label).sum := by
  induction items with
  | nil => simp
  | cons row rest ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons,
        pow_add]
      rw [ih]

/-- The inverse power total program returns the inverse scalar to the total power of a code. -/
@[simp] theorem caiFuCor76InversePowerTotalProgram_run
    (P : Presentation 2) (scalar : P.K)
    (code : RawInstance) :
    (caiFuCor76InversePowerTotalProgram P scalar).run code =
      scalar⁻¹ ^ caiFuCor76OneUnaryPowerTotal code := by
  simp only [caiFuCor76InversePowerTotalProgram,
    Program.comp_run, P.fieldListProduct_run,
    mapFramedList_run,
    RawInstance.constraintsFrameProgram_run]
  change (code.constraints.map fun row =>
      (caiFuCor76InversePowerFactorProgram P scalar).run
        row.label).prod = _
  have hmap : (code.constraints.map fun row =>
      (caiFuCor76InversePowerFactorProgram P scalar).run
        row.label) =
      code.constraints.map fun row =>
        scalar⁻¹ ^ caiFuCor76PowerCountOfLabel row.label := by
    apply List.map_congr_left
    intro row _
    exact caiFuCor76InversePowerFactorProgram_run P scalar row.label
  rw [hmap]
  simpa only [caiFuCor76OneUnaryPowerTotal] using
    caiFuCor76InversePower_product scalar⁻¹ code.constraints

/-- Proof-erased checked source printer, using exactly the raw
standard-TM2 row machine. -/
noncomputable def caiFuCor76OneUnaryCheckedRewriteProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (scalar ω : P.K) :
    Program
      (CheckedRawCSP (caiFuCor76TargetLanguage table ω))
      (CheckedRawCSP
        (caiFuCor76NamedPowerTargetLanguage table scalar ω))
      (checkedRawCSPBitEncoding
        (caiFuCor76TargetLanguage table ω))
      (checkedRawCSPBitEncoding
        (caiFuCor76NamedPowerTargetLanguage table scalar ω)) := by
  let source := caiFuCor76TargetLanguage table ω
  let target := caiFuCor76NamedPowerTargetLanguage table scalar ω
  let raw := caiFuCor76OneUnaryRawRewriteProgram
  let output (input : CheckedRawCSP source) :
      CheckedRawCSP target :=
    ⟨caiFuCor76OneUnaryRawRewrite input.val,
      caiFuCor76OneUnaryRawRewrite_wellFormed
        table scalar ω input.val input.property⟩
  have hpoly : PolytimeComputable
      (checkedRawCSPBitEncoding source)
      (checkedRawCSPBitEncoding target) output := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : CheckedRawCSP source => input.val)
      (function := output)
      (raw := raw.polytime)
    · intro input; rfl
    · intro input
      rw [caiFuCor76OneUnaryRawRewriteProgram_run]
      rfl
  exact Program.ofPolytime _ _ output hpoly

/-- The checked one-unary rewrite program computes the one-unary raw rewrite. -/
@[simp] theorem caiFuCor76OneUnaryCheckedRewriteProgram_run_val
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (scalar ω : P.K)
    (input : CheckedRawCSP (caiFuCor76TargetLanguage table ω)) :
    ((caiFuCor76OneUnaryCheckedRewriteProgram
      P table scalar ω).run input).val =
      caiFuCor76OneUnaryRawRewrite input.val := rfl

/-- Transport the paid inverse-factor program across the checked
source encoding without adding any new output data. -/
noncomputable def caiFuCor76CheckedInversePowerProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (scalar ω : P.K) :
    Program (CheckedRawCSP (caiFuCor76TargetLanguage table ω))
      P.K (checkedRawCSPBitEncoding
        (caiFuCor76TargetLanguage table ω)) P.bitEncoding := by
  let source := caiFuCor76TargetLanguage table ω
  let raw := caiFuCor76InversePowerTotalProgram P scalar
  have hpoly : PolytimeComputable
      (checkedRawCSPBitEncoding source) P.bitEncoding
      (fun input : CheckedRawCSP source => raw.run input.val) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : CheckedRawCSP source => input.val)
      (function := fun input : CheckedRawCSP source =>
        raw.run input.val)
      (raw := raw.polytime)
    · intro input; rfl
    · intro input; rfl
  exact Program.ofPolytime _ _
    (fun input : CheckedRawCSP source => raw.run input.val) hpoly

/-- Multiply the oracle answer by the source-paid reciprocal product. -/
noncomputable def caiFuCor76OneUnaryRecoveryProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (scalar ω : P.K) :
    Program
      (CheckedRawCSP (caiFuCor76TargetLanguage table ω) × P.K)
      P.K
      (prodBitEncoding
        (checkedRawCSPBitEncoding
          (caiFuCor76TargetLanguage table ω)) P.bitEncoding)
      P.bitEncoding := by
  let I := checkedRawCSPBitEncoding
    (caiFuCor76TargetLanguage table ω)
  let input := prodBitEncoding I P.bitEncoding
  let source := projectFirst I P.bitEncoding
  let answer := projectSecond I P.bitEncoding
  let correction :=
    (caiFuCor76CheckedInversePowerProgram P table scalar ω).comp source
  exact P.multiplicationProgram.comp (correction.fanout answer)

/-- The one-unary recovery program multiplies the answer by the inverse scalar to the total power. -/
@[simp] theorem caiFuCor76OneUnaryRecoveryProgram_run
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (scalar ω : P.K)
    (input : CheckedRawCSP (caiFuCor76TargetLanguage table ω))
    (answer : P.K) :
    (caiFuCor76OneUnaryRecoveryProgram P table scalar ω).run
        (input, answer) =
      scalar⁻¹ ^ caiFuCor76OneUnaryPowerTotal input.val *
        answer := by
  simp [caiFuCor76OneUnaryRecoveryProgram,
    caiFuCor76CheckedInversePowerProgram]

end SymPlGH.Bridge
