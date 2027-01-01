module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualPowerRowsProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualPowerRows
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerEncoding
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryNumericQuery

/-!
# Source-paid scalar correction for selective virtual unary powers

One fixed projective unary contributes a known scalar at every
printed copy. A binary label-offset machine and a field-list product
compute the inverse correction from the source row list alone.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuCor76MixedVirtualPowerRecovery := natBitEncoding
abbrev BooleanCSPCaiFuCor76MixedVirtualPowerRecovery.Raw := RawInstance.complexityBitEncoding
open BooleanCSPCaiFuCor76MixedVirtualPowerRecovery

/-- The polynomial-time program sending `label` to `scalar⁻¹ ^ caiFuCor76MixedPowerCount base
    label`. -/
noncomputable def caiFuCor76MixedInversePowerFactorProgram
    (P : Presentation 2) (scalar : P.K) (base : ℕ) :
    Program ℕ P.K N_booleanCSPCaiFuCor76MixedVirtualPowerRecovery P.bitEncoding :=
  (caiFuCor76InversePowerFactorProgram P scalar).comp
    (subtract.comp
      ((Program.identity N_booleanCSPCaiFuCor76MixedVirtualPowerRecovery).fanout (constant N_booleanCSPCaiFuCor76MixedVirtualPowerRecovery N_booleanCSPCaiFuCor76MixedVirtualPowerRecovery base)))

/-- The inverse power factor program returns the inverse scalar to the power count of a label. -/
@[simp] theorem caiFuCor76MixedInversePowerFactorProgram_run
    (P : Presentation 2) (scalar : P.K) (base label : ℕ) :
    (caiFuCor76MixedInversePowerFactorProgram P scalar base).run label =
      scalar⁻¹ ^ caiFuCor76MixedPowerCount base label := by
  simp [caiFuCor76MixedInversePowerFactorProgram,
    caiFuCor76MixedPowerCount_eq_sub]

/-- The polynomial-time program sending `code` to `scalar⁻¹ ^ caiFuCor76MixedPowerTotal base code`. -/
noncomputable def caiFuCor76MixedInversePowerTotalProgram
    (P : Presentation 2) (scalar : P.K) (base : ℕ) :
    Program RawInstance P.K Raw P.bitEncoding :=
  P.fieldListProduct.comp
    ((mapFramedList
      ((caiFuCor76MixedInversePowerFactorProgram P scalar base).comp
        RawConstraint.labelProgram)).comp
      RawInstance.constraintsFrameProgram)

private theorem caiFuCor76MixedInversePower_product
    {K : Type} [CommMonoid K] (scalar : K)
    (base : ℕ) (items : List RawConstraint) :
    (items.map fun row =>
      scalar ^ caiFuCor76MixedPowerCount base row.label).prod =
      scalar ^ (items.map fun row =>
        caiFuCor76MixedPowerCount base row.label).sum := by
  induction items with
  | nil => simp
  | cons row rest ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons,
        pow_add]
      rw [ih]

/-- The inverse power total program returns the inverse scalar to the total power of a code. -/
@[simp] theorem caiFuCor76MixedInversePowerTotalProgram_run
    (P : Presentation 2) (scalar : P.K) (base : ℕ)
    (code : RawInstance) :
    (caiFuCor76MixedInversePowerTotalProgram P scalar base).run code =
      scalar⁻¹ ^ caiFuCor76MixedPowerTotal base code := by
  simp only [caiFuCor76MixedInversePowerTotalProgram,
    Program.comp_run, P.fieldListProduct_run,
    mapFramedList_run,
    RawInstance.constraintsFrameProgram_run]
  change (code.constraints.map fun row =>
      (caiFuCor76MixedInversePowerFactorProgram P scalar base).run
        row.label).prod = _
  have hmap : (code.constraints.map fun row =>
      (caiFuCor76MixedInversePowerFactorProgram P scalar base).run
        row.label) =
      code.constraints.map fun row =>
        scalar⁻¹ ^ caiFuCor76MixedPowerCount base row.label := by
    apply List.map_congr_left
    intro row _
    exact caiFuCor76MixedInversePowerFactorProgram_run
      P scalar base row.label
  rw [hmap]
  simpa only [caiFuCor76MixedPowerTotal] using
    caiFuCor76MixedInversePower_product
      scalar⁻¹ base code.constraints

end SymPlGH.Bridge
