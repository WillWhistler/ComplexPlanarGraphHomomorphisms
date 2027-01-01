module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateSmallParity
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55ClearedSource
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55CrossingHardness
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55PaidClearedShape
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55PairedHardness

/-!
# Cai–Fu Theorem 5.5 over a fixed original number field

A parity nonmatchgate and a non-fourth-root binary diagonal satisfy
the paid outer clearing. Unequal determinant squares give the paired
transfer. Opposite determinants give either that transfer or the
literal crossover after the paid inner-shape selection.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

/-- Any paid cleared source from Theorem 5.5 is hard at its
predecessor presentation. -/
theorem CaiFuTheorem55ClearedFourPort.structured_hard {P : Presentation 2}
    (cleared : CaiFuTheorem55ClearedFourPort P) :
    CaiFuStructuredPlanarHard P := by
  let out := caiFuFourOuterDet cleared.source.sourceValue
  let inner := caiFuFourInnerDet cleared.source.sourceValue
  by_cases squares : out ^ 2 = inner ^ 2
  · have zero : (out - inner) * (out + inner) = 0 := by linear_combination squares
    have opposite : out = -inner := eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp zero).resolve_left cleared.defect)
    obtain ⟨result⟩ := cleared.paidClearedShape opposite
    rcases result.innerShape with diagonal | anti
    · exact result.cleared.opposite_diagonal_structured_hard result.opposite diagonal
    · exact result.cleared.opposite_anti_diagonal_structured_hard result.opposite anti
  · exact cleared.regular_structured_hard squares

/-- The original-palette hard conclusion of Theorem 5.5 uses an
actual non-fourth-root diagonal and an actual parity nonmatchgate,
with named left EQᶜ₁, EQᶜ₂, and EQᶜ₃. -/
theorem caiFuTheorem55_structuredHard
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (cap : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (scale ratio : P.K) (scaleNZ : scale ≠ 0) (ratioNZ : ratio ≠ 0) (notRoot : ratio ^ 4 ≠ 1)
    (capValue : ∀ x y : Fin 2, cap.sourceValue ![x,y] =
      if x = y then (if x = 0 then scale else scale * ratio) else 0)
    (n : ℕ) (source : PaletteFormalBoundary P.palette (fun _ : Fin n => false))
    (parity : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source) ∨
      (∀ word, source.sourceValue word ≠ 0 → booleanHammingWeight word % 2 = 1))
    (outside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source)) :
    CaiFuStructuredPlanarHard P := by
  have arity := caiFuActualParityNonmatchgate_arity_ge_four P source parity outside
  obtain ⟨k, h⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  subst n
  obtain ⟨cleared⟩ := caiFuTheorem55_paidClearedSource P pin binary ternary cap scale ratio scaleNZ ratioNZ
    notRoot capValue k (by omega) source parity outside
  exact cleared.structured_hard

end SymPlGH.Bridge
