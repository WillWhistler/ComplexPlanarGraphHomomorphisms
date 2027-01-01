module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFourScalarPowerCopy
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57RightCopyFour
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAffineSectionRootRatios
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgatePairSquareResources

/-!
# The right EQ₄ hardness branch of Theorem 5.5

The original non-fourth-root right diagonal supplies a nonaffine
even source. Either a fixed actual equality gadget or a paid
interpolation query for right EQ₄ can then invoke parity hardness.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Reduction.Exact

/-- A paid right EQ₄ query and an actual non-fourth-root right
diagonal suffice for original-palette structured hardness. -/
theorem caiFuNonFourthDiagonal_structuredHard_of_rightCopyFourFiniteQuery
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (cap : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (scale ratio : P.K) (scaleNZ : scale ≠ 0) (ratioNZ : ratio ≠ 0) (notRoot : ratio ^ 4 ≠ 1)
    (capValue : ∀ x y : Fin 2, cap.sourceValue ![x,y] =
      if x = y then (if x = 0 then scale else scale * ratio) else 0)
    (remove : let Q := P.extend [] [caiFuCopySignature (F := P.K) 4]
      StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
        (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P)) :
    CaiFuStructuredPlanarHard P := by
  have wireValue (x y : Fin 2) : binary.boundary.sourceValue ![x,y] = if x = y then 1 else 0 := by
    simpa using congrFun (binary.binary_cap_table P.palette) ![x,y]
  have even (word : Fin 2 → Fin 2) (odd : booleanHammingWeight word % 2 ≠ 0) :
      cap.sourceValue word = 0 := by
    have form : word = ![word 0,word 1] := by
      funext i
      fin_cases i <;> rfl
    rw [form, capValue]
    have different : word 0 ≠ word 1 := by
      intro same
      have weight : ∀ x y : Fin 2, x = y → booleanHammingWeight ![x,y] % 2 = 0 := by decide
      exact odd (form.symm ▸ weight (word 0) (word 1) same)
    rw [ite_eq_right different]
  exact caiFuParity_structuredHard_of_rightCopyFourFiniteQuery P pin.boundary binary.boundary ternary.boundary
    pin.boundary_table wireValue ternary.actual_ternary_table 2 cap 0 even
    (caiFuActualNonFourthDiagonal_nonaffine P cap scale ratio scaleNZ ratioNZ notRoot capValue) remove

/-- The finite projective-order Lemma 2.38 branch gives the parity
hardness conclusion of Theorem 5.5 once the paired source is actual. -/
theorem caiFuFourFiniteProjectiveOrder_structuredHard
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (caps : ActualEqualityCaps P.palette)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (support : CaiFuFourPairedOnly source.sourceValue)
    (nonsingular : (caiFuFourOuterBlock source.sourceValue).det ≠ 0)
    (finite : ∃ k : ℕ, 0 < k ∧ ∃ scalar : P.K, caiFuFourOuterBlock source.sourceValue ^ k =
      scalar • (1 : Matrix (Fin 2) (Fin 2) P.K))
    (cap : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (scale ratio : P.K) (scaleNZ : scale ≠ 0) (ratioNZ : ratio ≠ 0) (notRoot : ratio ^ 4 ≠ 1)
    (capValue : ∀ x y : Fin 2, cap.sourceValue ![x,y] =
      if x = y then (if x = 0 then scale else scale * ratio) else 0) :
    CaiFuStructuredPlanarHard P := by
  obtain ⟨remove⟩ :=
    caiFuFourFiniteProjectiveOrder_rightCopyFourFiniteQuery P caps source support nonsingular finite
  exact caiFuNonFourthDiagonal_structuredHard_of_rightCopyFourFiniteQuery P pin binary ternary
    cap scale ratio scaleNZ ratioNZ notRoot capValue remove

end SymPlGH.Bridge
