module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57NormalizedQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuParityDiagonalInterpolation

/-!
# Paid initial resources for Theorem 5.5

The actual non-fourth-root diagonal pays the unit right equality
needed for arbitrary-parity vacuum normalization. The actual
four-port source is then named at unit vacuum and paid by a fixed
scalar correction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Reduction.Exact

/-- The non-fourth-root right diagonal pays a unit right equality
using the named left binary and ternary parity gates. -/
theorem caiFuNonFourthDiagonal_rightEqualityFiniteQuery
    (P : Presentation 2)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (cap : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (scale ratio : P.K) (scaleNZ : scale ≠ 0) (ratioNZ : ratio ≠ 0) (notRoot : ratio ^ 4 ≠ 1)
    (capValue : ∀ x y : Fin 2, cap.sourceValue ![x,y] =
      if x = y then (if x = 0 then scale else scale * ratio) else 0) :
    let Q := P.extend [] [caiFuRightEqualitySignature (F := P.K)]
    Nonempty (StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P)) := by
  have eqTable : guoWilliamsMarkedDiagonalSignature (1 : P.K) 1 = caiFuRightEqualitySignature := by
    unfold guoWilliamsMarkedDiagonalSignature caiFuRightEqualitySignature
    congr 1
    funext word
    simp
  have wireValue (x y : Fin 2) : binary.boundary.sourceValue ![x,y] = if x = y then 1 else 0 := by
    simpa using congrFun (binary.binary_cap_table P.palette) ![x,y]
  have paid := cai_fu_parity_diagonal_interpolation_finite_query P 1 1 ternary.boundary binary.boundary cap
    scale ratio scaleNZ ratioNZ notRoot ternary.actual_ternary_table wireValue capValue
  let payable (row : SymPlGH.Statement.Signature P.K 2) : Prop :=
    let Q := P.extend [] [row]
    Nonempty (StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P))
  exact (congrArg payable eqTable).mp paid

/-- The initial paid reduction in Theorem 5.5 obtains named right
equality and a unit-vacuum even four-port nonmatchgate from an actual
non-fourth-root diagonal and a parity nonmatchgate source. -/
theorem caiFuTheorem55_paidInitialFour
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (cap : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (scale ratio : P.K) (scaleNZ : scale ≠ 0) (ratioNZ : ratio ≠ 0) (notRoot : ratio ^ 4 ≠ 1)
    (capValue : ∀ x y : Fin 2, cap.sourceValue ![x,y] =
      if x = y then (if x = 0 then scale else scale * ratio) else 0)
    (n : ℕ) (arity : 2 ≤ n)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (parity : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source) ∨
      (∀ word, source.sourceValue word ≠ 0 → booleanHammingWeight word % 2 = 1))
    (outside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source)) :
    ∃ table : (Fin 4 → Fin 2) → P.K,
      let R := P.extend [] [caiFuRightEqualitySignature (F := P.K)]
      let sig : SymPlGH.Statement.Signature P.K 2 := ⟨4, table⟩
      let Q := R.extend [] [sig]
      let row := (caiFuAppendedNamedRightTable R sig).boundary
      CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients row) ∧
      row.sourceValue ![0,0,0,0] = 1 ∧
      ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients row) ∧
      CaiFuTheorem57Resources Q ∧
      Nonempty (StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
        (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P)) := by
  let sig := caiFuRightEqualitySignature (F := P.K)
  let R := P.extend [] [sig]
  let wire := caiFuAppendedNamedRightTable P sig
  have wireValue (x y : Fin 2) : wire.boundary.sourceValue ![x,y] = if x = y then 1 else 0 :=
    wire.boundary_table ![x,y]
  obtain ⟨removeWire⟩ := caiFuNonFourthDiagonal_rightEqualityFiniteQuery P binary ternary
    cap scale ratio scaleNZ ratioNZ notRoot capValue
  obtain ⟨table, even, vacuum, matchgate, resources, ⟨removeRow⟩⟩ :=
    caiFuTheorem57Resources_of_paritySource R (pin.extendRight [sig]) (binary.extendRight [sig])
      (ternary.extendRight [sig]) wire.boundary wireValue n arity (source.extend [] [sig]) parity outside
  exact ⟨table, even, vacuum, matchgate, resources, ⟨removeWire.comp removeRow⟩⟩

end SymPlGH.Bridge
