module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57FourPortResources
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46PaidDiagonal
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateAnyParityFour

/-!
# Paid four-port normalization for Theorem 5.7

The actual four-port nonmatchgate can be named at unit vacuum by a
fixed scalar-corrected substitution. The resulting palette carries
the named four-port source and the physical alternatives.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Reduction.Exact
open SymPlGH.GHStatement (binaryWordOfSupport)

/-- Pay the literal unit-vacuum four-port signature in the original
palette and obtain the physical resource alternatives there. -/
theorem caiFuTheorem57Resources_of_actualFour
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source))
    (vacuum : source.sourceValue ![0,0,0,0] ≠ 0)
    (outside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source)) :
    ∃ table : (Fin 4 → Fin 2) → P.K,
      let sig : SymPlGH.Statement.Signature P.K 2 := ⟨4, table⟩
      let Q := P.extend [] [sig]
      let row := (caiFuAppendedNamedRightTable P sig).boundary
      CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients row) ∧
      row.sourceValue ![0,0,0,0] = 1 ∧
      ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients row) ∧
      CaiFuTheorem57Resources Q ∧
      Nonempty (StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
        (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P)) := by
  let scale := source.sourceValue ![0,0,0,0]
  let table (word : Fin 4 → Fin 2) := source.sourceValue word / scale
  let sig : SymPlGH.Statement.Signature P.K 2 := ⟨4, table⟩
  let Q := P.extend [] [sig]
  let row := caiFuAppendedNamedRightTable P sig
  have normalizedEven : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients row.boundary) := by
    intro support odd
    change row.boundary.sourceValue (binaryWordOfSupport support) = 0
    rw [row.boundary_table]
    change caiFuActualMatchgateCoefficients source support / scale = 0
    rw [even support odd, zero_div]
  have normalizedVacuum : row.boundary.sourceValue ![0,0,0,0] = 1 := by
    rw [row.boundary_table]
    exact div_self vacuum
  have exactTable (word : Fin 4 → Fin 2) : source.sourceValue word = scale * sig.table word := by
    change source.sourceValue word = scale * (source.sourceValue word / scale)
    rw [mul_comm, div_mul_cancel₀ _ vacuum]
  have normalizedOutside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients row.boundary) := by
    intro inside
    apply outside
    have restore : (fun support =>
        scale * (show P.K from caiFuActualMatchgateCoefficients row.boundary support)) =
        caiFuActualMatchgateCoefficients source := by
      funext support
      change scale * (show P.K from row.boundary.sourceValue (binaryWordOfSupport support)) =
        source.sourceValue (binaryWordOfSupport support)
      rw [row.boundary_table]
      exact (exactTable _).symm
    rw [← restore]
    exact inside.scale scale
  refine ⟨table, normalizedEven, normalizedVacuum, normalizedOutside, ?_, ?_⟩
  · exact caiFuTheorem57Resources_of_normalizedFour Q (pin.extendRight [sig]) (binary.extendRight [sig])
      (ternary.extendRight [sig]) row.boundary normalizedEven normalizedVacuum normalizedOutside
  · exact ⟨caiFuRightSignatureStructuredFiniteQuery P sig source scale vacuum exactTable⟩

/-- Given the right equality used in the vacuum normalization,
an actual ordered nonmatchgate of either parity yields a paid
normalized four-port source and one of the four physical resources. -/
theorem caiFuTheorem57Resources_of_paritySource
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (n : ℕ) (arity : 2 ≤ n)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (parity : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source) ∨
      (∀ word, source.sourceValue word ≠ 0 → booleanHammingWeight word % 2 = 1))
    (outside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source)) :
    ∃ table : (Fin 4 → Fin 2) → P.K,
      let sig : SymPlGH.Statement.Signature P.K 2 := ⟨4, table⟩
      let Q := P.extend [] [sig]
      let row := (caiFuAppendedNamedRightTable P sig).boundary
      CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients row) ∧
      row.sourceValue ![0,0,0,0] = 1 ∧
      ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients row) ∧
      CaiFuTheorem57Resources Q ∧
      Nonempty (StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
        (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P)) := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  obtain ⟨four, evenFour, vacuumFour, outsideFour⟩ :=
    caiFuActualFourNonmatchgate_of_namedEQcTwo_anyParity
      pin binary ternary wire wireValue n arity source parity outside
  have vacuum : four.sourceValue ![0,0,0,0] ≠ 0 := by
    change four.sourceValue (binaryWordOfSupport ∅) ≠ 0 at vacuumFour
    rwa [show binaryWordOfSupport (∅ : Finset (Fin 4)) = ![0,0,0,0] by decide] at vacuumFour
  exact caiFuTheorem57Resources_of_actualFour P pin binary ternary four evenFour vacuum outsideFour

end SymPlGH.Bridge
