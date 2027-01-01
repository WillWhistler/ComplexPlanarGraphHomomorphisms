module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55OuterPivot
public import SymPlGH.Problem.Binary.BinaryAffineQuadraticWeight

/-!
# Paid source preparation for Theorem 5.5

An actual parity nonmatchgate and non-fourth-root diagonal produce
a literal outer-diagonal four-port nonmatchgate. The composed query
pays the initial equality, all flip and chord marks, and every
normalized four-port child before using the original oracle.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Reduction.Exact
open SymPlGH.GHStatement (binaryOneSupport binaryOneSupport_card binarySupportEquiv binaryWordOfSupport)

/-- Use the named low parity rows, an actual unit right equality,
and the actual diagonal as the fixed data throughout Theorem 5.5. -/
def CaiFuTheorem55Resources.ofNamedGates
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (wireValue : wire.sourceValue = fun bits : Fin 2 → Fin 2 => if bits 0 = bits 1 then 1 else 0)
    (cap : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (scale ratio : P.K) (scaleNZ : scale ≠ 0) (ratioNZ : ratio ≠ 0) (notRoot : ratio ^ 4 ≠ 1)
    (capValue : ∀ x y : Fin 2, cap.sourceValue ![x,y] =
      if x = y then (if x = 0 then scale else scale * ratio) else 0) :
    CaiFuTheorem55Resources P where
  pin := pin
  binary := binary
  ternary := ternary
  caps := {
    cap
      | false => binary.boundary
      | true => wire
    value side := by
      cases side
      · exact binary.binary_cap_table P.palette
      · exact wireValue }
  interpolation := {
    parity := ternary.boundary
    wire := binary.boundary
    cap := cap
    scale := scale
    ratio := ratio
    scaleNonzero := scaleNZ
    ratioNonzero := ratioNZ
    ratioFourth := notRoot
    parityValue := ternary.actual_ternary_table
    wireValue x y := by simpa using congrFun (binary.binary_cap_table P.palette) ![x,y]
    capValue := capValue }

private theorem paid_outer_clear_of_normalized_nonmatchgate
    (P : Presentation 2) (res : CaiFuTheorem55Resources P)
    (row : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients row))
    (vacuum : row.sourceValue ![0,0,0,0] = 1)
    (outside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients row)) :
    Nonempty (CaiFuTheorem55ClearedFourPort P) := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  have wordEven (word : Fin 4 → Fin 2) (odd : booleanHammingWeight word % 2 = 1) :
      row.sourceValue word = 0 := by
    have supportOdd : Odd (binaryOneSupport word).card := by
      rw [binaryOneSupport_card, ← caiFuHammingWeight_eq_binaryOneCount]
      exact Nat.odd_iff.mpr odd
    have read := even (binaryOneSupport word) supportOdd
    change row.sourceValue (binaryWordOfSupport (binaryOneSupport word)) = 0 at read
    have wordRead : binaryWordOfSupport (binaryOneSupport word) = word := (binarySupportEquiv 4).left_inv word
    rwa [wordRead] at read
  have defect : caiFuFourOuterDet row.sourceValue - caiFuFourInnerDet row.sourceValue ≠ 0 := by
    intro zero
    exact outside ((caiFuActualEvenFour_matchgate_iff_determinants row even vacuum).mpr (by
      simpa only [caiFuFourOuterDet, caiFuFourInnerDet, vacuum, one_mul] using sub_eq_zero.mp zero))
  exact caiFuTheorem55_paidOuterClearOfFour P res row (vacuum ▸ one_ne_zero) wordEven defect

/-- Prepare the parity source of Theorem 5.5 all the way to its
cleared outer block, with a finite query to the given presentation. -/
theorem caiFuTheorem55_paidClearedSource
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
    Nonempty (CaiFuTheorem55ClearedFourPort P) := by
  obtain ⟨table, evenFour, vacuumFour, outsideFour, _, ⟨paid⟩⟩ :=
    caiFuTheorem55_paidInitialFour P pin binary ternary cap scale ratio scaleNZ ratioNZ notRoot capValue
      n arity source parity outside
  let eq := caiFuRightEqualitySignature (F := P.K)
  let R := P.extend [] [eq]
  let sig := caiFuFourTableSignature table
  let Q := R.extend [] [sig]
  let namedWire := caiFuAppendedNamedRightTable P eq
  let wire := namedWire.boundary.extend [] [sig]
  let row := (caiFuAppendedNamedRightTable R sig).boundary
  have wireValue : wire.sourceValue = fun bits : Fin 2 → Fin 2 => if bits 0 = bits 1 then 1 else 0 :=
    funext namedWire.boundary_table
  let res := CaiFuTheorem55Resources.ofNamedGates Q ((pin.extendRight [eq]).extendRight [sig])
    ((binary.extendRight [eq]).extendRight [sig]) ((ternary.extendRight [eq]).extendRight [sig])
    wire wireValue ((cap.extend [] [eq]).extend [] [sig]) scale ratio scaleNZ ratioNZ notRoot capValue
  obtain ⟨cleared⟩ := paid_outer_clear_of_normalized_nonmatchgate Q res row evenFour vacuumFour outsideFour
  exact ⟨cleared.ofQuery paid⟩

end SymPlGH.Bridge
