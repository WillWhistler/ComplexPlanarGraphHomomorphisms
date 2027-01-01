module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardForwardQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEQcHadamardCopyFixedQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRightUnaryExactPayment

/-!
# Pay a projective copy unary through an actual parity-shore unary

All changes of palette preserve the complete ordered planar code.
The only physical substitution is the actual right
unary in a fixed bounded `EQᶜ` palette. Both copy/parity scalar factors
are recovered from the printed left-row count.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

set_option backward.isDefEq.respectTransparency false in
/-- Appending a right signature to the fixed parity presentation extends it by the Hadamard
    transform of that signature. -/
theorem caiFuFixedParity_appendRight_eq_extend
    (P : Presentation 2) (right : List (Statement.Signature P.K 2))
    (bound : ℕ) (row : Statement.Signature P.K 2) :
    caiFuFixedParityPresentation P (right ++ [row]) bound =
      (caiFuFixedParityPresentation P right bound).extend []
        [Holographic.rightSignature (caiFuHadamardMatrix (F := P.K)) row] := by
  simp [caiFuFixedParityPresentation, Presentation.extend,
    Palette.extend, caiFuBoundedEQcPalette, List.map_append]

set_option backward.isDefEq.respectTransparency false in
/-- Appending right signatures to the fixed copy presentation is an extension. -/
theorem caiFuFixedCopy_appendRight_eq_extend
    (P : Presentation 2) (right : List (Statement.Signature P.K 2))
    (bound : ℕ) (row : Statement.Signature P.K 2) :
    (P.withPalette (caiFuBoundedCopyPalette right bound)).extend []
        [row] =
      P.withPalette (caiFuBoundedCopyPalette (right ++ [row]) bound) := by
  simp [Presentation.extend, Presentation.withPalette,
    Palette.extend, caiFuBoundedCopyPalette]

set_option backward.isDefEq.respectTransparency false in
/-- An actual parity-shore right unary `[a,aw]` eliminates one
temporary projective unary in the bounded copy basis. The query is
valid for any fixed right roster and any fixed arity bound. -/
noncomputable def caiFuHadamardActualUnaryToParityFiniteQuery
    (P : Presentation 2) (right : List (Statement.Signature P.K 2))
    (bound : ℕ)
    (actual : PaletteFormalBoundary
      (caiFuFixedParityPresentation P right bound).palette
      (fun _ : Fin 1 => false))
    (a w : P.K) (ha : a ≠ 0)
    (hplus : 1 + w ≠ 0)
    (htable : ∀ state : Fin 2,
      actual.sourceValue ![state] =
        a * (if state = 0 then 1 else w)) :
    StructuredFiniteQuery
      (planeInputBitEncoding
        (P.withPalette (caiFuBoundedCopyPalette
          (right ++ [caiFuProjectiveUnarySignature
            ((1 - w) / (1 + w))]) bound)))
      (planeInputBitEncoding
        (caiFuFixedParityPresentation P right bound))
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget
        (P.withPalette (caiFuBoundedCopyPalette
          (right ++ [caiFuProjectiveUnarySignature
            ((1 - w) / (1 + w))]) bound)))
      (planarHolantTarget
        (caiFuFixedParityPresentation P right bound)) := by
  letI : CharZero P.K := algebraRat.charZero P.K
  let row := caiFuProjectiveUnarySignature ((1 - w) / (1 + w))
  let source := P.withPalette
    (caiFuBoundedCopyPalette (right ++ [row]) bound)
  let augmentedParity :=
    caiFuFixedParityPresentation P (right ++ [row]) bound
  let baseParity := caiFuFixedParityPresentation P right bound
  let forward := caiFuHadamardPlaneForwardFiniteQuery source
  let first := caiFuHCopyFixedToParityFiniteQuery P (right ++ [row]) bound
  let paid : StructuredFiniteQuery
      (planeInputBitEncoding augmentedParity)
      (planeInputBitEncoding baseParity)
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget augmentedParity)
      (planarHolantTarget baseParity) := by
    have hEq : augmentedParity =
        baseParity.extend []
          [Holographic.rightSignature
            (caiFuHadamardMatrix (F := P.K)) row] := by
      exact caiFuFixedParity_appendRight_eq_extend P right bound row
    have hq : StructuredFiniteQuery
        (planeInputBitEncoding
          (baseParity.extend []
            [Holographic.rightSignature
              (caiFuHadamardMatrix (F := P.K)) row]))
        (planeInputBitEncoding baseParity)
        (valueBitEncoding
          (baseParity.extend []
            [Holographic.rightSignature
              (caiFuHadamardMatrix (F := P.K)) row]))
        (valueBitEncoding baseParity)
        (planarHolantTarget
          (baseParity.extend []
            [Holographic.rightSignature
              (caiFuHadamardMatrix (F := P.K)) row]))
        (planarHolantTarget baseParity) := by
      exact caiFuActualRightUnaryHadamardProjectiveFiniteQuery
        baseParity actual a w ha hplus htable
    exact Eq.ndrec
      (motive := fun Q : Presentation 2 =>
        StructuredFiniteQuery
          (planeInputBitEncoding Q)
          (planeInputBitEncoding baseParity)
          (valueBitEncoding Q) (valueBitEncoding baseParity)
          (planarHolantTarget Q) (planarHolantTarget baseParity))
      hq hEq.symm
  exact paid.comp (first.comp forward)

end SymPlGH.Bridge
