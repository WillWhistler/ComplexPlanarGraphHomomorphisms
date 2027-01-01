module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardAppendedRightRow
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRightPinPayment
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEQcHadamardCopyFixedQuery

/-!
# Remove an adjoined original pin in the bounded parity basis

First normalize the transformed copy source on its exact ordered
roster. Then substitute the actual real projective unary for the
literal Hadamard transform of the appended pin.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem

/-- The appended Hadamard pin is a projective right signature. -/
theorem caiFuHadamardAppendedPin_rightProjective (P : Presentation 2) (bound : ℕ) (colour : Fin 2) :
    let row := (caiFuRightUnitPinSignature colour : SymPlGH.Statement.Signature P.K 2)
    let actual := (caiFuHadamardAppendedRightResource P bound row).boundary
    let scale := (2 : P.K)⁻¹
    let weight := if colour = 0 then (1 : P.K) else -1
    scale ≠ 0 ∧ weight ^ 4 = 1 ∧
      ∀ bit : Fin 2, actual.sourceValue ![bit] = scale * (if bit = 0 then (1 : P.K) else weight) := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  intro row actual scale weight
  refine ⟨inv_ne_zero two_ne_zero, ?_, ?_⟩
  · by_cases zero : colour = 0 <;> norm_num [weight, zero]
  · intro bit
    exact ((caiFuHadamardAppendedRightResource P bound row).boundary_table _).trans
      (caiFuRightHadamard_unitPin_table (K := P.K) colour bit)

/-- Hardness of the bounded parity problem gives hardness of the copy problem. -/
theorem caiFuBoundedParityHard_to_copyHard
    (P : Presentation 2) (bound : ℕ)
    (hard : CaiFuStructuredPlanarHard (caiFuFixedParityPresentation P P.palette.right bound)) :
    CaiFuStructuredPlanarHard (caiFuBoundedCopyPresentation P bound) := by
  let transformed := hard.of_finite_query (caiFuParityFixedToHCopyFiniteQuery P P.palette.right bound)
  exact transformed.of_finite_query (caiFuHadamardPlaneStructuredFiniteQuery (caiFuBoundedCopyPresentation P bound))

/-- Hardness of the transformed copy problem gives parity hardness with the Hadamard pin. -/
theorem caiFuActualHadamardPin_parityHard_of_transformedCopyHard
    (P : Presentation 2) (bound : ℕ) (colour : Fin 2)
    (unary : PaletteFormalBoundary
      (caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) bound).palette
      (fun _ : Fin 1 => false))
    (scalar : P.K) (scalarNe : scalar ≠ 0)
    (read : ∀ bit : Fin 2, unary.sourceValue ![bit] =
      scalar * (if bit = 0 then (1 : P.K) else if colour = 0 then 1 else -1))
    (hard : CaiFuStructuredPlanarHard
      (caiFuFixedTransformedCopyPresentation P (P.palette.right ++ [caiFuRightUnitPinSignature colour]) bound)) :
    CaiFuStructuredPlanarHard (caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) bound) := by
  let row := (caiFuRightUnitPinSignature colour : SymPlGH.Statement.Signature P.K 2)
  let ext := P.palette.right ++ [row]
  let B := caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) bound
  let target := Holographic.rightSignature (caiFuHadamardMatrix (F := P.K)) row
  let normalize := caiFuHCopyFixedToParityFiniteQuery P ext bound
  have normalized : CaiFuStructuredPlanarHard (caiFuFixedParityPresentation P ext bound) :=
    hard.of_finite_query normalize
  have step : B.extend [] [target] = caiFuFixedParityPresentation P ext bound :=
    caiFuBoundedHadamardEQc_extendRight_eq P bound [row]
  have appended : CaiFuStructuredPlanarHard (B.extend [] [target]) := step.symm ▸ normalized
  exact appended.of_finite_query (caiFuActualRightUnaryHadamardPinFiniteQuery B colour unary scalar scalarNe read)

end SymPlGH.Bridge
