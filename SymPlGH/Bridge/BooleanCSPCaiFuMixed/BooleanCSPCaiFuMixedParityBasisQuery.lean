module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedParityHadamardUnary
public import SymPlGH.Bridge.Challenge.ChallengeDisjointMachine
public import SymPlGH.Problem.HolographicNetwork
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Paid holographic plane-input transport

An invertible bipartite basis change preserves both the raw planar
word and its exact Holant value. The network identity was already
checked; this module pays for the certified input cast and turns it
into a one-query standard-TM2 reduction. It applies in particular to
the mixed-parity unary after the Boolean Hadamard transform.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Matrix

/-- Reading the same planar code under the original palette after a
change of basis is an identity-word standard-TM2 program. -/
noncomputable def holographicPlaneInputBackProgram
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K) :
    Program (PlaneInput (Holographic.presentation P A))
      (PlaneInput P)
      (planeInputBitEncoding (Holographic.presentation P A))
      (planeInputBitEncoding P) := by
  let Q := Holographic.presentation P A
  let cast : PlaneInput Q → PlaneInput P :=
    (Holographic.planeInputEquiv P A).symm
  let identity := Program.identity (planeInputBitEncoding Q)
  exact {
    run := cast
    outputSize := PolynomialOutputSize.transport_encoding
      (rawFunction := identity.run) (inputMap := id)
      (function := cast)
      (fun _ => rfl) (fun _ => rfl) identity.outputSize
    polytime := PolytimeComputable.transport_encoding
      (rawFunction := identity.run) (inputMap := id)
      (function := cast)
      (fun _ => rfl) (fun _ => rfl) identity.polytime }

/-- The holographic back program keeps the underlying plane input. -/
@[simp] theorem holographicPlaneInputBackProgram_run_val
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K)
    (input : PlaneInput (Holographic.presentation P A)) :
    ((holographicPlaneInputBackProgram P A).run input).val =
      input.val := rfl

/-- The answer for the unchanged source word is exactly the original
answer; no scalar recovery is required for a full bipartite basis
change. -/
theorem holographicPlaneInputBackProgram_value
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K)
    (hunit : IsUnit A.det)
    (input : PlaneInput (Holographic.presentation P A)) :
    planarHolantTarget P
        ((holographicPlaneInputBackProgram P A).run input) =
      planarHolantTarget (Holographic.presentation P A) input := by
  let old := (Holographic.planeInputEquiv P A).symm input
  have h := Holographic.transformedPlaneInput_value
    P A hunit old
  have hright : Holographic.toTransformedPlaneInput P A old = input :=
    (Holographic.planeInputEquiv P A).right_inv input
  rw [hright] at h
  change holant P.palette input.val =
    holant (Holographic.presentation P A).palette input.val
  change holant (Holographic.presentation P A).palette input.val =
    holant P.palette input.val at h
  exact h.symm

/-- A literal one-query reduction from the basis-changed palette to
the original palette on the official plane-input and value encodings. -/
noncomputable def holographicPlaneStructuredFiniteQuery
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K)
    (hunit : IsUnit A.det) :
    StructuredFiniteQuery
      (planeInputBitEncoding (Holographic.presentation P A))
      (planeInputBitEncoding P)
      (valueBitEncoding (Holographic.presentation P A))
      (valueBitEncoding P)
      (planarHolantTarget (Holographic.presentation P A))
      (planarHolantTarget P) :=
  ({ transformProgram := holographicPlaneInputBackProgram P A
     recoverProgram := projectSecond
       (planeInputBitEncoding (Holographic.presentation P A))
       (valueBitEncoding P)
     correct := fun input => by
       simp only [projectSecond_run]
       exact holographicPlaneInputBackProgram_value P A hunit input } :
    ProgramRecovery
      (planeInputBitEncoding (Holographic.presentation P A))
      (planeInputBitEncoding P)
      (valueBitEncoding (Holographic.presentation P A))
      (valueBitEncoding P)
      (planarHolantTarget (Holographic.presentation P A))
      (planarHolantTarget P)).toStructuredFiniteQuery 0

/-- The Boolean Hadamard case needed by the mixed-parity source. -/
noncomputable def caiFuHadamardPlaneStructuredFiniteQuery
    (P : Presentation 2) :
    StructuredFiniteQuery
      (planeInputBitEncoding
        (Holographic.presentation P
          (caiFuHadamardMatrix (F := P.K))))
      (planeInputBitEncoding P)
      (valueBitEncoding
        (Holographic.presentation P
          (caiFuHadamardMatrix (F := P.K))))
      (valueBitEncoding P)
      (planarHolantTarget
        (Holographic.presentation P
          (caiFuHadamardMatrix (F := P.K))))
      (planarHolantTarget P) :=
  holographicPlaneStructuredFiniteQuery P
    (caiFuHadamardMatrix (F := P.K))
    (caiFuHadamardMatrix_isUnit P)

end SymPlGH.Bridge
