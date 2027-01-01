module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedParityBasisQuery

/-!
# Paid forward holographic plane-input transport

The reverse query returns from a changed basis. This file
provides the forward direction on the same serialized planar code,
with exact source and target values and no scalar correction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Matrix

/-- The forward basis change is an identity-byte standard-TM2
program on certified planar inputs. -/
noncomputable def holographicPlaneInputForwardProgram
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K) :
    Program (PlaneInput P) (PlaneInput (Holographic.presentation P A))
      (planeInputBitEncoding P)
      (planeInputBitEncoding (Holographic.presentation P A)) := by
  let cast : PlaneInput P → PlaneInput (Holographic.presentation P A) :=
    Holographic.toTransformedPlaneInput P A
  let identity := Program.identity (planeInputBitEncoding P)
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

/-- The holographic forward program keeps the underlying plane input. -/
@[simp] theorem holographicPlaneInputForwardProgram_run_val
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K)
    (input : PlaneInput P) :
    ((holographicPlaneInputForwardProgram P A).run input).val =
      input.val := rfl

/-- For an invertible transform, the holographic forward program keeps the planar Holant value. -/
theorem holographicPlaneInputForwardProgram_value
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K)
    (hunit : IsUnit A.det) (input : PlaneInput P) :
    planarHolantTarget (Holographic.presentation P A)
        ((holographicPlaneInputForwardProgram P A).run input) =
      planarHolantTarget P input := by
  exact Holographic.transformedPlaneInput_value P A hunit input

/-- One paid forward holographic query, with unchanged exact value
and unchanged complete planar code. -/
noncomputable def holographicPlaneForwardFiniteQuery
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K)
    (hunit : IsUnit A.det) :
    StructuredFiniteQuery
      (planeInputBitEncoding P)
      (planeInputBitEncoding (Holographic.presentation P A))
      (valueBitEncoding P)
      (valueBitEncoding (Holographic.presentation P A))
      (planarHolantTarget P)
      (planarHolantTarget (Holographic.presentation P A)) :=
  ({ transformProgram := holographicPlaneInputForwardProgram P A
     recoverProgram := projectSecond
       (planeInputBitEncoding P)
       (valueBitEncoding (Holographic.presentation P A))
     correct := fun input => by
       simp only [projectSecond_run]
       exact holographicPlaneInputForwardProgram_value
         P A hunit input } :
    ProgramRecovery
      (planeInputBitEncoding P)
      (planeInputBitEncoding (Holographic.presentation P A))
      (valueBitEncoding P)
      (valueBitEncoding (Holographic.presentation P A))
      (planarHolantTarget P)
      (planarHolantTarget (Holographic.presentation P A))).toStructuredFiniteQuery 0

/-- Boolean Hadamard specialization of the forward query. -/
noncomputable def caiFuHadamardPlaneForwardFiniteQuery
    (P : Presentation 2) :
    StructuredFiniteQuery
      (planeInputBitEncoding P)
      (planeInputBitEncoding (Holographic.presentation P
        (caiFuHadamardMatrix (F := P.K))))
      (valueBitEncoding P)
      (valueBitEncoding (Holographic.presentation P
        (caiFuHadamardMatrix (F := P.K))))
      (planarHolantTarget P)
      (planarHolantTarget (Holographic.presentation P
        (caiFuHadamardMatrix (F := P.K)))) :=
  holographicPlaneForwardFiniteQuery P
    (caiFuHadamardMatrix (F := P.K))
    (caiFuHadamardMatrix_isUnit P)

end SymPlGH.Bridge
