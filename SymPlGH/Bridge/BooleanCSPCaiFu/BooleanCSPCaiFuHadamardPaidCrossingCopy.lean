module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardLiteralPaletteResources
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedParityBasisQuery

/-!
# Paying the literal crossing and Hadamard basis change

One fixed appended right crossing row provides the physical
projective copy resource in the transformed palette. Its planar
instances are removed by the checked crossing substitution, then
returned to the original palette by a value-preserving Hadamard
query. Both steps have standard TM2 programs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Reduction.Exact

/-- Any actual scaled literal crossing in the original palette pays
the temporary crossing row before the global Hadamard basis change.
The scalar is charged by the fixed right-signature substitution at
every occurrence, including repeated incidences. -/
noncomputable def caiFuHadamardActualScaledCrossingOriginalFiniteQuery
    (P : Presentation 2)
    (crossing : PaletteFormalBoundary P.palette
      (fun _ : Fin 4 => false))
    (scale : P.K) (scaleNonzero : scale ≠ 0)
    (crossingValue : ∀ word : Fin 4 → Fin 2,
      crossing.sourceValue word =
        scale * (caiFuSparseCrossingSignature (K := P.K)).table word) :
    StructuredFiniteQuery
      (planeInputBitEncoding
        (Holographic.presentation
          (P.extend [] [caiFuSparseCrossingSignature])
          (caiFuHadamardMatrix (F := P.K))))
      (planeInputBitEncoding P)
      (valueBitEncoding
        (Holographic.presentation
          (P.extend [] [caiFuSparseCrossingSignature])
          (caiFuHadamardMatrix (F := P.K))))
      (valueBitEncoding P)
      (planarHolantTarget
        (Holographic.presentation
          (P.extend [] [caiFuSparseCrossingSignature])
          (caiFuHadamardMatrix (F := P.K))))
      (planarHolantTarget P) :=
  (caiFuRightSignatureStructuredFiniteQuery P
    caiFuSparseCrossingSignature crossing scale scaleNonzero
      crossingValue).comp
    (caiFuHadamardPlaneStructuredFiniteQuery
      (P.extend [] [caiFuSparseCrossingSignature]))

end SymPlGH.Bridge
