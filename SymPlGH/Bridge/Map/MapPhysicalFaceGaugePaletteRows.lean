module

public import SymPlGH.Bridge.Map.MapPhysicalFaceGaugeHostScope
public import SymPlGH.Bridge.Map.MapPhysicalFaceGaugeVariables
public import SymPlGH.Source.Map.MapCanonicalOrbitAttachment
public import SymPlGH.Source.Numeric.NumericFaceGaugeVariableIdsProgram
public import SymPlGH.Bridge.Map.MapPrimalFrontRowSource
public import SymPlGH.Source.Numeric.NumericFaceGaugeHostScopeProgram
public import SymPlGH.Bridge.Map.MapPrimalPhysicalRowRotation
public import SymPlGH.Source.Numeric.NumericPhysicalRotationOffsetProgram
public import SymPlGH.Source.Numeric.NumericPhysicalInitialFaceProgram
public import SymPlGH.Source.Numeric.NumericPhysicalFaceGaugeScopesProgram
public import SymPlGH.Problem.Finite.FiniteGroupFaceGaugeBasicRawWeight

/-!
# Physical face rows with a fixed face-function family

A fixed face-function family is supplied independently of the input
map. Each numbered physical vertex carries a label into that family
and an equality identifying its selected face function with the bent
physical tensor. The source-side computation of those labels is a
separate obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem.CSP
open SymPlGH.Core
open scoped Classical

/-- An explicit fixed-family match for the physically rotated local
tensors. A caller must provide labels and prove their exact tables. -/
structure PhysicalFaceGaugePaletteMatch
    {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)
    (G R : Type) [Group G] (faceCount : ℕ) where
  faces : Fin faceCount → GroupFaceFunction G R
  vertexFace : Fin (canonicalOrbitSeeds
    (code.rotationPermutation hwell)).length → Fin faceCount
  tensor : NumericMapVertex code → (List G × G) → R
  face_eq : ∀ index,
    faces (vertexFace index) =
      groupFaceRecordFunction
        (certificate.primalLocalFrontRow
          (canonicalNumericVertexEquiv code hwell index)).length
        (tensor (canonicalNumericVertexEquiv code hwell index))

variable {code : MapCode} {hwell : code.WellFormed}
    {G R : Type} [Group G] {faceCount : ℕ}
    {certificate : MapTreeCotreeCertificate code hwell}
    (matchData : PhysicalFaceGaugePaletteMatch
      certificate G R faceCount)

/-- The fixed family's selected face row has the physical bent-record
arity at this numbered vertex. -/
theorem PhysicalFaceGaugePaletteMatch.arity
    (index : Fin (canonicalOrbitSeeds
      (code.rotationPermutation hwell)).length) :
    (matchData.faces (matchData.vertexFace index)).hostArity + 1 =
      (certificate.primalLocalFrontRow
        (canonicalNumericVertexEquiv code hwell index)).length + 2 := by
  rw [matchData.face_eq index]
  rfl

/-- Interpret a fixed-family port as a physical base-variable ID. -/
noncomputable def PhysicalFaceGaugePaletteMatch.hostScope
    (index : Fin (canonicalOrbitSeeds
      (code.rotationPermutation hwell)).length) :
    Fin ((matchData.faces
      (matchData.vertexFace index)).hostArity + 1) →
        Fin certificate.physicalBaseVariableCount :=
  fun port => certificate.primalPhysicalHostScope
    (canonicalNumericVertexEquiv code hwell index)
    (Fin.cast (matchData.arity index) port)

end SymPlGH.Bridge
