module

public import SymPlGH.Bridge.Map.MapPhysicalFaceGaugePaletteRows
public import SymPlGH.Source.Numeric.NumericPhysicalFaceGaugeRowsProgram
public import SymPlGH.Source.Numeric.NumericFaceGaugeWholeAssemblyProgram
public import SymPlGH.Core.Finite.FinitePinnedAssignmentSum
public import SymPlGH.Core.Finite.FinitePinnedColourEquiv
/-!
# Physical face rows in the signed-packet variable range

The physical face scopes use the base variable block. The checked
face-gauge instance also declares fresh signed-charge variables. This
module embeds each physical scope into that larger range and identifies
the resulting checked face rows with the source-paid labelled rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Problem.CSP
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open scoped Classical BigOperators

variable {code : MapCode} {hwell : code.WellFormed}
    {G R : Type} [Group G] {faceCount : ℕ}
    {certificate : MapTreeCotreeCertificate code hwell}
    (matchData : PhysicalFaceGaugePaletteMatch
      certificate G R faceCount)

/-- Place a physical host variable in the complete signed-packet
variable range. -/
noncomputable def PhysicalFaceGaugePaletteMatch.packetHostScope
    (requests : List ((ℕ × ℕ) × List (ℕ × Bool)))
    (index : Fin (canonicalOrbitSeeds
      (code.rotationPermutation hwell)).length) :
    Fin ((matchData.faces
      (matchData.vertexFace index)).hostArity + 1) →
      Fin (signedChargePacketVariableCount
        certificate.physicalBaseVariableCount requests) :=
  fun port => (matchData.hostScope index port).castLE
    (signedChargePacketVariableCount_base_le
      certificate.physicalBaseVariableCount requests)

/-- The packet host scope at a port agrees with the host scope at that port. -/
@[simp] theorem PhysicalFaceGaugePaletteMatch.packetHostScope_val
    (requests : List ((ℕ × ℕ) × List (ℕ × Bool)))
    (index : Fin (canonicalOrbitSeeds
      (code.rotationPermutation hwell)).length)
    (port : Fin ((matchData.faces
      (matchData.vertexFace index)).hostArity + 1)) :
    (matchData.packetHostScope requests index port).val =
      (matchData.hostScope index port).val :=
  rfl

end SymPlGH.Bridge
