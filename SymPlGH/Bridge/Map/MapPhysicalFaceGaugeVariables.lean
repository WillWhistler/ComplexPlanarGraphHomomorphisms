module

public import SymPlGH.Bridge.Map.MapPrimalPhysicalPrefixSiteIndex
public import SymPlGH.Core.Finite.FiniteThreeBlockAssignment

/-!
# Physical face-gauge base variables

The base assignment has one consecutive block each for map faces,
vertex charges, and nonfinal local prefix states. The block lengths
come from the source-paid face, vertex, and prefix-site lists. These
proof-side maps identify each typed physical object with its unique
block ID.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open scoped Classical

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

/-- The number of face variables: one per face orbit. -/
noncomputable def MapTreeCotreeCertificate.physicalFaceVariableCount
    (certificate : MapTreeCotreeCertificate code hwell) : ℕ :=
  (canonicalOrbitSeeds (code.facePermutation hwell)).length

/-- The number of charge variables: one per vertex orbit. -/
noncomputable def MapTreeCotreeCertificate.physicalChargeVariableCount
    (certificate : MapTreeCotreeCertificate code hwell) : ℕ :=
  (canonicalOrbitSeeds (code.rotationPermutation hwell)).length

/-- The number of prefix variables: one per primal prefix site. -/
noncomputable def MapTreeCotreeCertificate.physicalPrefixVariableCount : ℕ :=
  certificate.primalPhysicalPrefixSites.length

/-- The total number of base variables. -/
noncomputable def MapTreeCotreeCertificate.physicalBaseVariableCount : ℕ :=
  certificate.physicalFaceVariableCount +
    (certificate.physicalChargeVariableCount +
      certificate.physicalPrefixVariableCount)

/-- ID of a physical face-state variable. -/
noncomputable def MapTreeCotreeCertificate.physicalFaceVariable
    (face : NumericFace code) :
    Fin certificate.physicalBaseVariableCount :=
  finiteFaceBlockIndex
    certificate.physicalFaceVariableCount
    certificate.physicalChargeVariableCount
    certificate.physicalPrefixVariableCount
    ((canonicalNumericFaceEquiv code hwell).symm face)

/-- ID of a physical vertex-charge variable. -/
noncomputable def MapTreeCotreeCertificate.physicalChargeVariable
    (vertex : NumericMapVertex code) :
    Fin certificate.physicalBaseVariableCount :=
  finiteChargeBlockIndex
    certificate.physicalFaceVariableCount
    certificate.physicalChargeVariableCount
    certificate.physicalPrefixVariableCount
    ((canonicalNumericVertexEquiv code hwell).symm vertex)

/-- ID of a nonfinal physical local-prefix variable. -/
noncomputable def MapTreeCotreeCertificate.physicalPrefixVariable
    (site : {site : NumericMapVertex code × ℕ //
      site ∈ certificate.primalLocalPrefixSites}) :
    Fin certificate.physicalBaseVariableCount :=
  finitePrefixBlockIndex
    certificate.physicalFaceVariableCount
    certificate.physicalChargeVariableCount
    certificate.physicalPrefixVariableCount
    (certificate.primalPhysicalPrefixSiteTypedEquiv.symm site)

end SymPlGH.Bridge
