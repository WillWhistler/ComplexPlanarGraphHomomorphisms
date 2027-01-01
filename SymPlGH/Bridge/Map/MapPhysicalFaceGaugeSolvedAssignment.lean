module

public import SymPlGH.Source.Numeric.NumericPhysicalFaceGaugeFullProgram
public import SymPlGH.Source.Numeric.NumericPhysicalChargeRequestsProgram
public import SymPlGH.Source.Numeric.NumericPhysicalLocalChargeEndpointsProgram
public import SymPlGH.Source.Numeric.NumericPhysicalLocalChargeRequestProgram
public import SymPlGH.Bridge.Map.MapPhysicalFaceGaugeRequests
public import SymPlGH.Bridge.Map.MapPhysicalFaceGaugeVariables
public import SymPlGH.Source.Map.MapCanonicalOrbitAttachment
public import SymPlGH.Source.Numeric.NumericFaceGaugeVariableIdsProgram
public import SymPlGH.Source.Numeric.NumericPhysicalRootChargeRequestProgram
public import SymPlGH.Source.Numeric.NumericPhysicalFaceGaugeWholeProgram
public import SymPlGH.Bridge.Map.MapPhysicalFaceGaugePacketScope
public import SymPlGH.Source.Numeric.NumericPhysicalFaceGaugeBaseMarkersProgram
public import SymPlGH.Source.Numeric.NumericPhysicalFaceGaugeRootPinProgram
public import SymPlGH.Source.Numeric.NumericFaceGaugeWholeAssemblyProgram
public import SymPlGH.Source.Numeric.NumericFaceGaugeLeftTemplatesProgram
public import SymPlGH.Core.Finite.FiniteGroupSignedChargeWord
public import SymPlGH.Bridge.Map.MapPrimalChargeWordRootFree

/-!
# Solving the physical charge equations

A root-pinned physical base assignment with its local-prefix and root
charge equations is determined by its face potentials and nonroot
vertex charges. The latter form the coordinates of the tree-cotree
gauge chart.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core.RankedRootedTree
open scoped Classical

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)
    {G : Type} [Group G]

abbrev PhysicalPinnedAssignment
    (certificate : MapTreeCotreeCertificate code hwell) :=
  {assignment : Fin certificate.physicalBaseVariableCount → G //
    assignment
      (certificate.physicalFaceVariable certificate.dual.root) = 1}

abbrev PhysicalGaugeCoordinates
    (certificate : MapTreeCotreeCertificate code hwell) :=
  certificate.dual.RootFixed (G := G) ×
    ((NumericMapVertex code → G) ×
      ({site : NumericMapVertex code × ℕ //
        site ∈ certificate.primalLocalPrefixSites} → G))

/-- The pinned base assignment recovered from gauge coordinates takes, at the variable of a face,
    the face's coordinate. -/
@[simp] theorem MapTreeCotreeCertificate.physicalPinnedSymm_face
    (coordinates : PhysicalGaugeCoordinates (G := G) certificate)
    (face : NumericFace code) :
    (certificate.physicalPinnedBaseAssignmentEquiv.symm
      coordinates).1
        (certificate.physicalFaceVariable face) =
      coordinates.1.1 face := by
  have h := congrArg
    (fun parts : PhysicalGaugeCoordinates (G := G) certificate =>
      parts.1.1 face)
    (certificate.physicalPinnedBaseAssignmentEquiv.apply_symm_apply
      coordinates)
  simpa only [certificate.physicalPinnedBaseAssignmentEquiv_face]
    using h

/-- The pinned base assignment recovered from gauge coordinates takes, at the charge variable of a
    vertex, the vertex's charge coordinate. -/
@[simp] theorem MapTreeCotreeCertificate.physicalPinnedSymm_charge
    (coordinates : PhysicalGaugeCoordinates (G := G) certificate)
    (vertex : NumericMapVertex code) :
    (certificate.physicalPinnedBaseAssignmentEquiv.symm
      coordinates).1
        (certificate.physicalChargeVariable vertex) =
      coordinates.2.1 vertex := by
  have h := congrArg
    (fun parts : PhysicalGaugeCoordinates (G := G) certificate =>
      parts.2.1 vertex)
    (certificate.physicalPinnedBaseAssignmentEquiv.apply_symm_apply
      coordinates)
  simpa only [certificate.physicalPinnedBaseAssignmentEquiv_charge]
    using h

/-- The inverse pinned assignment at the prefix variable of a site is the prefix coordinate of that
    site. -/
@[simp] theorem MapTreeCotreeCertificate.physicalPinnedSymm_prefix
    (coordinates : PhysicalGaugeCoordinates (G := G) certificate)
    (site : {site : NumericMapVertex code × ℕ //
      site ∈ certificate.primalLocalPrefixSites}) :
    (certificate.physicalPinnedBaseAssignmentEquiv.symm
      coordinates).1
        (certificate.physicalPrefixVariable site) =
      coordinates.2.2 site := by
  have h := congrArg
    (fun parts : PhysicalGaugeCoordinates (G := G) certificate =>
      parts.2.2 site)
    (certificate.physicalPinnedBaseAssignmentEquiv.apply_symm_apply
      coordinates)
  simpa only [certificate.physicalPinnedBaseAssignmentEquiv_prefix]
    using h

/-- Reconstruct all physical variables from a pinned face potential
and normalized nonroot charges. -/
noncomputable def MapTreeCotreeCertificate.physicalSolvedAssignment
    (coordinates : certificate.dual.RootFixed (G := G) ×
      certificate.primal.RootFixed (G := G)) :
    PhysicalPinnedAssignment (G := G) certificate :=
  certificate.physicalPinnedBaseAssignmentEquiv.symm
    (coordinates.1,
      (fun vertex =>
        if vertex = certificate.primal.root then
          evalSignedChargeWord coordinates.2.1
            certificate.primalRootChargeWord
        else coordinates.2.1 vertex,
       fun site =>
        evalSignedChargeWord coordinates.2.1
          (certificate.primalResidualPrefixWord
            ((certificate.primalLocalFrontRow site.1.1).take
              site.1.2)) *
          coordinates.1.1
            (certificate.physicalLocalPrefixStartFace site)))

/-- At the variable of a face, the solved physical assignment takes the face's root-fixed dual
    coordinate. -/
@[simp] theorem MapTreeCotreeCertificate.physicalSolvedAssignment_face
    (coordinates : certificate.dual.RootFixed (G := G) ×
      certificate.primal.RootFixed (G := G))
    (face : NumericFace code) :
    (certificate.physicalSolvedAssignment coordinates).1
        (certificate.physicalFaceVariable face) =
      coordinates.1.1 face := by
  simp [MapTreeCotreeCertificate.physicalSolvedAssignment]

/-- At the charge variable of a vertex other than the primal root, the solved physical assignment
    takes that vertex's root-fixed charge coordinate. -/
@[simp] theorem MapTreeCotreeCertificate.physicalSolvedAssignment_charge_nonroot
    (coordinates : certificate.dual.RootFixed (G := G) ×
      certificate.primal.RootFixed (G := G))
    (vertex : NumericMapVertex code)
    (hvertex : vertex ≠ certificate.primal.root) :
    (certificate.physicalSolvedAssignment coordinates).1
        (certificate.physicalChargeVariable vertex) =
      coordinates.2.1 vertex := by
  simp [MapTreeCotreeCertificate.physicalSolvedAssignment,
    hvertex]

/-- At the charge variable of the primal root, the solved physical assignment takes the value of
    the root charge word evaluated at the charge coordinates. -/
@[simp] theorem MapTreeCotreeCertificate.physicalSolvedAssignment_charge_root
    (coordinates : certificate.dual.RootFixed (G := G) ×
      certificate.primal.RootFixed (G := G)) :
    (certificate.physicalSolvedAssignment coordinates).1
        (certificate.physicalChargeVariable
          certificate.primal.root) =
      evalSignedChargeWord coordinates.2.1
        certificate.primalRootChargeWord := by
  simp [MapTreeCotreeCertificate.physicalSolvedAssignment]

/-- The solved physical assignment at a prefix variable is the signed charge word of the residual
    prefix word, evaluated at the coordinates. -/
@[simp] theorem MapTreeCotreeCertificate.physicalSolvedAssignment_prefix
    (coordinates : certificate.dual.RootFixed (G := G) ×
      certificate.primal.RootFixed (G := G))
    (site : {site : NumericMapVertex code × ℕ //
      site ∈ certificate.primalLocalPrefixSites}) :
    (certificate.physicalSolvedAssignment coordinates).1
        (certificate.physicalPrefixVariable site) =
      evalSignedChargeWord coordinates.2.1
        (certificate.primalResidualPrefixWord
          ((certificate.primalLocalFrontRow site.1.1).take
            site.1.2)) *
        coordinates.1.1
          (certificate.physicalLocalPrefixStartFace site) := by
  simp [MapTreeCotreeCertificate.physicalSolvedAssignment]

/-- The root-normalized charge projection of a reconstructed physical
assignment is the supplied nonroot charge coordinate. -/
@[simp] theorem MapTreeCotreeCertificate.physicalSolvedAssignment_normalizedCharge
    (coordinates : certificate.dual.RootFixed (G := G) ×
      certificate.primal.RootFixed (G := G)) :
    certificate.normalizedPrimalCharges
        (fun vertex =>
          (certificate.physicalSolvedAssignment coordinates).1
            (certificate.physicalChargeVariable vertex)) =
      coordinates.2 := by
  apply Subtype.ext
  funext vertex
  by_cases hvertex : vertex = certificate.primal.root
  · subst vertex
    simp [MapTreeCotreeCertificate.normalizedPrimalCharges,
      coordinates.2.2]
  · simp [certificate.normalizedPrimalCharges_nonroot,
      hvertex]

/-- Read a root-pinned physical assignment as face potentials and
nonroot charges, discarding its local-prefix variables. -/
noncomputable def MapTreeCotreeCertificate.physicalSolvedCoordinates
    (assignment : PhysicalPinnedAssignment (G := G) certificate) :
    certificate.dual.RootFixed (G := G) ×
      certificate.primal.RootFixed (G := G) :=
  (⟨fun face =>
      assignment.1 (certificate.physicalFaceVariable face),
    assignment.2⟩,
   certificate.normalizedPrimalCharges
     (fun vertex =>
       assignment.1 (certificate.physicalChargeVariable vertex)))

/-- The face coordinates of a solved assignment are its face variables. -/
@[simp] theorem MapTreeCotreeCertificate.physicalSolvedCoordinates_face
    (assignment : PhysicalPinnedAssignment (G := G) certificate)
    (face : NumericFace code) :
    (certificate.physicalSolvedCoordinates assignment).1.1 face =
      assignment.1 (certificate.physicalFaceVariable face) := by
  rfl

/-- The charge coordinates of a solved assignment at non-root vertices are its charge variables. -/
@[simp] theorem MapTreeCotreeCertificate.physicalSolvedCoordinates_charge_nonroot
    (assignment : PhysicalPinnedAssignment (G := G) certificate)
    (vertex : NumericMapVertex code)
    (hvertex : vertex ≠ certificate.primal.root) :
    (certificate.physicalSolvedCoordinates assignment).2.1 vertex =
      assignment.1 (certificate.physicalChargeVariable vertex) := by
  exact certificate.normalizedPrimalCharges_nonroot _ vertex hvertex

end SymPlGH.Bridge
