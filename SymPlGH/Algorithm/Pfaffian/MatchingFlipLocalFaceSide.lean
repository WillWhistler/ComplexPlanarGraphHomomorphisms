module

public import SymPlGH.Algorithm.Pfaffian.FaceRegionLocalCrossings
public import SymPlGH.Algorithm.Pfaffian.FaceRegionBoundaryOrbit
public import SymPlGH.Algorithm.Pfaffian.PerfectSelectionCycleParity
public import SymPlGH.Algorithm.Pfaffian.MatchingPerfectFlip

/-!
# Local face side of a matching-preserving toggle

Suppose the boundary rows of a face region are a toggle of a perfect
matching, with the row/flag vertex orbits embedded in the matching
vertex set. At a touched vertex the toggle contains exactly two rows.
Their unique darts at that vertex see opposite sides of the region.
This supplies the local step for orienting an alternating cycle's
entire boundary traversal.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Source
open SymPlGH.Source.Permutation
open scoped Classical symmDiff

noncomputable section

/-- A non-loop row has at most one flag in a fixed vertex orbit. -/
theorem rowDarts_eq_of_sameRow_sameVertex
    {E : Type*} [Fintype E]
    (system : PermutationSystem (E × Fin 2))
    (first second : E × Fin 2)
    (hrow : first.1 = second.1)
    (hvertex : vertexOrbitOfDart system first =
      vertexOrbitOfDart system second)
    (hnonloop : rowVertexSource system first.1 ≠
      rowVertexTarget system first.1) :
    first = second := by
  rcases first with ⟨row, firstFlag⟩
  rcases second with ⟨otherRow, secondFlag⟩
  dsimp only at hrow
  subst otherRow
  fin_cases firstFlag <;> fin_cases secondFlag <;>
    simp_all [rowVertexSource, rowVertexTarget, vertexOrbitOfDart]

/-- Every vertex touched by the boundary of a
matching-preserving toggle has its selected base row on that
boundary. The witness is an actual dart in the row/flag rotation
system, so this lemma also covers parallel labelled rows. -/
theorem matchingFlip_boundary_covers_base
    {K : Type} {m e : ℕ}
    (system : PermutationSystem (Fin e × Fin 2))
    (edges : Fin e → Edge K (2 * m))
    (embedding : OrbitQuotient system.left ↪ Fin (2 * m))
    (base flip : Finset (Fin e))
    (hbase : IsPerfectSelection edges base)
    (hflipped : IsPerfectSelection edges (base ∆ flip))
    (hendpoints : ∀ row ∈ flip,
      embedding (rowVertexSource system row) = (edges row).source ∧
        embedding (rowVertexTarget system row) = (edges row).target)
    (region : Finset (FaceOrbit system))
    (hboundary : faceRegionBoundaryRows system region = flip)
    (dart : Fin e × Fin 2)
    (hdart : dart.1 ∈ faceRegionBoundaryRows system region) :
    ∃ chosen : Fin e × Fin 2,
      vertexOrbitOfDart system chosen =
        vertexOrbitOfDart system dart ∧
      chosen.1 ∈ base ∧
      chosen.1 ∈ faceRegionBoundaryRows system region := by
  let vertex := vertexOrbitOfDart system dart
  have hrow : dart.1 ∈ flip := hboundary ▸ hdart
  have hincident : (edges dart.1).Incident (embedding vertex) := by
    rcases dart with ⟨row, flag⟩
    fin_cases flag
    · left
      change embedding (rowVertexSource system row) = (edges row).source
      exact (hendpoints row hrow).1
    · right
      change embedding (rowVertexTarget system row) = (edges row).target
      exact (hendpoints row hrow).2
  let baseRow := perfectEdgeAtVertex edges base hbase (embedding vertex)
  have hbaseRowFlip : baseRow ∈ flip := by
    by_contra hnot
    exact perfectFlip_no_incident_of_base_edge_not_mem
      edges base flip hbase hflipped (embedding vertex) hnot
      dart.1 hrow hincident
  have hbaseRowSelected : baseRow ∈ base :=
    perfectEdgeAtVertex_mem edges base hbase (embedding vertex)
  have hbaseRowIncident : (edges baseRow).Incident
      (embedding vertex) :=
    perfectEdgeAtVertex_incident edges base hbase (embedding vertex)
  rcases hbaseRowIncident with hsource | htarget
  · refine ⟨(baseRow, 0), ?_, hbaseRowSelected, ?_⟩
    · apply embedding.injective
      exact (hendpoints baseRow hbaseRowFlip).1.trans hsource.symm
    · rw [hboundary]
      exact hbaseRowFlip
  · refine ⟨(baseRow, 1), ?_, hbaseRowSelected, ?_⟩
    · apply embedding.injective
      exact (hendpoints baseRow hbaseRowFlip).2.trans htarget.symm
    · rw [hboundary]
      exact hbaseRowFlip
/-! The row support of a matching-preserving flip has degree two at
every vertex it touches. -/

/-- At a vertex touched by two distinct flip rows, their incident
darts are the only flip darts at that vertex. -/
theorem matchingFlip_twoBoundaryDarts_only
    {K : Type} {m e : ℕ}
    (system : PermutationSystem (Fin e × Fin 2))
    (edges : Fin e → Edge K (2 * m))
    (embedding : OrbitQuotient system.left ↪ Fin (2 * m))
    (base flip : Finset (Fin e))
    (hbase : IsPerfectSelection edges base)
    (hflipped : IsPerfectSelection edges (base ∆ flip))
    (hendpoints : ∀ row ∈ flip,
      embedding (rowVertexSource system row) = (edges row).source ∧
        embedding (rowVertexTarget system row) = (edges row).target)
    (vertex : OrbitQuotient system.left)
    (first second : Fin e × Fin 2)
    (hfirstVertex : vertexOrbitOfDart system first = vertex)
    (hsecondVertex : vertexOrbitOfDart system second = vertex)
    (hfirstFlip : first.1 ∈ flip)
    (hsecondFlip : second.1 ∈ flip)
    (hdistinctRows : first.1 ≠ second.1)
    (dart : Fin e × Fin 2)
    (hvertex : vertexOrbitOfDart system dart = vertex)
    (hflip : dart.1 ∈ flip) :
    dart = first ∨ dart = second := by
  have hnonloop (row : Fin e) (hrow : row ∈ flip) :
      rowVertexSource system row ≠ rowVertexTarget system row := by
    intro heq
    have hpair := hendpoints row hrow
    exact (edges row).distinct
      (hpair.1.symm.trans
        ((congrArg embedding heq).trans hpair.2))
  have hincident (candidate : Fin e × Fin 2)
      (hcandidateVertex : vertexOrbitOfDart system candidate = vertex)
      (hrow : candidate.1 ∈ flip) :
      (edges candidate.1).Incident (embedding vertex) := by
    rcases candidate with ⟨row, flag⟩
    fin_cases flag
    · left
      exact (congrArg embedding hcandidateVertex).symm.trans
        (hendpoints row hrow).1
    · right
      exact (congrArg embedding hcandidateVertex).symm.trans
        (hendpoints row hrow).2
  have hfirstPair :=
    (matchingFlip_incident_iff_pair edges base flip hbase hflipped
      (embedding vertex) first.1
      (hincident first hfirstVertex hfirstFlip)).mp hfirstFlip
  have hsecondPair :=
    (matchingFlip_incident_iff_pair edges base flip hbase hflipped
      (embedding vertex) second.1
      (hincident second hsecondVertex hsecondFlip)).mp hsecondFlip
  have hpair :=
    (matchingFlip_incident_iff_pair edges base flip hbase hflipped
      (embedding vertex) dart.1
      (hincident dart hvertex hflip)).mp hflip
  have hrowOptions : dart.1 = first.1 ∨ dart.1 = second.1 := by
    rcases hfirstPair.2 with hfirstOld | hfirstNew
    · rcases hsecondPair.2 with hsecondOld | hsecondNew
      · exact False.elim
          (hdistinctRows (hfirstOld.trans hsecondOld.symm))
      · rcases hpair.2 with hrowOld | hrowNew
        · exact Or.inl (hrowOld.trans hfirstOld.symm)
        · exact Or.inr (hrowNew.trans hsecondNew.symm)
    · rcases hsecondPair.2 with hsecondOld | hsecondNew
      · rcases hpair.2 with hrowOld | hrowNew
        · exact Or.inr (hrowOld.trans hsecondOld.symm)
        · exact Or.inl (hrowNew.trans hfirstNew.symm)
      · exact False.elim
          (hdistinctRows (hfirstNew.trans hsecondNew.symm))
  rcases hrowOptions with heq | heq
  · exact Or.inl (rowDarts_eq_of_sameRow_sameVertex system
      dart first heq (hvertex.trans hfirstVertex.symm)
      (hnonloop dart.1 hflip))
  · exact Or.inr (rowDarts_eq_of_sameRow_sameVertex system
      dart second heq (hvertex.trans hsecondVertex.symm)
      (hnonloop dart.1 hflip))

/-- Two distinct toggle rows at one vertex are the only boundary
rows there. Their darts have opposite region-side face bits. -/
theorem matchingFlip_twoBoundaryDarts_oppositeSides
    {K : Type} {m e : ℕ}
    (system : PermutationSystem (Fin e × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (edges : Fin e → Edge K (2 * m))
    (embedding : OrbitQuotient system.left ↪ Fin (2 * m))
    (base flip : Finset (Fin e))
    (hbase : IsPerfectSelection edges base)
    (hflipped : IsPerfectSelection edges (base ∆ flip))
    (hendpoints : ∀ row ∈ flip,
      embedding (rowVertexSource system row) = (edges row).source ∧
        embedding (rowVertexTarget system row) = (edges row).target)
    (region : Finset (FaceOrbit system))
    (hboundary : faceRegionBoundaryRows system region = flip)
    (vertex : OrbitQuotient system.left)
    (first second : Fin e × Fin 2)
    (hfirstVertex : vertexOrbitOfDart system first = vertex)
    (hsecondVertex : vertexOrbitOfDart system second = vertex)
    (hfirstBoundary : first.1 ∈ flip)
    (hsecondBoundary : second.1 ∈ flip)
    (hdistinctRows : first.1 ≠ second.1) :
    faceSource system first ∈ region ↔
      faceSource system second ∉ region := by
  have honly (dart : Fin e × Fin 2)
      (hvertex : vertexOrbitOfDart system dart = vertex)
      (hboundaryDart : dart.1 ∈ faceRegionBoundaryRows system region) :
      dart = first ∨ dart = second := by
    exact matchingFlip_twoBoundaryDarts_only system edges embedding
      base flip hbase hflipped hendpoints vertex first second
      hfirstVertex hsecondVertex hfirstBoundary hsecondBoundary
      hdistinctRows dart hvertex (hboundary ▸ hboundaryDart)
  apply faceRegion_twoBoundaryDarts_oppositeSides
    system hflag region vertex first second
    hfirstVertex hsecondVertex
    (by intro heq; exact hdistinctRows (congrArg Prod.fst heq))
  · rw [hboundary]
    exact hfirstBoundary
  · rw [hboundary]
    exact hsecondBoundary
  · exact honly

/-- Consecutive directed boundary rows of a matching-preserving
toggle see the same face-region side at their departure darts. The
incoming row is paired before comparing the two darts at their
common vertex. -/
theorem matchingFlip_boundaryStep_sameSide
    {K : Type} {m e : ℕ}
    (system : PermutationSystem (Fin e × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (edges : Fin e → Edge K (2 * m))
    (embedding : OrbitQuotient system.left ↪ Fin (2 * m))
    (base flip : Finset (Fin e))
    (hbase : IsPerfectSelection edges base)
    (hflipped : IsPerfectSelection edges (base ∆ flip))
    (hendpoints : ∀ row ∈ flip,
      embedding (rowVertexSource system row) = (edges row).source ∧
        embedding (rowVertexTarget system row) = (edges row).target)
    (region : Finset (FaceOrbit system))
    (hboundary : faceRegionBoundaryRows system region = flip)
    (incoming outgoing : Fin e × Fin 2)
    (hcommon : vertexOrbitOfDart system (system.right incoming) =
      vertexOrbitOfDart system outgoing)
    (hincoming : incoming.1 ∈ flip)
    (houtgoing : outgoing.1 ∈ flip)
    (hdistinctRows : incoming.1 ≠ outgoing.1) :
    faceSource system incoming ∈ region ↔
      faceSource system outgoing ∈ region := by
  have hpairedRow : (system.right incoming).1 = incoming.1 := by
    rcases incoming with ⟨row, flag⟩
    rw [hflag]
  have hpairOpposite := faceRegion_boundaryPairing_oppositeSides
    system hflag region incoming (by rw [hboundary]; exact hincoming)
  have hvertexOpposite := matchingFlip_twoBoundaryDarts_oppositeSides
    system hflag edges embedding base flip hbase hflipped
      hendpoints region hboundary
      (vertexOrbitOfDart system outgoing)
      (system.right incoming) outgoing
      hcommon rfl
      (hpairedRow ▸ hincoming) houtgoing
      (by rw [hpairedRow]; exact hdistinctRows)
  tauto

/-- Consecutive region-side boundary darts of a matching-preserving
flip lie in the same partial-rotation orbit. -/
theorem matchingFlip_boundaryStep_sameCycle
    {K : Type} {m e : ℕ}
    (system : PermutationSystem (Fin e × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (edges : Fin e → Edge K (2 * m))
    (embedding : OrbitQuotient system.left ↪ Fin (2 * m))
    (base flip : Finset (Fin e))
    (hbase : IsPerfectSelection edges base)
    (hflipped : IsPerfectSelection edges (base ∆ flip))
    (hendpoints : ∀ row ∈ flip,
      embedding (rowVertexSource system row) = (edges row).source ∧
        embedding (rowVertexTarget system row) = (edges row).target)
    (region : Finset (FaceOrbit system))
    (hboundary : faceRegionBoundaryRows system region = flip)
    (incoming outgoing : Fin e × Fin 2)
    (hcommon : vertexOrbitOfDart system (system.right incoming) =
      vertexOrbitOfDart system outgoing)
    (hincoming : incoming.1 ∈ flip)
    (houtgoing : outgoing.1 ∈ flip)
    (hdistinctRows : incoming.1 ≠ outgoing.1)
    (hincomingSide : faceSource system incoming ∈ region)
    (houtgoingSide : faceSource system outgoing ∈ region) :
    (faceRegionRotation system
      (rowPairing_involutive system hflag) region).SameCycle
        (⟨incoming, hincomingSide⟩ : FaceRegionDart system region)
        (⟨outgoing, houtgoingSide⟩ : FaceRegionDart system region) := by
  have hpairedRow : (system.right incoming).1 = incoming.1 := by
    rcases incoming with ⟨row, flag⟩
    rw [hflag]
  apply faceRegionPartialRotation_incoming_sameCycle_outgoing
    system hflag region incoming outgoing hincomingSide houtgoingSide
  · rw [hboundary]
    exact hincoming
  · exact hcommon
  · intro dart hvertex hboundaryDart
    apply matchingFlip_twoBoundaryDarts_only system edges embedding
      base flip hbase hflipped hendpoints
      (vertexOrbitOfDart system outgoing)
      (system.right incoming) outgoing hcommon rfl
      (hpairedRow ▸ hincoming) houtgoing
      (by rw [hpairedRow]; exact hdistinctRows)
      dart hvertex
    rw [← hboundary]
    exact hboundaryDart

end
end SymPlGH.Algorithm.Pfaffian
