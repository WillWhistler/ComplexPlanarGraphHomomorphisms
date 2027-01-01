module

public import SymPlGH.Bridge.Map.MapPrimalLocalPrefixPacket
public import SymPlGH.Bridge.Map.MapPrimalChildSelectedDart
public import SymPlGH.Bridge.Map.MapPrimalRootNumericScan
public import SymPlGH.Bridge.Map.MapPrimalVertexNumericTour
public import SymPlGH.Source.Numeric.NumericPhysicalFrontRowProgram
public import SymPlGH.Source.Numeric.NumericPhysicalPrefixSitesProgram

/-!
# Physical front rows from source tables

The standard-TM2 front-row program reads the public rotation and
pairing tables together with the supplied selected-parent-dart and
root identifiers. On a physical tree certificate it prints exactly
the numbered row used for local prefix chains.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

/-- The selected dart identifier of a vertex is its primal dart. -/
theorem MapTreeCotreeCertificate.primalSelectedDart_getD
    (vertex : NumericMapVertex code) :
    certificate.primalSelectedDartIdentifiers.getD
      vertex.val.val 0 = (certificate.primalDart vertex).val := by
  have hindex : vertex.val.val < code.dartCount := by
    simpa only [MapCode.faceDualCode] using vertex.val.isLt
  have hfin : (⟨vertex.val.val, hindex⟩ : Fin code.dartCount) =
      vertex.val := Fin.ext rfl
  simp only [MapTreeCotreeCertificate.primalSelectedDartIdentifiers]
  rw [List.getD, List.getElem?_ofFn]
  simp only [hindex, ↓reduceDIte, Option.getD_some,
    hfin, numericVertexBefore_identifier code hwell vertex]

/-- The successor table at the pairing partner of the selected dart of a vertex is the rotation
    image of the vertex's parent dart. -/
theorem MapTreeCotreeCertificate.primalParentDart_start_getD
    (vertex : NumericMapVertex code) :
    (numericSuccessorTable code.rotation).getD
      (code.pairingIdentifiers.getD
        (certificate.primalSelectedDartIdentifiers.getD
          vertex.val.val 0) 0) 0 =
      (code.rotation (certificate.primalParentDart vertex)).val := by
  rw [certificate.primalSelectedDart_getD vertex]
  unfold MapTreeCotreeCertificate.primalParentDart
  simp [MapCode.pairingIdentifiers, numericSuccessorTable]

/-- The front-row program computes the local front row of a primal vertex from the source tables. -/
theorem MapTreeCotreeCertificate.primalLocalFrontRow_program
    (vertex : NumericMapVertex code) :
    numericPhysicalFrontRowAtVertexProgram.run
      (((code.pairingIdentifiers,
          certificate.primalSelectedDartIdentifiers),
        certificate.primal.root.val.val),
        (numericSuccessorTable code.rotation,
          vertex.val.val)) =
      (certificate.primalLocalFrontRow vertex).map Fin.val := by
  rw [numericPhysicalFrontRowAtVertexProgram_run]
  by_cases hroot : vertex = certificate.primal.root
  · subst vertex
    simp only [MapTreeCotreeCertificate.primalLocalFrontRow,
      ↓reduceIte]
    change certificate.primalNumericRootRow.dropLast =
      certificate.primalRootRow.dropLast.map Fin.val
    rw [certificate.primalNumericRootRow_eq]
    exact List.map_dropLast.symm
  · have hnumber : vertex.val.val ≠
        certificate.primal.root.val.val := by
      intro heq
      exact hroot (Subtype.ext (Fin.ext heq))
    rw [ite_eq_right hnumber,
      certificate.primalParentDart_start_getD vertex]
    simp only [MapTreeCotreeCertificate.primalLocalFrontRow,
      hroot, ↓reduceIte]
    change (certificate.primalNumericVertexRow vertex).dropLast =
      ((certificate.primalVertexRow vertex).dropLast).map Fin.val
    rw [certificate.primalNumericVertexRow_eq]
    exact List.map_dropLast.symm

/-- The source-paid program prints one positive prefix site for each
physical front-row slot, in that row's order. -/
theorem MapTreeCotreeCertificate.primalLocalPrefixSitesAtVertex_program
    (vertex : NumericMapVertex code) :
    numericPhysicalPrefixSitesAtVertexProgram.run
      (((code.pairingIdentifiers,
          certificate.primalSelectedDartIdentifiers),
        certificate.primal.root.val.val),
        (numericSuccessorTable code.rotation,
          vertex.val.val)) =
      List.ofFn
        (fun slot : Fin (certificate.primalLocalFrontRow vertex).length =>
          (vertex.val.val, slot.val + 1)) := by
  rw [numericPhysicalPrefixSitesAtVertexProgram_run,
    certificate.primalLocalFrontRow_program,
    List.mapIdx_eq_ofFn]
  simp only [List.length_map]
  rfl

/-- A source-paid representative is exactly the number of one typed
physical vertex. -/
theorem numericVertexRepresentatives_mem_iff_physical
    (code : MapCode) (hwell : code.WellFormed) (number : ℕ) :
    number ∈ numericVertexRepresentatives.run
      (numericSuccessorTable code.rotation) ↔
      ∃ vertex : NumericMapVertex code,
        vertex.val.val = number := by
  rw [mem_numericVertexRepresentatives_mapCode]
  have hrotation : code.faceDualCode.faceRotation =
      code.rotation :=
    funext (code.faceDualCode_faceRotation hwell)
  constructor
  · rintro ⟨dart, rfl, hfixed⟩
    have hface :
        mapFaceId code.faceDualCode dart = dart := by
      change permutationOrbitId
        code.faceDualCode.faceRotation dart = dart
      rw [hrotation]
      exact hfixed
    exact ⟨⟨dart, hface⟩, rfl⟩
  · rintro ⟨vertex, rfl⟩
    refine ⟨vertex.val, rfl, ?_⟩
    have hface := vertex.property
    change permutationOrbitId
      code.faceDualCode.faceRotation vertex.val = vertex.val at hface
    rw [hrotation] at hface
    exact hface

/-- A numeric site is printed exactly when it denotes a physical
vertex and a positive prefix within that vertex's front row. -/
theorem MapTreeCotreeCertificate.primalLocalPrefixSites_program_mem_iff
    (number count : ℕ) :
    (number, count) ∈ numericPhysicalPrefixSitesProgram.run
      (((code.pairingIdentifiers,
          certificate.primalSelectedDartIdentifiers),
        certificate.primal.root.val.val),
        numericSuccessorTable code.rotation) ↔
      ∃ vertex : NumericMapVertex code,
        vertex.val.val = number ∧
        1 ≤ count ∧
        count ≤ (certificate.primalLocalFrontRow vertex).length := by
  rw [numericPhysicalPrefixSitesProgram_run]
  constructor
  · intro hsite
    obtain ⟨identifier, hrepresentative, hlocal⟩ :=
      List.mem_flatMap.mp hsite
    obtain ⟨vertex, hidentifier⟩ :=
      (numericVertexRepresentatives_mem_iff_physical
        code hwell identifier).mp hrepresentative
    rw [← hidentifier,
      certificate.primalLocalPrefixSitesAtVertex_program] at hlocal
    obtain ⟨slot, hslot⟩ := List.mem_ofFn.mp hlocal
    have hnumber : vertex.val.val = number :=
      congrArg Prod.fst hslot
    have hcount : slot.val + 1 = count :=
      congrArg Prod.snd hslot
    exact ⟨vertex, hnumber, by omega, by omega⟩
  · rintro ⟨vertex, hnumber, hpositive, hbound⟩
    apply List.mem_flatMap.mpr
    refine ⟨vertex.val.val, ?_, ?_⟩
    · exact (numericVertexRepresentatives_mem_iff_physical
        code hwell vertex.val.val).mpr ⟨vertex, rfl⟩
    · rw [← hnumber,
        certificate.primalLocalPrefixSitesAtVertex_program]
      apply List.mem_ofFn.mpr
      refine ⟨⟨count - 1, by omega⟩, ?_⟩
      simp [Nat.sub_add_cancel hpositive]

/-- The proof-side semantic site list has the same membership
condition as the source-paid printer. -/
theorem MapTreeCotreeCertificate.primalLocalPrefixSites_mem_iff
    (vertex : NumericMapVertex code) (count : ℕ) :
    (vertex, count) ∈ certificate.primalLocalPrefixSites ↔
      1 ≤ count ∧
        count ≤ (certificate.primalLocalFrontRow vertex).length := by
  constructor
  · exact certificate.primalLocalPrefixSites_count_bounds
      (vertex, count)
  · rintro ⟨hpositive, hbound⟩
    unfold MapTreeCotreeCertificate.primalLocalPrefixSites
    apply List.mem_flatMap.mpr
    refine ⟨vertex, by simp, ?_⟩
    apply List.mem_ofFn.mpr
    refine ⟨⟨count - 1, by omega⟩, ?_⟩
    simp [Nat.sub_add_cancel hpositive]

/-- The source-paid printer and the semantic packet have exactly the
same numeric vertex/prefix sites, independently of list order. -/
theorem MapTreeCotreeCertificate.primalLocalPrefixSites_program_iff
    (number count : ℕ) :
    (number, count) ∈ numericPhysicalPrefixSitesProgram.run
      (((code.pairingIdentifiers,
          certificate.primalSelectedDartIdentifiers),
        certificate.primal.root.val.val),
        numericSuccessorTable code.rotation) ↔
      ∃ vertex : NumericMapVertex code,
        vertex.val.val = number ∧
          (vertex, count) ∈ certificate.primalLocalPrefixSites := by
  rw [certificate.primalLocalPrefixSites_program_mem_iff]
  simp only [certificate.primalLocalPrefixSites_mem_iff]

end SymPlGH.Bridge
