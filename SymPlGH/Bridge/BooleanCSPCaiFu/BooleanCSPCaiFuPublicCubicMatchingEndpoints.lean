module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPublicCubicMatchingCode
public import SymPlGH.Bridge.MatchingRawCodeSharedEndpoint

/-!
# Original graph endpoints in the physical matching incidence code

This file identifies the first and second right ports of each original
public graph edge with their actual left vertex rows. The row order is
preserved even for parallel occurrences.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open SymPlGH.Problem.CSP
open PlanarHom.Complexity
open PlanarHom.PlanarityRotationCode
open SymPlGH.GHStatement
open scoped Classical

private theorem binaryID_mem_candidate_at_scope
    (g : MixedCode) (hg : g.Valid 1 1)
    (id : ℕ) (hid : id < 2 * g.edges.length)
    (vertex : Fin g.vertices)
    (hscope : (mixedToBinaryUnaryRaw g).scopeOccurrenceRow[id]? =
      some vertex.val) :
    id ∈ (caiFuSignedNandPlanarCandidateRows g)[vertex.val]'(by
      rw [caiFuSignedNandPlanarCandidateRows_length]
      exact vertex.isLt) := by
  obtain ⟨found, hfound⟩ :=
    caiFuSignedNand_binaryID_mem_LR g hg id hid
  have hfoundScope := caiFuSignedNandLREdgeRows_scopeAt
    g hg found id hfound
  have hsame : found = vertex := by
    apply Fin.ext
    exact Option.some.inj (hfoundScope.symm.trans hscope)
  subst found
  rw [caiFuSignedNandPlanarCandidateRows_get]
  exact List.mem_append_left _ hfound

/-- The physical left row at the original source vertex contains the
first scope port of that exact edge occurrence. -/
theorem caiFuSignedNandCandidateRawCode_firstPort_leftNumeric
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (edge : Fin input.val.edges.length) :
    2 * edge.val ∈
      (((caiFuSignedNandCandidateRawCode palette input).left.map
        (fun row => row.ports.map Fin.val))[
          ((input.val.toMultiGraph input.property.1).src edge).val]?.getD []) := by
  let vertex := (input.val.toMultiGraph input.property.1).src edge
  have hscope := caiFuSignedNand_edgeFirstScopeID input.val edge
  change (mixedToBinaryUnaryRaw input.val).scopeOccurrenceRow[2 * edge.val]? =
    some vertex.val at hscope
  have hmem := binaryID_mem_candidate_at_scope input.val
    input.property.1 (2 * edge.val) (by omega) vertex hscope
  rw [caiFuSignedNandCandidateRawCode_leftRows]
  have hv : vertex.val <
      (caiFuSignedNandPlanarCandidateRows input.val).length := by
    rw [caiFuSignedNandPlanarCandidateRows_length]
    exact vertex.isLt
  change 2 * edge.val ∈
    (caiFuSignedNandPlanarCandidateRows input.val)[vertex.val]?.getD []
  simpa only [List.getElem?_eq_getElem hv,
    Option.getD_some] using hmem

/-- The physical left row at the original target vertex contains the
second scope port of that exact edge occurrence. -/
theorem caiFuSignedNandCandidateRawCode_secondPort_leftNumeric
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (edge : Fin input.val.edges.length) :
    2 * edge.val + 1 ∈
      (((caiFuSignedNandCandidateRawCode palette input).left.map
        (fun row => row.ports.map Fin.val))[
          ((input.val.toMultiGraph input.property.1).dst edge).val]?.getD []) := by
  let vertex := (input.val.toMultiGraph input.property.1).dst edge
  have hscope := caiFuSignedNand_edgeSecondScopeID input.val edge
  change (mixedToBinaryUnaryRaw input.val).scopeOccurrenceRow[2 * edge.val + 1]? =
    some vertex.val at hscope
  have hmem := binaryID_mem_candidate_at_scope input.val
    input.property.1 (2 * edge.val + 1) (by omega) vertex hscope
  rw [caiFuSignedNandCandidateRawCode_leftRows]
  have hv : vertex.val <
      (caiFuSignedNandPlanarCandidateRows input.val).length := by
    rw [caiFuSignedNandPlanarCandidateRows_length]
    exact vertex.isLt
  change 2 * edge.val + 1 ∈
    (caiFuSignedNandPlanarCandidateRows input.val)[vertex.val]?.getD []
  simpa only [List.getElem?_eq_getElem hv,
    Option.getD_some] using hmem

/-- The first physical right flag is contained in the left row of
the source endpoint of the same original edge occurrence. -/
theorem caiFuXZZMatchingRawCode_firstPort_leftMem
    (input : CaiFuXZZCubicBipartitePlaneSource)
    (edge : Fin input.val.val.edges.length) :
    let raw := caiFuXZZMatchingRawCode input
    let signed := input.toGraphCubic.val
    let index : Fin signed.val.edges.length :=
      ⟨edge.val, by
        change edge.val < input.val.val.toPlanarHomMixedCode.edges.length
        simpa only [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode,
          List.length_map] using edge.isLt⟩
    let vertex := (signed.val.toMultiGraph signed.property.1).src index
    let leftRow : Fin raw.left.length :=
      ⟨vertex.val, by
        rw [caiFuXZZMatchingRawCode_leftLength]
        exact vertex.isLt⟩
    let rightRow : Fin raw.right.length :=
      ⟨edge.val, by
        rw [caiFuXZZMatchingRawCode_rightLength]
        exact edge.isLt⟩
    (raw.right.get rightRow).ports.get
      ⟨0, by rw [caiFuXZZMatchingRawCode_rightArity input
        (raw.right.get rightRow) (List.get_mem _ _)]; decide⟩ ∈
      (raw.left.get leftRow).ports := by
  dsimp
  let signed := input.toGraphCubic.val
  let index : Fin signed.val.edges.length := ⟨edge.val, by
    change edge.val < input.val.val.toPlanarHomMixedCode.edges.length
    simpa only [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode,
      List.length_map] using edge.isLt⟩
  let vertex := (signed.val.toMultiGraph signed.property.1).src index
  let raw := caiFuXZZMatchingRawCode input
  let leftRow : Fin raw.left.length := ⟨vertex.val, by
    rw [caiFuXZZMatchingRawCode_leftLength]
    exact vertex.isLt⟩
  let rightRow : Fin raw.right.length := ⟨edge.val, by
    rw [caiFuXZZMatchingRawCode_rightLength]
    exact edge.isLt⟩
  have hnum := caiFuSignedNandCandidateRawCode_firstPort_leftNumeric
    caiFuGWNandDegree34Palette signed index
  have hleft : 2 * edge.val ∈
      (raw.left.get leftRow).ports.map Fin.val := by
    change 2 * edge.val ∈
      ((raw.left.map (fun row => row.ports.map Fin.val))[vertex.val]?.getD [])
      at hnum
    rw [List.getElem?_map, List.getElem?_eq_getElem leftRow.isLt] at hnum
    exact hnum
  obtain ⟨port, hport, hval⟩ := List.mem_map.mp hleft
  have hright := caiFuXZZMatchingRawCode_firstPort_val input edge
  have heq : port = (raw.right.get rightRow).ports.get
      ⟨0, by rw [caiFuXZZMatchingRawCode_rightArity input
        (raw.right.get rightRow) (List.get_mem _ _)]; decide⟩ := by
    apply Fin.ext
    exact hval.trans hright.symm
  change (raw.right.get rightRow).ports.get
    ⟨0, by rw [caiFuXZZMatchingRawCode_rightArity input
      (raw.right.get rightRow) (List.get_mem _ _)]; decide⟩ ∈
      (raw.left.get leftRow).ports
  rw [← heq]
  exact hport

/-- The second physical right flag is contained in the left row of
the target endpoint of the same original edge occurrence. -/
theorem caiFuXZZMatchingRawCode_secondPort_leftMem
    (input : CaiFuXZZCubicBipartitePlaneSource)
    (edge : Fin input.val.val.edges.length) :
    let raw := caiFuXZZMatchingRawCode input
    let signed := input.toGraphCubic.val
    let index : Fin signed.val.edges.length :=
      ⟨edge.val, by
        change edge.val < input.val.val.toPlanarHomMixedCode.edges.length
        simpa only [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode,
          List.length_map] using edge.isLt⟩
    let vertex := (signed.val.toMultiGraph signed.property.1).dst index
    let leftRow : Fin raw.left.length :=
      ⟨vertex.val, by
        rw [caiFuXZZMatchingRawCode_leftLength]
        exact vertex.isLt⟩
    let rightRow : Fin raw.right.length :=
      ⟨edge.val, by
        rw [caiFuXZZMatchingRawCode_rightLength]
        exact edge.isLt⟩
    (raw.right.get rightRow).ports.get
      ⟨1, by rw [caiFuXZZMatchingRawCode_rightArity input
        (raw.right.get rightRow) (List.get_mem _ _)]; decide⟩ ∈
      (raw.left.get leftRow).ports := by
  dsimp
  let signed := input.toGraphCubic.val
  let index : Fin signed.val.edges.length := ⟨edge.val, by
    change edge.val < input.val.val.toPlanarHomMixedCode.edges.length
    simpa only [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode,
      List.length_map] using edge.isLt⟩
  let vertex := (signed.val.toMultiGraph signed.property.1).dst index
  let raw := caiFuXZZMatchingRawCode input
  let leftRow : Fin raw.left.length := ⟨vertex.val, by
    rw [caiFuXZZMatchingRawCode_leftLength]
    exact vertex.isLt⟩
  let rightRow : Fin raw.right.length := ⟨edge.val, by
    rw [caiFuXZZMatchingRawCode_rightLength]
    exact edge.isLt⟩
  have hnum := caiFuSignedNandCandidateRawCode_secondPort_leftNumeric
    caiFuGWNandDegree34Palette signed index
  have hleft : 2 * edge.val + 1 ∈
      (raw.left.get leftRow).ports.map Fin.val := by
    change 2 * edge.val + 1 ∈
      ((raw.left.map (fun row => row.ports.map Fin.val))[vertex.val]?.getD [])
      at hnum
    rw [List.getElem?_map, List.getElem?_eq_getElem leftRow.isLt] at hnum
    exact hnum
  obtain ⟨port, hport, hval⟩ := List.mem_map.mp hleft
  have hright := caiFuXZZMatchingRawCode_secondPort_val input edge
  have heq : port = (raw.right.get rightRow).ports.get
      ⟨1, by rw [caiFuXZZMatchingRawCode_rightArity input
        (raw.right.get rightRow) (List.get_mem _ _)]; decide⟩ := by
    apply Fin.ext
    exact hval.trans hright.symm
  change (raw.right.get rightRow).ports.get
    ⟨1, by rw [caiFuXZZMatchingRawCode_rightArity input
      (raw.right.get rightRow) (List.get_mem _ _)]; decide⟩ ∈
      (raw.left.get leftRow).ports
  rw [← heq]
  exact hport

/-- The matching graph reads the first endpoint from exactly the
original source vertex's physical left row. -/
theorem caiFuXZZMatchingRawCode_firstEndpoint
    (input : CaiFuXZZCubicBipartitePlaneSource)
    (edge : Fin input.val.val.edges.length) :
    let raw := caiFuXZZMatchingRawCode input
    let signed := input.toGraphCubic.val
    let index : Fin signed.val.edges.length :=
      ⟨edge.val, by
        change edge.val < input.val.val.toPlanarHomMixedCode.edges.length
        simpa only [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode,
          List.length_map] using edge.isLt⟩
    let vertex := (signed.val.toMultiGraph signed.property.1).src index
    let leftRow : Fin raw.left.length :=
      ⟨vertex.val, by
        rw [caiFuXZZMatchingRawCode_leftLength]
        exact vertex.isLt⟩
    let rightRow : Fin raw.right.length :=
      ⟨edge.val, by
        rw [caiFuXZZMatchingRawCode_rightLength]
        exact edge.isLt⟩
    endpointVertex [3] [(1 : ℚ)] raw
      (caiFuXZZMatchingRawCode_wellFormed input) rightRow 0 =
      leftRow := by
  dsimp
  let signed := input.toGraphCubic.val
  let index : Fin signed.val.edges.length := ⟨edge.val, by
    change edge.val < input.val.val.toPlanarHomMixedCode.edges.length
    simpa only [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode,
      List.length_map] using edge.isLt⟩
  let vertex := (signed.val.toMultiGraph signed.property.1).src index
  let raw := caiFuXZZMatchingRawCode input
  let leftRow : Fin raw.left.length := ⟨vertex.val, by
    rw [caiFuXZZMatchingRawCode_leftLength]
    exact vertex.isLt⟩
  let rightRow : Fin raw.right.length := ⟨edge.val, by
    rw [caiFuXZZMatchingRawCode_rightLength]
    exact edge.isLt⟩
  have hshared := caiFuXZZMatchingRawCode_firstPort_leftMem input edge
  change (raw.right.get rightRow).ports.get
    ⟨0, by rw [caiFuXZZMatchingRawCode_rightArity input
      (raw.right.get rightRow) (List.get_mem _ _)]; decide⟩ ∈
      (raw.left.get leftRow).ports at hshared
  exact matchingEndpoint_eq_of_sharedPort [3] [(1 : ℚ)] raw
    (caiFuXZZMatchingRawCode_wellFormed input) rightRow 0 leftRow hshared

/-- The matching graph reads the second endpoint from exactly the
original target vertex's physical left row. -/
theorem caiFuXZZMatchingRawCode_secondEndpoint
    (input : CaiFuXZZCubicBipartitePlaneSource)
    (edge : Fin input.val.val.edges.length) :
    let raw := caiFuXZZMatchingRawCode input
    let signed := input.toGraphCubic.val
    let index : Fin signed.val.edges.length :=
      ⟨edge.val, by
        change edge.val < input.val.val.toPlanarHomMixedCode.edges.length
        simpa only [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode,
          List.length_map] using edge.isLt⟩
    let vertex := (signed.val.toMultiGraph signed.property.1).dst index
    let leftRow : Fin raw.left.length :=
      ⟨vertex.val, by
        rw [caiFuXZZMatchingRawCode_leftLength]
        exact vertex.isLt⟩
    let rightRow : Fin raw.right.length :=
      ⟨edge.val, by
        rw [caiFuXZZMatchingRawCode_rightLength]
        exact edge.isLt⟩
    endpointVertex [3] [(1 : ℚ)] raw
      (caiFuXZZMatchingRawCode_wellFormed input) rightRow 1 =
      leftRow := by
  dsimp
  let signed := input.toGraphCubic.val
  let index : Fin signed.val.edges.length := ⟨edge.val, by
    change edge.val < input.val.val.toPlanarHomMixedCode.edges.length
    simpa only [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode,
      List.length_map] using edge.isLt⟩
  let vertex := (signed.val.toMultiGraph signed.property.1).dst index
  let raw := caiFuXZZMatchingRawCode input
  let leftRow : Fin raw.left.length := ⟨vertex.val, by
    rw [caiFuXZZMatchingRawCode_leftLength]
    exact vertex.isLt⟩
  let rightRow : Fin raw.right.length := ⟨edge.val, by
    rw [caiFuXZZMatchingRawCode_rightLength]
    exact edge.isLt⟩
  have hshared := caiFuXZZMatchingRawCode_secondPort_leftMem input edge
  change (raw.right.get rightRow).ports.get
    ⟨1, by rw [caiFuXZZMatchingRawCode_rightArity input
      (raw.right.get rightRow) (List.get_mem _ _)]; decide⟩ ∈
      (raw.left.get leftRow).ports at hshared
  exact matchingEndpoint_eq_of_sharedPort [3] [(1 : ℚ)] raw
    (caiFuXZZMatchingRawCode_wellFormed input) rightRow 1 leftRow hshared

end SymPlGH.Bridge
