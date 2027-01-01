module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandUnaryRowSplit
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerLeftRotationPort

/-!
# Selected source port in the printed signed-NAND incidence map

The previous port selected by a unary leaf is the last element of the
already printed row. The new unary port follows it immediately in the
final public RawCode, so the canonical map has the same selected-site
rotation as the certified physical leaf schedule.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open PlanarHom.Complexity
open SymPlGH.GHStatement

/-- A cyclic row whose numeric ports contain `prior ++ new :: suffix`
turns the last port of a nonempty prior directly to `new`. -/
private theorem row_nextPort_of_prefix_last
    {edges : ℕ} (row : Row edges)
    (prior : List ℕ) (next : Fin edges)
    (suffix : List ℕ) (site : Fin edges)
    (hrow : row.ports.map Fin.val =
      prior ++ next.val :: suffix)
    (hlast : prior.getLast? = some site.val) :
    ∃ port : Fin row.ports.length,
      row.ports.get port = site ∧
      row.nextPort port = next := by
  have hlastMem : site.val ∈ prior.getLast? := by
    rw [hlast]
    simp
  have hprefix := List.dropLast_append_getLast?
    site.val hlastMem
  let before := prior.dropLast
  have hsplit : row.ports.map Fin.val =
      before ++ site.val :: next.val :: suffix := by
    rw [hrow, ← hprefix]
    simp [before, List.append_assoc]
  have hlen : before.length + 1 < row.ports.length := by
    have h := congrArg List.length hsplit
    simp only [List.length_map, List.length_append,
      List.length_cons] at h
    omega
  let port : Fin row.ports.length :=
    ⟨before.length, by omega⟩
  have hcurrentNumeric :
      (row.ports.map Fin.val)[before.length]? =
        some site.val := by
    rw [hsplit]
    rw [List.getElem?_append_right (by omega :
      before.length ≤ before.length)]
    simp
  have hnextNumeric :
      (row.ports.map Fin.val)[before.length + 1]? =
        some next.val := by
    rw [hsplit]
    rw [List.getElem?_append_right (by omega :
      before.length ≤ before.length + 1)]
    simp
  have hcurrent : row.ports.get port = site := by
    apply Fin.ext
    have hbound : before.length <
        (row.ports.map Fin.val).length := by
      rw [List.length_map]
      exact port.isLt
    rw [List.getElem?_eq_getElem hbound] at hcurrentNumeric
    have h := Option.some.inj hcurrentNumeric
    simpa only [List.getElem_map, List.get_eq_getElem] using h
  have hnext :
      row.ports.get (⟨before.length + 1, hlen⟩ :
        Fin row.ports.length) = next := by
    apply Fin.ext
    have hbound : before.length + 1 <
        (row.ports.map Fin.val).length := by simpa using hlen
    rw [List.getElem?_eq_getElem hbound] at hnextNumeric
    have h := Option.some.inj hnextNumeric
    simpa only [List.getElem_map, List.get_eq_getElem] using h
  refine ⟨port, hcurrent, ?_⟩
  simpa only [Row.nextPort, port, Nat.mod_eq_of_lt hlen,
    List.get_eq_getElem] using hnext

/-- The public printed code turns the selected old left site directly
to this unary's new edge, regardless of later unaries at the vertex. -/
theorem caiFuSignedNandCandidateMap_selectedSite
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.unaries.length)
    (site : ℕ)
    (hsite : caiFuSignedNandUnaryLeafSite
      input.val input.property.1 index = some site) :
    (markerMapNumericTables
      (caiFuSignedNandCandidateMap input)).1[2 * site]? =
      some (2 * (2 * input.val.edges.length + index.val)) := by
  let g := input.val
  let raw := caiFuSignedNandCandidateRawCode palette input
  let vertex := caiFuSignedNandUnaryVertex g input.property.1 index
  have hrows := caiFuSignedNandCandidateRawCode_leftRows
    palette input
  have hrowLength : raw.left.length = g.vertices := by
    have h := congrArg List.length hrows
    simpa [raw, g] using h
  let row : Fin raw.left.length :=
    ⟨vertex.val, by rw [hrowLength]; exact vertex.isLt⟩
  have hrowNumeric :
      (raw.left.get row).ports.map Fin.val =
        (caiFuSignedNandPlanarCandidateRows g)[vertex.val]'(by
          rw [caiFuSignedNandPlanarCandidateRows_length]
          exact vertex.isLt) := by
    have h := congrArg (fun rows : List (List ℕ) =>
      rows[vertex.val]?) hrows
    have hleft : vertex.val <
        (raw.left.map (fun current => current.ports.map Fin.val)).length := by
      simp [hrowLength, vertex.isLt]
    have hright : vertex.val <
        (caiFuSignedNandPlanarCandidateRows g).length := by
      rw [caiFuSignedNandPlanarCandidateRows_length]
      exact vertex.isLt
    rw [List.getElem?_eq_getElem hleft,
      List.getElem?_eq_getElem hright] at h
    simpa only [List.getElem_map, Option.some.injEq,
      row, List.get_eq_getElem] using h
  obtain ⟨suffix, hsplit⟩ :=
    caiFuSignedNandCandidateRow_split_at_unary
      g input.property.1 index
  have hsiteSmall :=
    (caiFuSignedNandUnaryLeafSite_source
      g input.property.1 index site hsite).1
  have hedgeCount : raw.edgeCount =
      2 * g.edges.length + g.unaries.length :=
    caiFuSignedNandCandidateRawCode_edgeCount palette input
  let selected : Fin raw.edgeCount :=
    ⟨site, by rw [hedgeCount]; omega⟩
  let newEdge : Fin raw.edgeCount :=
    ⟨2 * g.edges.length + index.val, by
      rw [hedgeCount]
      omega⟩
  have hrow : (raw.left.get row).ports.map Fin.val =
      caiFuSignedNandUnaryPriorPorts g input.property.1 index ++
        newEdge.val :: suffix := by
    calc
      (raw.left.get row).ports.map Fin.val =
          (caiFuSignedNandPlanarCandidateRows g)[vertex.val]'(by
            rw [caiFuSignedNandPlanarCandidateRows_length]
            exact vertex.isLt) := hrowNumeric
      _ = _ := hsplit
  obtain ⟨port, hcurrent, hnext⟩ :=
    row_nextPort_of_prefix_last
      (raw.left.get row)
      (caiFuSignedNandUnaryPriorPorts g input.property.1 index)
      newEdge suffix selected hrow (by
        change caiFuSignedNandUnaryLeafSite g input.property.1 index =
          some site
        exact hsite)
  let hleft : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.left).count edge = 1 :=
    caiFuSignedNandCandidateRawCode_leftIncidence palette input
  let hright : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.right).count edge = 1 :=
    caiFuSignedNandCandidateRawCode_rightIncidence palette input
  have hrotation := markerMapNumericTables_toMapCode_left_port
    raw (canonicalRotation raw hleft hright)
    (canonicalRotation_matches raw hleft hright) row port
  rw [hcurrent, hnext] at hrotation
  rw [caiFuSignedNandCandidateMap_eq_canonical
    palette input hleft hright]
  simpa only [selected, newEdge, g] using hrotation

/-- The printed target and the actual planar unary-leaf schedule have
identical even successors at every site selected for attachment. -/
theorem caiFuSignedNandCandidateMap_selectedSite_eq_schedule
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.unaries.length)
    (site : ℕ)
    (hsite : caiFuSignedNandUnaryLeafSite
      input.val input.property.1 index = some site) :
    (markerMapNumericTables
      (caiFuSignedNandCandidateMap input)).1[2 * site]? =
    (markerMapNumericTables
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length
          (binaryLRComputedIncidenceMap
            input.val input.property.1))).1[2 * site]? :=
  (caiFuSignedNandCandidateMap_selectedSite
    palette input index site hsite).trans
      (caiFuSignedNandBinarySchedule_selectedSite
        input index site hsite).symm

end SymPlGH.Bridge
