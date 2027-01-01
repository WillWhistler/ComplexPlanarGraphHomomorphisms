module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandUnselectedFold
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandBinaryBaseCycle

/-!
# Binary ports untouched by unary leaves in the printed incidence code

The cyclic successor of an old binary port is unchanged by an appended
unary suffix unless it is the last binary port of its variable row.
The latter is exactly the first attachment site when that suffix is
nonempty. These are source-level facts about the literal public rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open SymPlGH.Statement
open SymPlGH.Source
open PlanarHom.Complexity
open PlanarHom.PlanarityLRDirect
open PlanarHom.PlanarityLRConstraints
open PlanarHom.PlanarityRotationCode
open PlanarHom.PlanarityLRRealization
open SymPlGH.Medial
open SymPlGH.GHStatement

private theorem formPerm_append_of_not_last
    (binary unary : List ℕ) (hbinary : binary.Nodup)
    (hjoined : (binary ++ unary).Nodup) (site : ℕ)
    (hsite : site ∈ binary)
    (hnotlast : binary.getLast? ≠ some site) :
    (binary ++ unary).formPerm site = binary.formPerm site := by
  obtain ⟨index, hindex, hvalue⟩ := List.getElem_of_mem hsite
  have hnext : index + 1 < binary.length := by
    by_contra h
    have hlastIndex : index = binary.length - 1 := by omega
    have hnonempty : binary ≠ [] := by
      intro heq
      simp [heq] at hindex
    have hlast : binary.getLast? = some site := by
      rw [List.getLast?_eq_getLast_of_ne_nil hnonempty]
      rw [List.getLast_eq_getElem hnonempty]
      simpa only [hlastIndex] using congrArg some hvalue
    exact hnotlast hlast
  have hnextJoined : index + 1 < (binary ++ unary).length := by
    simp only [List.length_append]
    omega
  have hcurrentJoined :
      (binary ++ unary)[index]'(by
        simp only [List.length_append]
        omega) = site := by
    simpa only [List.getElem_append_left hindex] using hvalue
  calc
    (binary ++ unary).formPerm site =
        (binary ++ unary)[index + 1]'hnextJoined := by
      rw [← hcurrentJoined]
      exact List.formPerm_apply_lt_getElem _ hjoined index hnextJoined
    _ = binary[index + 1]'hnext := by
      simp only [List.getElem_append_left hnext]
    _ = binary.formPerm site := by
      rw [← hvalue]
      exact (List.formPerm_apply_lt_getElem _ hbinary index hnext).symm

/-- If a variable has an old binary port and at least one source unary,
its last binary port is selected by the first unary at that variable. -/
theorem caiFuSignedNandBinaryLast_isSelected
    (g : MixedCode) (hg : g.Valid 1 1)
    (vertex : Fin g.vertices) (site : ℕ)
    (hlast :
      ((caiFuSignedNandLREdgeRows g)[vertex.val]'(by
        rw [caiFuSignedNandLREdgeRows_length]
        exact vertex.isLt)).getLast? = some site)
    (hnonempty :
      (caiFuSignedNandUnaryRowsProgram.run g)[vertex.val]'(by
        rw [caiFuSignedNandUnaryRowsProgram_length]
        exact vertex.isLt) ≠ []) :
    ∃ index : Fin g.unaries.length,
      caiFuSignedNandUnaryLeafSite g hg index = some site := by
  let unary :=
    (caiFuSignedNandUnaryRowsProgram.run g)[vertex.val]'(by
      rw [caiFuSignedNandUnaryRowsProgram_length]
      exact vertex.isLt)
  obtain ⟨first, tail, hrow⟩ := List.exists_cons_of_ne_nil hnonempty
  change unary = first :: tail at hrow
  have hfirstMem : first ∈ unary := by
    rw [hrow]
    simp
  obtain ⟨hbase, ⟨hscopeBound, hscope⟩⟩ :=
    (caiFuSignedNandUnaryRowsProgram_mem g vertex first).mp
      hfirstMem
  let number := first - 2 * g.edges.length
  have hnumber : number < g.unaries.length := by
    rw [caiFuSignedNand_scopeOccurrenceRow_length] at hscopeBound
    dsimp [number]
    omega
  let index : Fin g.unaries.length := ⟨number, hnumber⟩
  have hfirstID : first = 2 * g.edges.length + index.val := by
    dsimp [index, number]
    omega
  have hvertex : caiFuSignedNandUnaryVertex g hg index = vertex := by
    apply Fin.ext
    have hsource := caiFuSignedNand_unaryScopeID g index
    rw [← hfirstID] at hsource
    rw [List.getElem?_eq_getElem hscopeBound] at hsource
    exact (Option.some.inj hsource).symm.trans hscope
  have hbefore :
      unary.filter (fun id =>
        decide (id < 2 * g.edges.length + index.val)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro id hid
    rw [hrow] at hid
    rcases List.mem_cons.mp hid with rfl | htail
    · simp only [decide_eq_true_eq]
      omega
    · have hsorted : (first :: tail).Pairwise (· < ·) := by
        rw [← hrow]
        exact (caiFuSignedNandUnaryRowsProgram_sorted
          g vertex).pairwise
      have hless : first < id :=
        List.rel_of_pairwise_cons hsorted htail
      simp only [decide_eq_true_eq]
      omega
  refine ⟨index, ?_⟩
  unfold caiFuSignedNandUnaryLeafSite
  rw [caiFuSignedNandUnaryPriorPorts_eq g hg index]
  simp only [hvertex]
  rw [hbefore]
  simpa only [List.append_nil] using hlast

private theorem row_nextPort_formPerm_numeric
    {edges : ℕ} (row : Row edges)
    (hnum : (row.ports.map Fin.val).Nodup)
    (port : Fin row.ports.length) :
    (row.nextPort port).val =
      (row.ports.map Fin.val).formPerm
        ((row.ports.get port).val) := by
  have hindex : port.val <
      (row.ports.map Fin.val).length := by
    simpa only [List.length_map] using port.isLt
  have h := List.formPerm_apply_getElem
    (row.ports.map Fin.val) hnum port.val hindex
  simpa only [List.getElem_map, List.length_map,
    Row.nextPort, List.get_eq_getElem] using h.symm

/-- Read any left port's cyclic successor from the literal numeric
row, without depending on its dependent `Fin` position. -/
theorem markerMapNumericTables_toMapCode_left_formPerm
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (row : Fin code.left.length)
    (hnum : ((code.left.get row).ports.map Fin.val).Nodup)
    (site : ℕ)
    (hsite : site ∈ (code.left.get row).ports.map Fin.val) :
    (markerMapNumericTables (toMapCode code rotation)).1[
      2 * site]? =
      some (2 * (((code.left.get row).ports.map Fin.val).formPerm
        site)) := by
  obtain ⟨index, hindex, hvalue⟩ := List.getElem_of_mem hsite
  let port : Fin (code.left.get row).ports.length :=
    ⟨index, by simpa only [List.length_map] using hindex⟩
  have hcurrent : ((code.left.get row).ports.get port).val =
      site := by
    simpa only [List.getElem_map, List.get_eq_getElem,
      port] using hvalue
  have hnext := row_nextPort_formPerm_numeric
    (code.left.get row) hnum port
  have htable := markerMapNumericTables_toMapCode_left_port
    code rotation hrotation row port
  rw [hnext, hcurrent] at htable
  exact htable

/-- The printed map's even successor at an old binary incidence is
the literal form permutation of that variable's LR-plus-unary row. -/
theorem caiFuSignedNandCandidateMap_binary_formPerm
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (vertex : Fin input.val.vertices)
    (site : ℕ)
    (hmem : site ∈
      (caiFuSignedNandLREdgeRows input.val)[vertex.val]'(by
        rw [caiFuSignedNandLREdgeRows_length]
        exact vertex.isLt)) :
    (markerMapNumericTables
      (caiFuSignedNandCandidateMap input)).1[2 * site]? =
      some (2 * (((caiFuSignedNandPlanarCandidateRows
        input.val)[vertex.val]'(by
          rw [caiFuSignedNandPlanarCandidateRows_length]
          exact vertex.isLt)).formPerm site)) := by
  let g := input.val
  let raw := caiFuSignedNandCandidateRawCode palette input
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
      simp [hrowLength, g]
    have hright : vertex.val <
        (caiFuSignedNandPlanarCandidateRows g).length := by
      rw [caiFuSignedNandPlanarCandidateRows_length]
      exact vertex.isLt
    rw [List.getElem?_eq_getElem hleft,
      List.getElem?_eq_getElem hright] at h
    simpa only [List.getElem_map, Option.some.injEq,
      row, List.get_eq_getElem] using h
  have hnum : ((raw.left.get row).ports.map Fin.val).Nodup := by
    rw [hrowNumeric]
    exact caiFuSignedNandPlanarCandidateRows_nodup
      g input.property.1 vertex
  have hsite : site ∈
      (raw.left.get row).ports.map Fin.val := by
    rw [hrowNumeric, caiFuSignedNandPlanarCandidateRows_get]
    exact List.mem_append_left _ hmem
  let hleft : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.left).count edge = 1 :=
    caiFuSignedNandCandidateRawCode_leftIncidence palette input
  let hright : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.right).count edge = 1 :=
    caiFuSignedNandCandidateRawCode_rightIncidence palette input
  have htable := markerMapNumericTables_toMapCode_left_formPerm
    raw (canonicalRotation raw hleft hright)
    (canonicalRotation_matches raw hleft hright)
    row hnum site hsite
  rw [caiFuSignedNandCandidateMap_eq_canonical
    palette input hleft hright]
  simpa only [hrowNumeric, g] using htable

/-- The same binary port in the certified LR subdivision base has
the literal binary-row form permutation as numeric even successor. -/
theorem caiFuSignedNandBinaryBase_formPerm
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (vertex : Fin g.vertices) (site : ℕ)
    (hmem : site ∈
      (caiFuSignedNandLREdgeRows g)[vertex.val]'(by
        rw [caiFuSignedNandLREdgeRows_length]
        exact vertex.isLt)) :
    (markerMapNumericTables
      (binaryLRComputedIncidenceMap g hg)).1[2 * site]? =
        some (2 * (((caiFuSignedNandLREdgeRows g)[
          vertex.val]'(by
            rw [caiFuSignedNandLREdgeRows_length]
            exact vertex.isLt)).formPerm site)) := by
  have hsmall := caiFuSignedNandLREdgeRows_id_lt
    g hg vertex site hmem
  obtain ⟨rawDart, hedge, hscopeRaw⟩ :=
    caiFuSignedNand_binaryID_dart g site hsmall
  let dart : PlanarHom.MultiGraph.Medial.Dart
      (Fin g.edges.length) :=
    (⟨rawDart.1, hedge⟩, rawDart.2)
  have hscope :
      (binaryLRScopeIndexEquiv g.edges.length dart).val =
        site := by
    simpa only [binaryLRScopeIndexEquiv_val,
      caiFuSignedNandDartScopeID, dart] using hscopeRaw
  have hrawMem : rawDart ∈
      directRow g (decideAligned g).2 vertex.val := by
    have hrow :
      (caiFuSignedNandLREdgeRows g)[vertex.val]'(by
        rw [caiFuSignedNandLREdgeRows_length]
        exact vertex.isLt) =
        (directRow g (decideAligned g).2 vertex.val).map
          caiFuSignedNandDartScopeID := by
      simp [caiFuSignedNandLREdgeRows]
    rw [hrow] at hmem
    obtain ⟨other, hother, hvalue⟩ := List.mem_map.mp hmem
    have heq : other = rawDart :=
      caiFuSignedNandDartScopeID_injective
        (hvalue.trans hscopeRaw.symm)
    simpa only [heq] using hother
  have hhostRaw : host g rawDart = vertex.val :=
    (mem_directRow g hg (decideAligned g).2
      vertex.isLt rawDart).mp hrawMem |>.2
  have hvertex :
      ((g.toMultiGraph hg).dartPair dart).1 = vertex := by
    apply Fin.ext
    calc
      ((g.toMultiGraph hg).dartPair dart).1.val =
          host g (eraseDart dart) :=
        (eraseDart_host g hg dart).symm
      _ = host g rawDart := rfl
      _ = vertex.val := hhostRaw
  have hrowRotation :=
    caiFuSignedNandLREdgeRow_evenRotation_val
      g hg vertex dart hvertex
  rw [hscope] at hrowRotation
  have hindex : 2 * site <
      (binaryLRComputedIncidenceMap g hg).dartCount := by
    rw [binaryLRComputedIncidenceMap_dartCount]
    omega
  have hdart :
      (⟨2 * site, hindex⟩ :
        Fin (binaryLRComputedIncidenceMap g hg).dartCount) =
      binaryLRComputedEvenDart g hg dart := by
    apply Fin.ext
    rw [binaryLRComputedEvenDart_val]
    simpa only [binaryLRScopeIndexEquiv_val] using
      congrArg (2 * ·) hscope.symm
  have htable :
      (markerMapNumericTables
        (binaryLRComputedIncidenceMap g hg)).1[2 * site]? =
      some (((binaryLRComputedIncidenceMap g hg).rotation
        (⟨2 * site, hindex⟩ :
          Fin (binaryLRComputedIncidenceMap g hg).dartCount)).val) := by
    have hfour : 2 * site < 4 * g.edges.length := by
      simpa only [binaryLRComputedIncidenceMap_dartCount] using hindex
    simp [markerMapNumericTables, hfour]
  rw [hdart, hrowRotation] at htable
  exact htable

/-- An old binary port not chosen by any unary has the same printed
cyclic successor as in the original binary LR row. -/
theorem caiFuSignedNandCandidateRow_unselectedBinary
    (g : MixedCode) (hg : g.Valid 1 1)
    (vertex : Fin g.vertices) (site : ℕ)
    (hmem : site ∈
      (caiFuSignedNandLREdgeRows g)[vertex.val]'(by
        rw [caiFuSignedNandLREdgeRows_length]
        exact vertex.isLt))
    (hunselected : ∀ index : Fin g.unaries.length,
      caiFuSignedNandUnaryLeafSite g hg index ≠ some site) :
    ((caiFuSignedNandPlanarCandidateRows g)[vertex.val]'(by
      rw [caiFuSignedNandPlanarCandidateRows_length]
      exact vertex.isLt)).formPerm site =
    ((caiFuSignedNandLREdgeRows g)[vertex.val]'(by
      rw [caiFuSignedNandLREdgeRows_length]
      exact vertex.isLt)).formPerm site := by
  let binary := (caiFuSignedNandLREdgeRows g)[vertex.val]'(by
    rw [caiFuSignedNandLREdgeRows_length]
    exact vertex.isLt)
  let unary := (caiFuSignedNandUnaryRowsProgram.run g)[vertex.val]'(by
    rw [caiFuSignedNandUnaryRowsProgram_length]
    exact vertex.isLt)
  rw [caiFuSignedNandPlanarCandidateRows_get]
  change (binary ++ unary).formPerm site = binary.formPerm site
  by_cases hempty : unary = []
  · simp [hempty]
  have hnotlast : binary.getLast? ≠ some site := by
    intro hlast
    obtain ⟨index, hsite⟩ :=
      caiFuSignedNandBinaryLast_isSelected
        g hg vertex site hlast hempty
    exact hunselected index hsite
  exact formPerm_append_of_not_last
    binary unary
      (caiFuSignedNandLREdgeRows_nodup g hg vertex)
      (by
        simpa only [binary, unary,
          caiFuSignedNandPlanarCandidateRows_get] using
          caiFuSignedNandPlanarCandidateRows_nodup
            g hg vertex)
      site hmem hnotlast

/-- The literal printed RawCode and the certified physical leaf
schedule have the same even rotation at every unselected binary port. -/
theorem caiFuSignedNandCandidateMap_unselectedBinary_eq_schedule
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (vertex : Fin input.val.vertices) (site : ℕ)
    (hmem : site ∈
      (caiFuSignedNandLREdgeRows input.val)[vertex.val]'(by
        rw [caiFuSignedNandLREdgeRows_length]
        exact vertex.isLt))
    (hunselected : ∀ index : Fin input.val.unaries.length,
      caiFuSignedNandUnaryLeafSite
        input.val input.property.1 index ≠ some site) :
    (markerMapNumericTables
      (caiFuSignedNandCandidateMap input)).1[2 * site]? =
    (markerMapNumericTables
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length
          (binaryLRComputedIncidenceMap
            input.val input.property.1))).1[2 * site]? := by
  have htarget :=
    caiFuSignedNandCandidateMap_binary_formPerm
      palette input vertex site hmem
  have hsource :=
    caiFuSignedNandBinaryBase_formPerm
      input.val input.property.1 vertex site hmem
  rw [caiFuSignedNandCandidateRow_unselectedBinary
    input.val input.property.1 vertex site hmem hunselected]
    at htarget
  have hsmall := caiFuSignedNandLREdgeRows_id_lt
    input.val input.property.1 vertex site hmem
  let edge : Fin (2 * input.val.edges.length) :=
    ⟨site, hsmall⟩
  have hphysical := caiFuSignedNandBinarySchedule_oldUnselected
    input edge hunselected
  exact htarget.trans (hsource.symm.trans hphysical.symm)

/-- Every unselected binary edge ID is covered by the preceding
vertex-specific result; the host is recovered from its actual typed
LR dart, so loops and repeated graph edges remain distinct. -/
theorem caiFuSignedNandCandidateMap_oldUnselected_eq_schedule
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (edge : Fin (2 * input.val.edges.length))
    (hunselected : ∀ index : Fin input.val.unaries.length,
      caiFuSignedNandUnaryLeafSite
        input.val input.property.1 index ≠ some edge.val) :
    (markerMapNumericTables
      (caiFuSignedNandCandidateMap input)).1[2 * edge.val]? =
    (markerMapNumericTables
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length
          (binaryLRComputedIncidenceMap
            input.val input.property.1))).1[2 * edge.val]? := by
  let g := input.val
  let hg := input.property.1
  obtain ⟨rawDart, hedge, hscopeRaw⟩ :=
    caiFuSignedNand_binaryID_dart g edge.val edge.isLt
  let dart : PlanarHom.MultiGraph.Medial.Dart
      (Fin g.edges.length) :=
    (⟨rawDart.1, hedge⟩, rawDart.2)
  let vertex : Fin g.vertices :=
    ((g.toMultiGraph hg).dartPair dart).1
  have hhost : host g rawDart = vertex.val := by
    have h := eraseDart_host g hg dart
    simpa only [dart, vertex, eraseDart] using h
  have hrawMem : rawDart ∈
      directRow g (decideAligned g).2 vertex.val :=
    (mem_directRow g hg (decideAligned g).2
      vertex.isLt rawDart).mpr ⟨hedge, hhost⟩
  have hmem : edge.val ∈
      (caiFuSignedNandLREdgeRows g)[vertex.val]'(by
        rw [caiFuSignedNandLREdgeRows_length]
        exact vertex.isLt) := by
    simp only [caiFuSignedNandLREdgeRows,
      List.getElem_map, List.getElem_range]
    exact List.mem_map.mpr
      ⟨rawDart, hrawMem, hscopeRaw⟩
  exact caiFuSignedNandCandidateMap_unselectedBinary_eq_schedule
    palette input vertex edge.val hmem hunselected

end SymPlGH.Bridge
