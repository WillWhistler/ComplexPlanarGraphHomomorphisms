module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandRightRows
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordNewRight
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerRightRotation

/-!
# Right-dart rotation of the signed-NAND incidence printer

Each original binary right vertex exchanges its two ordered scope
ports. Each original unary right vertex is a singleton. These exact
successors are compared against the certified binary LR base and
the even-site marker schedule.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.TM2ThreadedListFold
open PlanarHom.Complexity
open PlanarHom.PlanarityLRRealization
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.RadialPotts.Assembly
open SymPlGH.Medial

private theorem cai_fu_signed_nand_binary_right_ports
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.edges.length) :
    let raw := caiFuSignedNandCandidateRawCode palette input
    let row : Fin raw.right.length := ⟨index.val, by
      rw [caiFuSignedNandCandidateRawCode_rightLength]
      omega⟩
    ((raw.right.get row).ports.map Fin.val) =
      [2 * index.val, 2 * index.val + 1] := by
  dsimp
  let raw := caiFuSignedNandCandidateRawCode palette input
  have hrow := caiFuSignedNandCandidateRawCode_binaryRightRow
    palette input index
  have hbound : index.val <
      (raw.right.map (fun row => row.ports.map Fin.val)).length := by
    rw [List.length_map,
      caiFuSignedNandCandidateRawCode_rightLength]
    omega
  rw [List.getElem?_eq_getElem hbound] at hrow
  simpa only [List.getElem_map] using Option.some.inj hrow

private theorem cai_fu_signed_nand_binary_right_first
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.edges.length) :
    ∃ row : Fin
        (caiFuSignedNandCandidateRawCode palette input).right.length,
      ∃ port : Fin
        ((caiFuSignedNandCandidateRawCode palette input).right.get row).ports.length,
        row.val = index.val ∧ port.val = 0 ∧
        (((caiFuSignedNandCandidateRawCode palette input).right.get row).ports.get
          port).val = 2 * index.val ∧
        (((caiFuSignedNandCandidateRawCode palette input).right.get row).nextPort
          port).val = 2 * index.val + 1 := by
  let raw := caiFuSignedNandCandidateRawCode palette input
  let row : Fin raw.right.length := ⟨index.val, by
    rw [caiFuSignedNandCandidateRawCode_rightLength]
    omega⟩
  have hrow := cai_fu_signed_nand_binary_right_ports palette input index
  have hlen : (raw.right.get row).ports.length = 2 := by
    have h := congrArg List.length hrow
    simpa using h
  let port : Fin (raw.right.get row).ports.length :=
    ⟨0, by omega⟩
  have hfirst : ((raw.right.get row).ports.get port).val =
      2 * index.val := by
    have h := congrArg (fun values : List ℕ => values[0]?) hrow
    have hget : ((raw.right.get row).ports.map Fin.val)[0]? =
        some ((raw.right.get row).ports.get port).val := by
      simp only [List.getElem?_map,
        List.getElem?_eq_getElem (show 0 <
          (raw.right.get row).ports.length by omega)]
      rfl
    rw [hget] at h
    exact Option.some.inj h
  have hsecond :
      ((raw.right.get row).ports.get
        (⟨1, by omega⟩ :
          Fin (raw.right.get row).ports.length)).val =
        2 * index.val + 1 := by
    have h := congrArg (fun values : List ℕ => values[1]?) hrow
    have hget : ((raw.right.get row).ports.map Fin.val)[1]? =
        some ((raw.right.get row).ports.get
          (⟨1, by omega⟩ :
            Fin (raw.right.get row).ports.length)).val := by
      simp only [List.getElem?_map,
        List.getElem?_eq_getElem (show 1 <
          (raw.right.get row).ports.length by omega)]
      rfl
    rw [hget] at h
    exact Option.some.inj h
  refine ⟨row, port, rfl, rfl, hfirst, ?_⟩
  have hmod : (port.val + 1) %
      (raw.right.get row).ports.length = 1 := by
    change 1 % (raw.right.get row).ports.length = 1
    rw [hlen]
  change ((raw.right.get row).ports.get
    ⟨(port.val + 1) % (raw.right.get row).ports.length,
      by omega⟩).val = _
  simpa only [hmod] using hsecond

private theorem cai_fu_signed_nand_binary_right_second
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.edges.length) :
    ∃ row : Fin
        (caiFuSignedNandCandidateRawCode palette input).right.length,
      ∃ port : Fin
        ((caiFuSignedNandCandidateRawCode palette input).right.get row).ports.length,
        row.val = index.val ∧ port.val = 1 ∧
        (((caiFuSignedNandCandidateRawCode palette input).right.get row).ports.get
          port).val = 2 * index.val + 1 ∧
        (((caiFuSignedNandCandidateRawCode palette input).right.get row).nextPort
          port).val = 2 * index.val := by
  let raw := caiFuSignedNandCandidateRawCode palette input
  let row : Fin raw.right.length := ⟨index.val, by
    rw [caiFuSignedNandCandidateRawCode_rightLength]
    omega⟩
  have hrow := cai_fu_signed_nand_binary_right_ports palette input index
  have hlen : (raw.right.get row).ports.length = 2 := by
    have h := congrArg List.length hrow
    simpa using h
  let port : Fin (raw.right.get row).ports.length :=
    ⟨1, by omega⟩
  have hfirst :
      ((raw.right.get row).ports.get
        (⟨0, by omega⟩ :
          Fin (raw.right.get row).ports.length)).val =
        2 * index.val := by
    have h := congrArg (fun values : List ℕ => values[0]?) hrow
    have hget : ((raw.right.get row).ports.map Fin.val)[0]? =
        some ((raw.right.get row).ports.get
          (⟨0, by omega⟩ :
            Fin (raw.right.get row).ports.length)).val := by
      simp only [List.getElem?_map,
        List.getElem?_eq_getElem (show 0 <
          (raw.right.get row).ports.length by omega)]
      rfl
    rw [hget] at h
    exact Option.some.inj h
  have hsecond : ((raw.right.get row).ports.get port).val =
      2 * index.val + 1 := by
    have h := congrArg (fun values : List ℕ => values[1]?) hrow
    have hget : ((raw.right.get row).ports.map Fin.val)[1]? =
        some ((raw.right.get row).ports.get port).val := by
      simp only [List.getElem?_map,
        List.getElem?_eq_getElem (show 1 <
          (raw.right.get row).ports.length by omega)]
      rfl
    rw [hget] at h
    exact Option.some.inj h
  refine ⟨row, port, rfl, rfl, hsecond, ?_⟩
  have hmod : (port.val + 1) %
      (raw.right.get row).ports.length = 0 := by
    change 2 % (raw.right.get row).ports.length = 0
    rw [hlen]
  change ((raw.right.get row).ports.get
    ⟨(port.val + 1) % (raw.right.get row).ports.length,
      by omega⟩).val = _
  simpa only [hmod] using hfirst

/-- The first right dart of each original binary constraint turns to
the second ordered scope port in the public printed map. -/
theorem caiFuSignedNandCandidateMap_oddBinaryFirst
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.edges.length) :
    (markerMapNumericTables
      (caiFuSignedNandCandidateMap input)).1[
        2 * (2 * index.val) + 1]? =
      some (2 * (2 * index.val + 1) + 1) := by
  let raw := caiFuSignedNandCandidateRawCode palette input
  let hleft : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.left).count edge = 1 :=
    caiFuSignedNandCandidateRawCode_leftIncidence palette input
  let hright : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.right).count edge = 1 :=
    caiFuSignedNandCandidateRawCode_rightIncidence palette input
  obtain ⟨row, port, _, _, hcurrent, hnext⟩ :=
    cai_fu_signed_nand_binary_right_first palette input index
  have hrotation := markerMapNumericTables_toMapCode_right_port
    raw (canonicalRotation raw hleft hright)
    (canonicalRotation_matches raw hleft hright) row port
  rw [hcurrent, hnext] at hrotation
  rw [caiFuSignedNandCandidateMap_eq_canonical
    palette input hleft hright]
  exact hrotation

/-- The second right dart wraps to the first ordered scope port. -/
theorem caiFuSignedNandCandidateMap_oddBinarySecond
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.edges.length) :
    (markerMapNumericTables
      (caiFuSignedNandCandidateMap input)).1[
        2 * (2 * index.val + 1) + 1]? =
      some (2 * (2 * index.val) + 1) := by
  let raw := caiFuSignedNandCandidateRawCode palette input
  let hleft : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.left).count edge = 1 :=
    caiFuSignedNandCandidateRawCode_leftIncidence palette input
  let hright : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.right).count edge = 1 :=
    caiFuSignedNandCandidateRawCode_rightIncidence palette input
  obtain ⟨row, port, _, _, hcurrent, hnext⟩ :=
    cai_fu_signed_nand_binary_right_second palette input index
  have hrotation := markerMapNumericTables_toMapCode_right_port
    raw (canonicalRotation raw hleft hright)
    (canonicalRotation_matches raw hleft hright) row port
  rw [hcurrent, hnext] at hrotation
  rw [caiFuSignedNandCandidateMap_eq_canonical
    palette input hleft hright]
  exact hrotation

private theorem cai_fu_signed_nand_unary_right_port
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.unaries.length) :
    ∃ row : Fin
        (caiFuSignedNandCandidateRawCode palette input).right.length,
      ∃ port : Fin
        ((caiFuSignedNandCandidateRawCode palette input).right.get row).ports.length,
        row.val = input.val.edges.length + index.val ∧
        (((caiFuSignedNandCandidateRawCode palette input).right.get row).ports.get
          port).val = 2 * input.val.edges.length + index.val ∧
        (((caiFuSignedNandCandidateRawCode palette input).right.get row).nextPort
          port).val = 2 * input.val.edges.length + index.val := by
  let raw := caiFuSignedNandCandidateRawCode palette input
  let row : Fin raw.right.length :=
    ⟨input.val.edges.length + index.val, by
      rw [caiFuSignedNandCandidateRawCode_rightLength]
      omega⟩
  have hright := caiFuSignedNandCandidateRawCode_unaryRightRow
    palette input index
  have hbound : input.val.edges.length + index.val <
      (raw.right.map (fun row => row.ports.map Fin.val)).length := by
    rw [List.length_map,
      caiFuSignedNandCandidateRawCode_rightLength]
    omega
  rw [List.getElem?_eq_getElem hbound] at hright
  have hrow : (raw.right.get row).ports.map Fin.val =
      [2 * input.val.edges.length + index.val] := by
    simpa [row] using Option.some.inj hright
  have hlen : (raw.right.get row).ports.length = 1 := by
    have h := congrArg List.length hrow
    simpa using h
  let port : Fin (raw.right.get row).ports.length :=
    ⟨0, by omega⟩
  have hcurrent : ((raw.right.get row).ports.get port).val =
      2 * input.val.edges.length + index.val := by
    have h := congrArg (fun values : List ℕ => values[0]?) hrow
    have hget : ((raw.right.get row).ports.map Fin.val)[0]? =
        some ((raw.right.get row).ports.get port).val := by
      simp only [List.getElem?_map,
        List.getElem?_eq_getElem (show 0 <
          (raw.right.get row).ports.length by omega)]
      rfl
    rw [hget] at h
    exact Option.some.inj h
  refine ⟨row, port, rfl, hcurrent, ?_⟩
  have hmod : (port.val + 1) %
      (raw.right.get row).ports.length = 0 := by
    change 1 % (raw.right.get row).ports.length = 0
    rw [hlen]
  change ((raw.right.get row).ports.get
    ⟨(port.val + 1) % (raw.right.get row).ports.length,
      by omega⟩).val = _
  simpa only [hmod] using hcurrent

/-- Each unary constraint's right dart is a singleton rotation orbit,
including at an otherwise isolated source variable. -/
theorem caiFuSignedNandCandidateMap_oddUnary
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.unaries.length) :
    (markerMapNumericTables
      (caiFuSignedNandCandidateMap input)).1[
        2 * (2 * input.val.edges.length + index.val) + 1]? =
      some (2 * (2 * input.val.edges.length + index.val) + 1) := by
  let raw := caiFuSignedNandCandidateRawCode palette input
  let hleft : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.left).count edge = 1 :=
    caiFuSignedNandCandidateRawCode_leftIncidence palette input
  let hright : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.right).count edge = 1 :=
    caiFuSignedNandCandidateRawCode_rightIncidence palette input
  obtain ⟨row, port, _, hcurrent, hnext⟩ :=
    cai_fu_signed_nand_unary_right_port palette input index
  have hrotation := markerMapNumericTables_toMapCode_right_port
    raw (canonicalRotation raw hleft hright)
    (canonicalRotation_matches raw hleft hright) row port
  rw [hcurrent, hnext] at hrotation
  rw [caiFuSignedNandCandidateMap_eq_canonical
    palette input hleft hright]
  exact hrotation

theorem cai_fu_signed_nand_unary_controls_even
    (g : MixedCode) (hg : g.Valid 1 1) :
    MarkerControlsEven
      (List.ofFn fun index : Fin g.unaries.length =>
        match caiFuSignedNandUnaryLeafSite g hg index with
        | none => (false, 0)
        | some site => (true, 2 * site)) := by
  intro control hcontrol
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hcontrol
  cases hsite : caiFuSignedNandUnaryLeafSite g hg index with
  | none =>
      left
      simp
  | some site =>
      right
      exact ⟨site, by simp⟩

/-- The physically built marker map fixes every new unary right dart,
whether the unary is attached to an old port or starts an isolated
component. -/
theorem caiFuSignedNandBinarySchedule_oddUnary
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.unaries.length) :
    (markerMapNumericTables
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length
          (binaryLRComputedIncidenceMap
            input.val input.property.1))).1[
              2 * (2 * input.val.edges.length + index.val) + 1]? =
      some (2 * (2 * input.val.edges.length + index.val) + 1) := by
  let g := input.val
  let base := binaryLRComputedIncidenceMap g input.property.1
  let controls := List.ofFn fun j : Fin g.unaries.length =>
    match caiFuSignedNandUnaryLeafSite g input.property.1 j with
    | none => (false, 0)
    | some site => (true, 2 * site)
  have hbase : (markerMapNumericTables base).1.length =
      2 * (2 * g.edges.length) := by
    simp [markerMapNumericTables, base,
      binaryLRComputedIncidenceMap_dartCount]
    omega
  have hnew := markerLeafNumericFold_newRightAt
    (markerMapNumericTables base) (2 * g.edges.length)
    hbase controls
    (cai_fu_signed_nand_unary_controls_even g input.property.1)
    index.val (by simpa [controls, g] using index.isLt)
  have hfold := caiFuSignedNandUnaryLeafSchedule_numericFold
    g input.property.1 base
    (binaryLRComputedIncidenceMap_dartCount
      g input.property.1)
    (binaryLRComputedIncidenceMap_isPlanar g input.property)
  have hread := congrArg
    (fun tables : List ℕ × List ℕ =>
      tables.1[2 * (2 * g.edges.length + index.val) + 1]?)
    hfold
  exact hread.symm.trans hnew

/-- In the binary LR subdivision base, the first right scope dart
turns to the second scope dart of the same original edge. -/
theorem caiFuSignedNandBinaryBase_oddFirst
    (g : MixedCode) (hg : g.Valid 1 1)
    (index : Fin g.edges.length) :
    (markerMapNumericTables
      (binaryLRComputedIncidenceMap g hg)).1[
        2 * (2 * index.val) + 1]? =
      some (2 * (2 * index.val + 1) + 1) := by
  let base := binaryLRComputedIncidenceMap g hg
  let dart : PlanarHom.MultiGraph.Medial.Dart
      (Fin g.edges.length) := (index, true)
  have hrotation := binaryLRComputedIncidenceMap_oddRotation
    g hg dart
  have hnext :
      (binaryLRComputedOddDart g hg
        (reversePerm (Fin g.edges.length) dart)).val =
          2 * (2 * index.val + 1) + 1 := by
    simpa [dart, reversePerm] using
      (binaryLRComputedOddDart_val g hg
        (reversePerm (Fin g.edges.length) dart))
  have hvalue := congrArg Fin.val hrotation
  rw [hnext] at hvalue
  have hcurrent : (binaryLRComputedOddDart g hg dart).val =
      2 * (2 * index.val) + 1 := by
    simpa [dart] using binaryLRComputedOddDart_val g hg dart
  have hbound : 2 * (2 * index.val) + 1 < base.dartCount := by
    rw [binaryLRComputedIncidenceMap_dartCount]
    omega
  have hentry :
      (markerMapNumericTables base).1[
        2 * (2 * index.val) + 1]? =
      some ((base.rotation
        ⟨2 * (2 * index.val) + 1, hbound⟩).val) := by
    simp [markerMapNumericTables, hbound]
  rw [hentry]
  have hdart :
      (⟨2 * (2 * index.val) + 1, hbound⟩ :
        Fin base.dartCount) =
      binaryLRComputedOddDart g hg dart :=
    Fin.ext hcurrent.symm
  rw [hdart]
  exact congrArg some hvalue

/-- The second right scope dart of a binary constraint wraps to its
first dart in the computed planar base. -/
theorem caiFuSignedNandBinaryBase_oddSecond
    (g : MixedCode) (hg : g.Valid 1 1)
    (index : Fin g.edges.length) :
    (markerMapNumericTables
      (binaryLRComputedIncidenceMap g hg)).1[
        2 * (2 * index.val + 1) + 1]? =
      some (2 * (2 * index.val) + 1) := by
  let base := binaryLRComputedIncidenceMap g hg
  let dart : PlanarHom.MultiGraph.Medial.Dart
      (Fin g.edges.length) := (index, false)
  have hrotation := binaryLRComputedIncidenceMap_oddRotation
    g hg dart
  have hnext :
      (binaryLRComputedOddDart g hg
        (reversePerm (Fin g.edges.length) dart)).val =
          2 * (2 * index.val) + 1 := by
    simpa [dart, reversePerm] using
      (binaryLRComputedOddDart_val g hg
        (reversePerm (Fin g.edges.length) dart))
  have hvalue := congrArg Fin.val hrotation
  rw [hnext] at hvalue
  have hcurrent : (binaryLRComputedOddDart g hg dart).val =
      2 * (2 * index.val + 1) + 1 := by
    simpa [dart] using binaryLRComputedOddDart_val g hg dart
  have hbound : 2 * (2 * index.val + 1) + 1 < base.dartCount := by
    rw [binaryLRComputedIncidenceMap_dartCount]
    omega
  have hentry :
      (markerMapNumericTables base).1[
        2 * (2 * index.val + 1) + 1]? =
      some ((base.rotation
        ⟨2 * (2 * index.val + 1) + 1, hbound⟩).val) := by
    simp [markerMapNumericTables, hbound]
  rw [hentry]
  have hdart :
      (⟨2 * (2 * index.val + 1) + 1, hbound⟩ :
        Fin base.dartCount) =
      binaryLRComputedOddDart g hg dart :=
    Fin.ext hcurrent.symm
  rw [hdart]
  exact congrArg some hvalue

/-- Every old binary right dart keeps its exact base successor through
all even-site unary insertions. -/
theorem caiFuSignedNandBinarySchedule_oldOdd
    (input : CaiFuSignedNandPlanarSource)
    (edge : Fin (2 * input.val.edges.length)) :
    (markerMapNumericTables
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length
          (binaryLRComputedIncidenceMap
            input.val input.property.1))).1[
              2 * edge.val + 1]? =
    (markerMapNumericTables
      (binaryLRComputedIncidenceMap
        input.val input.property.1)).1[
          2 * edge.val + 1]? := by
  let g := input.val
  let base := binaryLRComputedIncidenceMap g input.property.1
  let controls := List.ofFn fun j : Fin g.unaries.length =>
    match caiFuSignedNandUnaryLeafSite g input.property.1 j with
    | none => (false, 0)
    | some site => (true, 2 * site)
  have hindex : 2 * edge.val + 1 <
      (markerMapNumericTables base).1.length := by
    have hsmall : edge.val < 2 * g.edges.length := by
      simpa [g] using edge.isLt
    simp [markerMapNumericTables, base,
      binaryLRComputedIncidenceMap_dartCount]
    omega
  have hold := markerLeafNumericFold_oldRight
    (markerMapNumericTables base) controls
    (cai_fu_signed_nand_unary_controls_even g input.property.1)
    edge.val hindex
  have hfold := caiFuSignedNandUnaryLeafSchedule_numericFold
    g input.property.1 base
    (binaryLRComputedIncidenceMap_dartCount
      g input.property.1)
    (binaryLRComputedIncidenceMap_isPlanar g input.property)
  have hread := congrArg
    (fun tables : List ℕ × List ℕ =>
      tables.1[2 * edge.val + 1]?) hfold
  exact hread.symm.trans hold

/-- The first old binary right dart has the same successor in the
printed target and in the planar unary schedule. -/
theorem caiFuSignedNandCandidateMap_oddBinaryFirst_eq_schedule
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.edges.length) :
    (markerMapNumericTables
      (caiFuSignedNandCandidateMap input)).1[
        2 * (2 * index.val) + 1]? =
    (markerMapNumericTables
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length
          (binaryLRComputedIncidenceMap
            input.val input.property.1))).1[
              2 * (2 * index.val) + 1]? := by
  let edge : Fin (2 * input.val.edges.length) :=
    ⟨2 * index.val, by omega⟩
  have hschedule := caiFuSignedNandBinarySchedule_oldOdd
    input edge
  have hbase := caiFuSignedNandBinaryBase_oddFirst
    input.val input.property.1 index
  have htarget := caiFuSignedNandCandidateMap_oddBinaryFirst
    palette input index
  exact htarget.trans (hbase.symm.trans hschedule.symm)

/-- The rotation of the candidate map at the odd dart of a binary second port follows the schedule. -/
theorem caiFuSignedNandCandidateMap_oddBinarySecond_eq_schedule
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.edges.length) :
    (markerMapNumericTables
      (caiFuSignedNandCandidateMap input)).1[
        2 * (2 * index.val + 1) + 1]? =
    (markerMapNumericTables
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length
          (binaryLRComputedIncidenceMap
            input.val input.property.1))).1[
              2 * (2 * index.val + 1) + 1]? := by
  let edge : Fin (2 * input.val.edges.length) :=
    ⟨2 * index.val + 1, by omega⟩
  have hschedule := caiFuSignedNandBinarySchedule_oldOdd
    input edge
  have hbase := caiFuSignedNandBinaryBase_oddSecond
    input.val input.property.1 index
  have htarget := caiFuSignedNandCandidateMap_oddBinarySecond
    palette input index
  exact htarget.trans (hbase.symm.trans hschedule.symm)

/-- The rotation of the candidate map at the odd dart of a unary port follows the schedule. -/
theorem caiFuSignedNandCandidateMap_oddUnary_eq_schedule
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.unaries.length) :
    (markerMapNumericTables
      (caiFuSignedNandCandidateMap input)).1[
        2 * (2 * input.val.edges.length + index.val) + 1]? =
    (markerMapNumericTables
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length
          (binaryLRComputedIncidenceMap
            input.val input.property.1))).1[
              2 * (2 * input.val.edges.length + index.val) + 1]? := by
  exact (caiFuSignedNandCandidateMap_oddUnary
    palette input index).trans
      (caiFuSignedNandBinarySchedule_oddUnary input index).symm

/-- Every odd dart of the complete printed code has the same
successor as the planar binary LR map followed by all physical unary
insertions. This includes loops, repeated constraint labels, and
isolated first unary leaves. -/
theorem caiFuSignedNandCandidateMap_oddRotation_eq_binarySchedule
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (edge : Fin
      (2 * input.val.edges.length + input.val.unaries.length)) :
    (markerMapNumericTables
      (caiFuSignedNandCandidateMap input)).1[
        2 * edge.val + 1]? =
    (markerMapNumericTables
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length
          (binaryLRComputedIncidenceMap
            input.val input.property.1))).1[
              2 * edge.val + 1]? := by
  let binaryCount := 2 * input.val.edges.length
  by_cases hbinary : edge.val < binaryCount
  · let i := edge.val / 2
    have hi : i < input.val.edges.length := by
      dsimp [i, binaryCount] at *
      omega
    by_cases hfirst : edge.val % 2 = 0
    · have hscope : edge.val = 2 * i := by
        dsimp [i]
        omega
      simpa only [hscope] using
        caiFuSignedNandCandidateMap_oddBinaryFirst_eq_schedule
          palette input ⟨i, hi⟩
    · have hscope : edge.val = 2 * i + 1 := by
        dsimp [i]
        omega
      simpa only [hscope] using
        caiFuSignedNandCandidateMap_oddBinarySecond_eq_schedule
          palette input ⟨i, hi⟩
  · let j := edge.val - binaryCount
    have hj : j < input.val.unaries.length := by
      dsimp [j, binaryCount] at *
      omega
    have hscope : edge.val = binaryCount + j := by
      dsimp [j]
      omega
    simpa only [hscope, binaryCount] using
      caiFuSignedNandCandidateMap_oddUnary_eq_schedule
        palette input ⟨j, hj⟩

end SymPlGH.Bridge
