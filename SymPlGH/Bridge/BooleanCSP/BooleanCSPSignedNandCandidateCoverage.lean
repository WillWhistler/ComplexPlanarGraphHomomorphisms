module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandUnaryLRRows
public import Mathlib.Data.List.Basic

/-!
# Complete source occurrence coverage by LR plus unary rows

The binary scope prefix has an explicit inverse to graph darts, so
every binary occurrence appears in the LR row of its actual host.
The remaining positions are unary leaves and occur in the filtered
source-paid rows. These arguments retain both distinct ports of a
loop and all parallel occurrences.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity
open PlanarHom.PlanarityRotationCode
open PlanarHom.PlanarityLRDirect
open PlanarHom.PlanarityLRConstraints
open SymPlGH.GHStatement

/-- There are exactly two source CSP scope positions per mixed edge,
followed by one per named unary occurrence. -/
theorem caiFuSignedNand_scopeOccurrenceRow_length
    (g : MixedCode) :
    (mixedToBinaryUnaryRaw g).scopeOccurrenceRow.length =
      2 * g.edges.length + g.unaries.length := by
  rw [caiFuSignedNand_scopeOccurrenceRow]
  simp only [List.length_append, List.length_map]
  have hpair :
      (g.edges.flatMap (fun edge => [edge.1, edge.2.1])).length =
        2 * g.edges.length := by
    induction g.edges with
    | nil => rfl
    | cons edge rest ih =>
        simp [ih]
        omega
  rw [hpair]

/-- Every binary flattened scope ID is exactly one of the two darts
of a physically present original edge occurrence. -/
theorem caiFuSignedNand_binaryID_dart
    (g : MixedCode) (id : ℕ)
    (hid : id < 2 * g.edges.length) :
    ∃ dart : Dart,
      dart.1 < g.edges.length ∧
        caiFuSignedNandDartScopeID dart = id := by
  let edge := id / 2
  have hedge : edge < g.edges.length := by
    dsimp [edge]
    omega
  by_cases hside : id % 2 = 0
  · refine ⟨(edge, true), hedge, ?_⟩
    simp [caiFuSignedNandDartScopeID]
    dsimp [edge]
    omega
  · have hodd : id % 2 = 1 := by omega
    refine ⟨(edge, false), hedge, ?_⟩
    simp [caiFuSignedNandDartScopeID]
    dsimp [edge]
    omega

/-- Every binary scope position occurs in the computed LR row at
its actual vertex. This includes both ports of a loop. -/
theorem caiFuSignedNand_binaryID_mem_LR
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (id : ℕ) (hid : id < 2 * g.edges.length) :
    ∃ vertex : Fin g.vertices,
      id ∈ (caiFuSignedNandLREdgeRows g)[vertex.val]'(by
        rw [caiFuSignedNandLREdgeRows_length]
        exact vertex.isLt) := by
  obtain ⟨dart, hedge, hdartID⟩ :=
    caiFuSignedNand_binaryID_dart g id hid
  let vertex : Fin g.vertices :=
    ⟨host g dart, host_valid g hg hedge⟩
  refine ⟨vertex, ?_⟩
  simp only [caiFuSignedNandLREdgeRows,
    List.getElem_map, List.getElem_range]
  apply List.mem_map.mpr
  refine ⟨dart, ?_, hdartID⟩
  exact (mem_directRow g hg (decideAligned g).2
    vertex.isLt dart).mpr ⟨hedge, rfl⟩

/-- A well-formed source's flattened scope value is a declared
variable. We use this only for the unary suffix. -/
private theorem caiFuSignedNand_scopeValue_valid
    (g : MixedCode) (hg : g.Valid 1 1)
    (id : ℕ)
    (hid : id < (mixedToBinaryUnaryRaw g).scopeOccurrenceRow.length) :
    (mixedToBinaryUnaryRaw g).scopeOccurrenceRow[id] < g.vertices := by
  let code := mixedToBinaryUnaryRaw g
  have hwell := mixedToBinaryUnaryRaw_wellFormed g hg
  have hmem : code.scopeOccurrenceRow[id] ∈
      code.scopeOccurrenceRow := List.getElem_mem hid
  unfold RawInstance.scopeOccurrenceRow at hmem
  obtain ⟨item, hitem, hscope⟩ := List.mem_flatMap.mp hmem
  have hbound := (hwell.constraintWellFormed item hitem).variables_lt
    code.scopeOccurrenceRow[id] hscope
  simpa [code, mixedToBinaryUnaryRaw] using hbound

/-- Every source scope ID occurs in one of the concrete joined
variable rows. Binary IDs use the LR inverse; unary IDs use the
source-paid grouped filter. -/
theorem caiFuSignedNandPlanarCandidateRows_complete
    (g : MixedCode) (hg : g.Valid 1 1)
    (id : ℕ)
    (hid : id < (mixedToBinaryUnaryRaw g).scopeOccurrenceRow.length) :
    ∃ vertex : Fin g.vertices,
      id ∈ (caiFuSignedNandPlanarCandidateRows g)[vertex.val]'(by
        rw [caiFuSignedNandPlanarCandidateRows_length]
        exact vertex.isLt) := by
  by_cases hbinary : id < 2 * g.edges.length
  · obtain ⟨vertex, hmem⟩ :=
      caiFuSignedNand_binaryID_mem_LR g hg id hbinary
    refine ⟨vertex, ?_⟩
    rw [caiFuSignedNandPlanarCandidateRows_get]
    exact List.mem_append_left _ hmem
  · let vertex : Fin g.vertices :=
      ⟨(mixedToBinaryUnaryRaw g).scopeOccurrenceRow[id],
        caiFuSignedNand_scopeValue_valid g hg id hid⟩
    refine ⟨vertex, ?_⟩
    rw [caiFuSignedNandPlanarCandidateRows_get]
    apply List.mem_append_right
    exact (caiFuSignedNandUnaryRowsProgram_mem g vertex id).mpr
      ⟨by omega, hid, rfl⟩

/-- Across all variable rotations, a source scope ID occurs at most
once. The local LR and unary rows are duplicate free, and an ID cannot
belong to two variables because its source scope has one value. -/
theorem caiFuSignedNandPlanarCandidateRows_flatten_nodup
    (g : MixedCode) (hg : g.Valid 1 1) :
    (caiFuSignedNandPlanarCandidateRows g).flatten.Nodup := by
  apply List.nodup_flatten.mpr
  constructor
  · intro row hrow
    obtain ⟨index, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
    exact caiFuSignedNandPlanarCandidateRows_nodup
      g hg ⟨index, by
        rw [← caiFuSignedNandPlanarCandidateRows_length]
        exact hi⟩
  · rw [List.pairwise_iff_getElem]
    intro first second hfirst hsecond hlt
    apply List.disjoint_left.mpr
    intro id hleft hright
    have hleftScope := caiFuSignedNandPlanarCandidateRows_scopeAt
      g hg ⟨first, by
        rw [← caiFuSignedNandPlanarCandidateRows_length]
        exact hfirst⟩ id hleft
    have hrightScope := caiFuSignedNandPlanarCandidateRows_scopeAt
      g hg ⟨second, by
        rw [← caiFuSignedNandPlanarCandidateRows_length]
        exact hsecond⟩ id hright
    have heq : first = second :=
      Option.some.inj (hleftScope.symm.trans hrightScope)
    omega

/-- The physical nested row scan reads each printed scope ID back
from the original ordered CSP source. -/
theorem caiFuSignedNandPlanarCandidateRows_scan
    (g : MixedCode) (hg : g.Valid 1 1) :
    ∀ triple ∈ nestedFramedPositions
      (caiFuSignedNandPlanarCandidateRows g),
      (mixedToBinaryUnaryRaw g).scopeOccurrenceRow[triple.2.2]? =
        some triple.1 := by
  intro triple hmem
  obtain ⟨inner, houter, hinner⟩ := List.mem_flatten.mp hmem
  obtain ⟨index, hi, rfl⟩ := List.mem_mapIdx.mp houter
  obtain ⟨position, hp, rfl⟩ := List.mem_mapIdx.mp hinner
  exact caiFuSignedNandPlanarCandidateRows_scopeAt
    g hg ⟨index, by
      rw [← caiFuSignedNandPlanarCandidateRows_length]
      exact hi⟩
    _ (List.getElem_mem hp)

private theorem caiFuSignedNand_candidateOccurrenceIds_eq_flatten
    (rows : List (List ℕ)) :
    (nestedFramedPositions rows).map (fun triple => triple.2.2) =
      rows.flatten := by
  rw [nestedFramedPositions, List.map_flatten]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_mapIdx]
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp

/-- The standard source-paid physical rotation checker accepts the
computed LR binary order with every original unary leaf appended.
This is an incidence and coverage result; map planarity is separate. -/
theorem caiFuSignedNandPlanarCandidateRows_accepted
    (g : MixedCode) (hg : g.Valid 1 1) :
    physicalRawRotationValidityProgram.run
      (mixedToBinaryUnaryRaw g,
        caiFuSignedNandPlanarCandidateRows g) = true := by
  apply (physicalRawRotationValidityProgram_eq_true_iff
    (mixedToBinaryUnaryRaw g)
    (caiFuSignedNandPlanarCandidateRows g)).mpr
  refine ⟨caiFuSignedNandPlanarCandidateRows_length g,
    caiFuSignedNandPlanarCandidateRows_scan g hg, ?_⟩
  intro id hid
  rw [caiFuSignedNand_candidateOccurrenceIds_eq_flatten]
  obtain ⟨vertex, hrow⟩ :=
    caiFuSignedNandPlanarCandidateRows_complete g hg id
      (List.mem_range.mp hid)
  have hvertex : vertex.val <
      (caiFuSignedNandPlanarCandidateRows g).length := by
    rw [caiFuSignedNandPlanarCandidateRows_length]
    exact vertex.isLt
  have hflat : id ∈
      (caiFuSignedNandPlanarCandidateRows g).flatten := by
    apply List.mem_flatten.mpr
    exact ⟨(caiFuSignedNandPlanarCandidateRows g)[vertex.val]'hvertex,
      List.getElem_mem hvertex, hrow⟩
  have hcount := List.count_eq_one_of_mem
    (caiFuSignedNandPlanarCandidateRows_flatten_nodup g hg)
    hflat
  simpa [List.count_eq_length_filter, beq_eq_decide,
    eq_comm] using hcount

end SymPlGH.Bridge
