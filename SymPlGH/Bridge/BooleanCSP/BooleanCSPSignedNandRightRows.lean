module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandBinaryBasePairing
public import SymPlGH.Bridge.RawCodeRightMajorNormalization
public import Mathlib.Tactic
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityPhysicalSelectedPorts
/-!
# Ordered right rows of the signed-NAND incidence code

The numeric CSP stores binary constraints before unary constraints.
Its public right-major RawCode therefore has the exact ordered rows
`[2e,2e+1]` for each original edge and `[2|E|+j]` for each unary.
These literal rows identify every odd-dart successor needed in the
remaining unary-schedule rotation comparison.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP
open PlanarHom.Complexity
open SymPlGH.GHStatement

private theorem splitLengths_range'_rowMajor
    (lengths : List ℕ) (start : ℕ) :
    lengths.splitLengths (List.range' start lengths.sum) =
      lengths.mapIdx (fun index count =>
        List.range' (start + (lengths.take index).sum) count) := by
  induction lengths generalizing start with
  | nil => simp
  | cons count counts ih =>
      simp only [List.sum_cons, List.splitLengths_cons]
      rw [List.take_range'_of_length_ge
        (by omega : count ≤ count + counts.sum)]
      rw [List.drop_range']
      simp only [Nat.mul_one, Nat.add_comm start count,
        Nat.add_sub_cancel_left]
      simp [List.mapIdx_cons, ih, List.take_succ_cons,
        add_assoc, add_left_comm]

private alias splitLengths_range_rowMajor := SymPlGH.Bridge.rightEquality_splitLengths_range_rowMajor

/-- The constraints of the binary-unary raw code have scope lengths two for edges followed by one
    for unaries. -/
theorem cai_fu_signed_nand_right_lengths
    (g : MixedCode) :
    (mixedToBinaryUnaryRaw g).constraints.map
      (fun item => item.scope.length) =
      List.replicate g.edges.length 2 ++
        List.replicate g.unaries.length 1 := by
  simp only [mixedToBinaryUnaryRaw, List.map_append,
    List.map_map, Function.comp_def]
  change (g.edges.map fun _ => 2) ++
    (g.unaries.map fun _ => 1) = _
  simp

/-- Right-major physical scope rows, with edge IDs as ordinary
natural numbers and no palette labels. -/
def caiFuSignedNandRightPortRows (g : MixedCode) :
    List (List ℕ) :=
  ((mixedToBinaryUnaryRaw g).constraints.map
    (fun item => item.scope.length)).splitLengths
      (List.range (mixedToBinaryUnaryRaw g).scopeEntryCount)

/-- The right port rows number the ports consecutively, two per edge followed by one per unary. -/
theorem caiFuSignedNandRightPortRows_rowMajor
    (g : MixedCode) :
    caiFuSignedNandRightPortRows g =
      (List.replicate g.edges.length 2 ++
        List.replicate g.unaries.length 1).mapIdx
          (fun index count =>
            List.range'
              ((List.replicate g.edges.length 2 ++
                List.replicate g.unaries.length 1).take index).sum
              count) := by
  unfold caiFuSignedNandRightPortRows
  simp only [RawInstance.scopeEntryCount]
  rw [cai_fu_signed_nand_right_lengths]
  exact splitLengths_range_rowMajor _

/-- The ordered right row of graph edge occurrence `i` contains
exactly its two separate flattened CSP scope IDs. -/
theorem caiFuSignedNandRightPortRows_binary
    (g : MixedCode) (index : Fin g.edges.length) :
    (caiFuSignedNandRightPortRows g)[index.val]? =
      some [2 * index.val, 2 * index.val + 1] := by
  rw [caiFuSignedNandRightPortRows_rowMajor]
  let lengths := List.replicate g.edges.length 2 ++
    List.replicate g.unaries.length 1
  have hindex : index.val < lengths.length := by
    simp [lengths]
    omega
  change (lengths.mapIdx (fun position count =>
    List.range' (lengths.take position).sum count))[index.val]? = _
  have hmap : index.val <
      (lengths.mapIdx (fun position count =>
        List.range' (lengths.take position).sum count)).length := by
    simpa using hindex
  rw [List.getElem?_eq_getElem hmap, List.getElem_mapIdx]
  have htake : lengths.take index.val =
      List.replicate index.val 2 := by
    dsimp [lengths]
    rw [List.take_append_of_le_length
      (by simp [index.isLt.le])]
    simp [List.take_replicate]
  have hvalue : lengths[index.val] = 2 := by
    dsimp [lengths]
    have hrep : index.val <
        (List.replicate g.edges.length 2).length := by
      simp [index.isLt]
    rw [List.getElem_append_left hrep]
    simp
  rw [htake, hvalue]
  simp [List.sum_replicate, List.range'_eq_map_range,
    List.range_succ, Nat.mul_comm]

/-- Unary occurrence `j` becomes a distinct singleton right vertex
at public incidence edge `2*|E|+j`. -/
theorem caiFuSignedNandRightPortRows_unary
    (g : MixedCode) (index : Fin g.unaries.length) :
    (caiFuSignedNandRightPortRows g)[
      g.edges.length + index.val]? =
        some [2 * g.edges.length + index.val] := by
  rw [caiFuSignedNandRightPortRows_rowMajor]
  let lengths := List.replicate g.edges.length 2 ++
    List.replicate g.unaries.length 1
  have hindex : g.edges.length + index.val < lengths.length := by
    simp [lengths]
  change (lengths.mapIdx (fun position count =>
    List.range' (lengths.take position).sum count))[
      g.edges.length + index.val]? = _
  have hmap : g.edges.length + index.val <
      (lengths.mapIdx (fun position count =>
        List.range' (lengths.take position).sum count)).length := by
    simpa using hindex
  rw [List.getElem?_eq_getElem hmap, List.getElem_mapIdx]
  have htake : lengths.take (g.edges.length + index.val) =
      List.replicate g.edges.length 2 ++
        List.replicate index.val 1 := by
    have hcore := List.take_length_add_append
      (l₁ := List.replicate g.edges.length 2)
      (l₂ := List.replicate g.unaries.length 1) index.val
    simpa [lengths, List.take_replicate] using hcore
  have hvalue : lengths[g.edges.length + index.val] = 1 := by
    dsimp [lengths]
    rw [List.getElem_append_right (by simp :
      (List.replicate g.edges.length 2).length ≤
        g.edges.length + index.val)]
    simp
  rw [htake, hvalue]
  simp [List.sum_append, List.sum_replicate,
    List.range'_eq_map_range, List.range_succ,
    Nat.mul_comm]

/-- The source-paid public RawCode uses exactly these ordered right
scope rows, with no dependence on the output palette. -/
theorem caiFuSignedNandCandidateRawCode_rightPortRows
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource) :
    (caiFuSignedNandCandidateRawCode palette input).right.map
      (fun row => row.ports.map Fin.val) =
        caiFuSignedNandRightPortRows input.val :=
  caiFuSignedNandCandidateRawCode_rightRows palette input

/-- The right shore has one vertex for every original binary or unary
constraint occurrence, even when two occurrences carry equal labels. -/
theorem caiFuSignedNandCandidateRawCode_rightLength
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource) :
    (caiFuSignedNandCandidateRawCode palette input).right.length =
      input.val.edges.length + input.val.unaries.length := by
  have h := congrArg List.length
    (caiFuSignedNandCandidateRawCode_rightPortRows palette input)
  rw [List.length_map,
    caiFuSignedNandRightPortRows_rowMajor,
    List.length_mapIdx, List.length_append,
    List.length_replicate, List.length_replicate] at h
  exact h

/-- The `index`-th right row of the signed NAND candidate code, for an edge index, has ports `[2 *
    index, 2 * index + 1]`. -/
theorem caiFuSignedNandCandidateRawCode_binaryRightRow
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.edges.length) :
    ((caiFuSignedNandCandidateRawCode palette input).right.map
      (fun row => row.ports.map Fin.val))[index.val]? =
        some [2 * index.val, 2 * index.val + 1] := by
  rw [caiFuSignedNandCandidateRawCode_rightPortRows]
  exact caiFuSignedNandRightPortRows_binary input.val index

/-- The right row of the signed NAND candidate code after the edge rows at unary `index` has the
    single port `2 * (number of edges) + index`. -/
theorem caiFuSignedNandCandidateRawCode_unaryRightRow
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.unaries.length) :
    ((caiFuSignedNandCandidateRawCode palette input).right.map
      (fun row => row.ports.map Fin.val))[
        input.val.edges.length + index.val]? =
        some [2 * input.val.edges.length + index.val] := by
  rw [caiFuSignedNandCandidateRawCode_rightPortRows]
  exact caiFuSignedNandRightPortRows_unary input.val index

/-- The checked physical map is the canonical rotation of the exact
public code printed by the source-paid machine. Different proofs of
unit incidence do not change this map. -/
theorem caiFuSignedNandCandidateMap_eq_canonical
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (hleft : ∀ edge : Fin
      (caiFuSignedNandCandidateRawCode palette input).edgeCount,
      (sidePorts
        (caiFuSignedNandCandidateRawCode palette input).left).count
          edge = 1)
    (hright : ∀ edge : Fin
      (caiFuSignedNandCandidateRawCode palette input).edgeCount,
      (sidePorts
        (caiFuSignedNandCandidateRawCode palette input).right).count
          edge = 1) :
    caiFuSignedNandCandidateMap input =
      toMapCode (caiFuSignedNandCandidateRawCode palette input)
        (canonicalRotation
          (caiFuSignedNandCandidateRawCode palette input)
          hleft hright) := by
  rfl

/-- Every printed physical scope ID has exactly one left occurrence. -/
theorem caiFuSignedNandCandidateRawCode_leftIncidence
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (edge : Fin
      (caiFuSignedNandCandidateRawCode palette input).edgeCount) :
    (sidePorts
      (caiFuSignedNandCandidateRawCode palette input).left).count
        edge = 1 := by
  let code := mixedToBinaryUnaryRaw input.val
  let hwell := mixedToBinaryUnaryRaw_wellFormed
    input.val input.property.1
  let rows := caiFuSignedNandCandidateRowsProgram.run input
  let valid := (physicalRawRotationValidityProgram_eq_true_iff_valid
    caiFuNandUnaryLanguage code hwell rows).mp
      (caiFuSignedNandCandidateRowsProgram_accepted input)
  let numbering := physicalRawVariableRotationNumbering
    caiFuNandUnaryLanguage code hwell rows valid
  change (sidePorts (numbering.rawCode
    (code.denoteWeighted caiFuNandUnaryLanguage hwell)).left).count
      edge = 1
  exact numbering.leftIncidence _ edge

/-- Every printed physical scope ID has exactly one ordered right
occurrence, including loops and repeated unary constraints. -/
theorem caiFuSignedNandCandidateRawCode_rightIncidence
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (edge : Fin
      (caiFuSignedNandCandidateRawCode palette input).edgeCount) :
    (sidePorts
      (caiFuSignedNandCandidateRawCode palette input).right).count
        edge = 1 := by
  let code := mixedToBinaryUnaryRaw input.val
  let hwell := mixedToBinaryUnaryRaw_wellFormed
    input.val input.property.1
  let rows := caiFuSignedNandCandidateRowsProgram.run input
  let valid := (physicalRawRotationValidityProgram_eq_true_iff_valid
    caiFuNandUnaryLanguage code hwell rows).mp
      (caiFuSignedNandCandidateRowsProgram_accepted input)
  let numbering := physicalRawVariableRotationNumbering
    caiFuNandUnaryLanguage code hwell rows valid
  change (sidePorts (numbering.rawCode
    (code.denoteWeighted caiFuNandUnaryLanguage hwell)).right).count
      edge = 1
  exact numbering.rightIncidence _ edge

end SymPlGH.Bridge
