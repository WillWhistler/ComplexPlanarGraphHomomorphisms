module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPublicCubicPerfectMatching
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandTypedPlanarProgram
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordRawRoundtrip
public import SymPlGH.Bridge.MatchingAutomaticUnitReferenceMask

/-!
# Physical matching code for the public cubic source

The paid CSP incidence writer uses a dummy geometry label
on each row.  In the unary-free cubic case those rows are exactly a
fixed arity-three exact-one vertex and a fixed arity-two unit edge.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.Matching
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity
open PlanarHom.PlanarityLRDirect
open PlanarHom.PlanarityRotationCode
open SymPlGH.GHStatement
open scoped Classical

/-- The physical matching raw code of a public cubic source. -/
noncomputable def caiFuXZZMatchingRawCode
    (input : CaiFuXZZCubicBipartitePlaneSource) : RawCode :=
  caiFuSignedNandCandidateRawCode caiFuGWNandDegree34Palette
    input.toGraphCubic.val

private theorem caiFuXZZMatchingRawCode_leftLabel
    (input : CaiFuXZZCubicBipartitePlaneSource)
    (row : Row (caiFuXZZMatchingRawCode input).edgeCount)
    (hrow : row ∈ (caiFuXZZMatchingRawCode input).left) :
    row.label = 0 := by
  exact (caiFuSignedNandTypedPlanarSource
    caiFuGWNandDegree34Palette input.toGraphCubic.val).leftLabels_zero
      (caiFuSignedNandTwoStatePresentation caiFuGWNandDegree34Palette)
      caiFuNandUnaryLanguage row hrow

private theorem caiFuXZZMatchingRawCode_rightLabel
    (input : CaiFuXZZCubicBipartitePlaneSource)
    (row : Row (caiFuXZZMatchingRawCode input).edgeCount)
    (hrow : row ∈ (caiFuXZZMatchingRawCode input).right) :
    row.label = 0 := by
  exact (caiFuSignedNandTypedPlanarSource
    caiFuGWNandDegree34Palette input.toGraphCubic.val).rightLabels_zero
      (caiFuSignedNandTwoStatePresentation caiFuGWNandDegree34Palette)
      caiFuNandUnaryLanguage row hrow

private theorem caiFuXZZMatchingRawCode_leftArity
    (input : CaiFuXZZCubicBipartitePlaneSource)
    (row : Row (caiFuXZZMatchingRawCode input).edgeCount)
    (hrow : row ∈ (caiFuXZZMatchingRawCode input).left) :
    row.ports.length = 3 := by
  obtain ⟨v, hv⟩ := caiFuSignedNandCubic_physicalRow_length_eq_incident
    input.toGraphCubic.val input.toGraphCubic.property.1 hrow
  exact hv.trans (input.toGraphCubic.property.2 v)

/-- Every right row of the matching raw code has two ports. -/
theorem caiFuXZZMatchingRawCode_rightArity
    (input : CaiFuXZZCubicBipartitePlaneSource)
    (row : Row (caiFuXZZMatchingRawCode input).edgeCount)
    (hrow : row ∈ (caiFuXZZMatchingRawCode input).right) :
    row.ports.length = 2 := by
  let signed := input.toGraphCubic.val
  let raw := caiFuXZZMatchingRawCode input
  have hu : signed.val.unaries = [] := input.toGraphCubic.property.1
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hrow
  have hlen : raw.right.length = signed.val.edges.length := by
    change (caiFuSignedNandCandidateRawCode
      caiFuGWNandDegree34Palette signed).right.length = _
    rw [caiFuSignedNandCandidateRawCode_rightLength]
    simp [hu]
  let index : Fin signed.val.edges.length := ⟨i, by
    rw [← hlen]
    exact hi⟩
  have hports := caiFuSignedNandCandidateRawCode_binaryRightRow
    caiFuGWNandDegree34Palette signed index
  change (raw.right.map (fun row => row.ports.map Fin.val))[i]? =
    some [2 * i, 2 * i + 1] at hports
  simp only [List.getElem?_map] at hports
  rw [List.getElem?_eq_getElem hi] at hports
  have hget : (raw.right[i]'hi).ports.map Fin.val =
      [2 * i, 2 * i + 1] := by
    simpa [raw, signed, index] using
      Option.some.inj hports
  have hlength := congrArg List.length hget
  simp only [List.length_map, List.length_cons,
    List.length_nil] at hlength
  exact heq ▸ hlength

/-- The paid incidence code is a valid matching-palette code over the
same row and edge occurrences. -/
theorem caiFuXZZMatchingRawCode_wellFormed
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    (caiFuXZZMatchingRawCode input).WellFormed
      (palette [3] [(1 : ℚ)]) := by
  let signed := input.toGraphCubic.val
  let raw := caiFuXZZMatchingRawCode input
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro row hrow
    have hlab := caiFuXZZMatchingRawCode_leftLabel input row hrow
    have hlen := caiFuXZZMatchingRawCode_leftArity input row hrow
    refine ⟨by simp [palette, hlab], ?_⟩
    simpa [palette, oneHotSignature, hlab] using hlen
  · intro row hrow
    have hlab := caiFuXZZMatchingRawCode_rightLabel input row hrow
    have hlen := caiFuXZZMatchingRawCode_rightArity input row hrow
    refine ⟨by simp [palette, hlab], ?_⟩
    simpa [palette, weightedEdgeSignature, hlab] using hlen
  · intro edge
    exact caiFuSignedNandCandidateRawCode_leftIncidence
      caiFuGWNandDegree34Palette signed edge
  · intro edge
    exact caiFuSignedNandCandidateRawCode_rightIncidence
      caiFuGWNandDegree34Palette signed edge

/-- The matching code of a cubic bipartite plane source has one left row per source vertex. -/
theorem caiFuXZZMatchingRawCode_leftLength
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    (caiFuXZZMatchingRawCode input).left.length =
      input.val.val.vertices := by
  have h := congrArg List.length
    (caiFuSignedNandCandidateRawCode_leftRows
      caiFuGWNandDegree34Palette input.toGraphCubic.val)
  simp only [List.length_map,
    caiFuSignedNandPlanarCandidateRows_length] at h
  change (caiFuXZZMatchingRawCode input).left.length =
    input.val.val.toPlanarHomMixedCode.vertices at h
  simpa [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode] using h

/-- The matching raw code has one right row per edge of the input graph. -/
theorem caiFuXZZMatchingRawCode_rightLength
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    (caiFuXZZMatchingRawCode input).right.length =
      input.val.val.edges.length := by
  have hu := input.toGraphCubic.property.1
  have h := caiFuSignedNandCandidateRawCode_rightLength
    caiFuGWNandDegree34Palette input.toGraphCubic.val
  change (caiFuXZZMatchingRawCode input).right.length =
    input.val.val.toPlanarHomMixedCode.edges.length +
      input.val.val.toPlanarHomMixedCode.unaries.length at h
  simpa [hu, PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode] using h

/-- Right row `e` is the original edge occurrence `e` with its two
ordered scope ports `2e,2e+1`; parallel edges retain separate rows. -/
theorem caiFuXZZMatchingRawCode_rightPortRow
    (input : CaiFuXZZCubicBipartitePlaneSource)
    (e : Fin input.val.val.edges.length) :
    ((caiFuXZZMatchingRawCode input).right.map
      (fun row => row.ports.map Fin.val))[e.val]? =
        some [2 * e.val, 2 * e.val + 1] := by
  let signed := input.toGraphCubic.val
  let index : Fin signed.val.edges.length := ⟨e.val, by
    change e.val < input.val.val.toPlanarHomMixedCode.edges.length
    simpa only [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode,
      List.length_map] using e.isLt⟩
  have h := caiFuSignedNandCandidateRawCode_binaryRightRow
    caiFuGWNandDegree34Palette signed index
  exact h

/-- Typed readout of the original edge row's first physical port. -/
theorem caiFuXZZMatchingRawCode_firstPort_val
    (input : CaiFuXZZCubicBipartitePlaneSource)
    (edge : Fin input.val.val.edges.length) :
    let raw := caiFuXZZMatchingRawCode input
    let row : Fin raw.right.length :=
      ⟨edge.val, by rw [caiFuXZZMatchingRawCode_rightLength]; exact edge.isLt⟩
    ((raw.right.get row).ports.get
      ⟨0, by rw [caiFuXZZMatchingRawCode_rightArity input
        (raw.right.get row) (List.get_mem _ _)]; decide⟩).val =
      2 * edge.val := by
  dsimp
  have h := caiFuXZZMatchingRawCode_rightPortRow input edge
  have hrow :
      ((caiFuXZZMatchingRawCode input).right.get
        ⟨edge.val, by rw [caiFuXZZMatchingRawCode_rightLength]; exact edge.isLt⟩).ports.map
          Fin.val = [2 * edge.val, 2 * edge.val + 1] := by
    simp only [List.getElem?_map] at h
    rw [List.getElem?_eq_getElem (by
      rw [caiFuXZZMatchingRawCode_rightLength]
      exact edge.isLt)] at h
    exact Option.some.inj h
  have hget := congrArg (fun xs : List ℕ => xs[0]?) hrow
  simp only [List.getElem?_map] at hget
  rw [List.getElem?_eq_getElem (by
    rw [caiFuXZZMatchingRawCode_rightArity input
      ((caiFuXZZMatchingRawCode input).right.get
        ⟨edge.val, by rw [caiFuXZZMatchingRawCode_rightLength]; exact edge.isLt⟩)
      (List.get_mem _ _)]; decide)] at hget
  exact Option.some.inj (by simpa using hget)

/-- Typed readout of the original edge row's second physical port. -/
theorem caiFuXZZMatchingRawCode_secondPort_val
    (input : CaiFuXZZCubicBipartitePlaneSource)
    (edge : Fin input.val.val.edges.length) :
    let raw := caiFuXZZMatchingRawCode input
    let row : Fin raw.right.length :=
      ⟨edge.val, by rw [caiFuXZZMatchingRawCode_rightLength]; exact edge.isLt⟩
    ((raw.right.get row).ports.get
      ⟨1, by rw [caiFuXZZMatchingRawCode_rightArity input
        (raw.right.get row) (List.get_mem _ _)]; decide⟩).val =
      2 * edge.val + 1 := by
  dsimp
  have h := caiFuXZZMatchingRawCode_rightPortRow input edge
  have hrow :
      ((caiFuXZZMatchingRawCode input).right.get
        ⟨edge.val, by rw [caiFuXZZMatchingRawCode_rightLength]; exact edge.isLt⟩).ports.map
          Fin.val = [2 * edge.val, 2 * edge.val + 1] := by
    simp only [List.getElem?_map] at h
    rw [List.getElem?_eq_getElem (by
      rw [caiFuXZZMatchingRawCode_rightLength]
      exact edge.isLt)] at h
    exact Option.some.inj h
  have hget := congrArg (fun xs : List ℕ => xs[1]?) hrow
  simp only [List.getElem?_map] at hget
  rw [List.getElem?_eq_getElem (by
    rw [caiFuXZZMatchingRawCode_rightArity input
      ((caiFuXZZMatchingRawCode input).right.get
        ⟨edge.val, by rw [caiFuXZZMatchingRawCode_rightLength]; exact edge.isLt⟩)
      (List.get_mem _ _)]; decide)] at hget
  exact Option.some.inj (by simpa using hget)

/-- The matching raw code is plane. -/
theorem caiFuXZZMatchingRawCode_isPlane
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    (caiFuXZZMatchingRawCode input).IsPlane :=
  caiFuSignedNandCandidateRawCode_isPlane
    caiFuGWNandDegree34Palette input.toGraphCubic.val

/-- The presentation of the matching code. -/
noncomputable def caiFuXZZMatchingPresentation :
    SymPlGH.Statement.Presentation 2 :=
  caiFuSignedNandTwoStatePresentation (palette [3] [(1 : ℚ)])

/-- The matching code as a valid even weighted code. -/
noncomputable def caiFuXZZMatchingWeightedCode
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    ValidEvenMatchingWeightedCode caiFuXZZMatchingPresentation [3] := by
  let m := Classical.choose (caiFuXZZCubicBipartitePlaneSource_evenVertices input)
  have hm := Classical.choose_spec (caiFuXZZCubicBipartitePlaneSource_evenVertices input)
  exact ⟨(caiFuXZZMatchingRawCode input, [(1 : ℚ)]),
    caiFuXZZMatchingRawCode_wellFormed input,
    ⟨m, (caiFuXZZMatchingRawCode_leftLength input).trans hm⟩⟩

/-- The weighted matching code of a cubic bipartite plane source is its matching raw code with the
    single weight `1`. -/
@[simp] theorem caiFuXZZMatchingWeightedCode_val
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    (caiFuXZZMatchingWeightedCode input).val =
      (caiFuXZZMatchingRawCode input, [(1 : ℚ)]) := rfl

noncomputable abbrev CubicSignedBits :=
  SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding
    (MixedCode.PlanarValid 1 1)

/-- The original public source pays for the complete matching RawCode.
No source graph is replaced by a simplified graph. -/
noncomputable def caiFuXZZMatchingRawCodeProgram :
    Program CaiFuXZZCubicBipartitePlaneSource RawCode
      caiFuXZZCubicBipartitePlaneSourceBitEncoding rawCodeBitEncoding := by
  let erase : Program CaiFuGWNandGraphCubicSource
      CaiFuSignedNandPlanarSource
      caiFuGWNandGraphCubicSourceBitEncoding CubicSignedBits :=
    Program.eraseSubtype CubicSignedBits
      (fun input : CaiFuSignedNandPlanarSource =>
        input.val.unaries = [] ∧
          ∀ vertex : Fin input.val.vertices,
            (incidentRow input.val vertex.val).length = 3)
  exact (caiFuSignedNandCandidateRawCodeProgram
    caiFuGWNandDegree34Palette).comp
      (erase.comp caiFuXZZPublicToGraphCubicProgram)

/-- The matching raw code program computes the matching raw code. -/
@[simp] theorem caiFuXZZMatchingRawCodeProgram_run
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    caiFuXZZMatchingRawCodeProgram.run input =
      caiFuXZZMatchingRawCode input := by
  change caiFuSignedNandCandidateRawCode caiFuGWNandDegree34Palette
      (caiFuXZZPublicToGraphCubicProgram.run input).val =
    caiFuSignedNandCandidateRawCode caiFuGWNandDegree34Palette
      input.toGraphCubic.val
  rw [caiFuXZZPublicToGraphCubicProgram_run]

/-- Append the fixed unit edge weight, then erase the matching and
even-order certificates. The composed standard TM2 prints the same
physical incidence word as the cubic source compiler. -/
noncomputable def caiFuXZZMatchingWeightedCodeProgram :
    Program CaiFuXZZCubicBipartitePlaneSource
      (ValidEvenMatchingWeightedCode caiFuXZZMatchingPresentation [3])
      caiFuXZZCubicBipartitePlaneSourceBitEncoding
      (validEvenMatchingWeightedCodeEncoding
        caiFuXZZMatchingPresentation [3]) := by
  let raw := caiFuXZZMatchingRawCodeProgram
  let weights := constant caiFuXZZCubicBipartitePlaneSourceBitEncoding
    (listBitEncoding caiFuXZZMatchingPresentation.bitEncoding)
    [(1 : ℚ)]
  exact (raw.fanout weights).certifyOutput (by
    intro input
    rw [Program.fanout_run, caiFuXZZMatchingRawCodeProgram_run,
      constant_run]
    exact (caiFuXZZMatchingWeightedCode input).property)

/-- The matching weighted code program computes the matching weighted code. -/
@[simp] theorem caiFuXZZMatchingWeightedCodeProgram_run
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    caiFuXZZMatchingWeightedCodeProgram.run input =
      caiFuXZZMatchingWeightedCode input := by
  apply Subtype.ext
  simp [caiFuXZZMatchingWeightedCodeProgram,
    caiFuXZZMatchingWeightedCode_val]
  rfl

/-- The standard TM2 runs the paid planar orientation and unit-weight
Pfaffian self-reduction on the original cubic graph's full incidence
code. It emits one bit per original edge occurrence. -/
noncomputable def caiFuXZZCubicBipartitePerfectMaskProgram :
    Program CaiFuXZZCubicBipartitePlaneSource (List Bool)
      caiFuXZZCubicBipartitePlaneSourceBitEncoding
      (listBitEncoding boolBitEncoding) :=
  (automaticUnitReferenceMaskProgram
    caiFuXZZMatchingPresentation [3]).comp
      caiFuXZZMatchingWeightedCodeProgram

/-- The perfect mask program runs the automatic unit reference mask program on the matching
    weighted code of the source. -/
@[simp] theorem caiFuXZZCubicBipartitePerfectMaskProgram_run
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    caiFuXZZCubicBipartitePerfectMaskProgram.run input =
      (automaticUnitReferenceMaskProgram
        caiFuXZZMatchingPresentation [3]).run
          (caiFuXZZMatchingWeightedCode input) := by
  simp [caiFuXZZCubicBipartitePerfectMaskProgram]

end SymPlGH.Bridge
