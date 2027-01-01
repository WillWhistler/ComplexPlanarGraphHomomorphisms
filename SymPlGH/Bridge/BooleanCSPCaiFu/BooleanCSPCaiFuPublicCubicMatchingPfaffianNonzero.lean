module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPublicCubicMatchingSelection
public import SymPlGH.Bridge.MatchingAutomaticUnitReferenceMask

/-!
# Nonzero unit Pfaffian for the public cubic source

All nonloop matching edge rows have weight one. Loop placeholders have
weight zero. Hall's physical selected matching contributes one, so the
unsigned matching value is positive and automatic orientation cannot
produce a zero Pfaffian.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

private theorem caiFuXZZMatchingRawCode_graphWeight_nonneg
    (input : CaiFuXZZCubicBipartitePlaneSource)
    {m : ℕ}
    (hvertices : (caiFuXZZMatchingRawCode input).left.length = 2 * m)
    (row : Fin (caiFuXZZMatchingRawCode input).right.length) :
    0 ≤ (allMatchingGraphEdges [3] [(1 : ℚ)]
      (caiFuXZZMatchingRawCode input)
      (caiFuXZZMatchingRawCode_wellFormed input) hvertices row).weight := by
  let raw := caiFuXZZMatchingRawCode input
  by_cases hzero : m = 0
  · have hlength : raw.left.length = 0 := by
      change raw.left.length = 2 * m at hvertices
      omega
    let impossible : Fin 0 := finCongr hlength
      (endpointVertex [3] [(1 : ℚ)] raw
        (caiFuXZZMatchingRawCode_wellFormed input) row 0)
    exact impossible.elim0
  · by_cases hnonloop : endpointVertex [3] [(1 : ℚ)] raw
        (caiFuXZZMatchingRawCode_wellFormed input) row 0 ≠
      endpointVertex [3] [(1 : ℚ)] raw
        (caiFuXZZMatchingRawCode_wellFormed input) row 1
    · rw [caiFuXZZMatchingRawCode_nonloopWeight_one
        input hvertices row hnonloop]
      exact zero_le_one
    · have hloop := of_not_not hnonloop
      have hweightZero :
          (allMatchingGraphEdges [3] [(1 : ℚ)] raw
            (caiFuXZZMatchingRawCode_wellFormed input)
            hvertices row).weight = 0 := by
        simp only [allMatchingGraphEdges, dite_eq_right hzero]
        exact weightedGraphEdgesWithLoopZeros_weight_of_loop
          [3] [(1 : ℚ)] raw
          (caiFuXZZMatchingRawCode_wellFormed input)
          hvertices (by omega) row hloop
      rw [hweightZero]

/-- The physical unit-weight one-hot Holant value is strictly positive.
The empty public graph contributes the empty matching with value one. -/
theorem caiFuXZZMatchingRawCode_unitHolant_pos
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    0 < holant (palette [3] [(1 : ℚ)])
      (caiFuXZZMatchingRawCode input) := by
  obtain ⟨m, hvertices, selected, hperfect, hweight⟩ :=
    caiFuXZZMatchingRawCode_existsPerfectSelection input
  rw [holant_eq_normalizedMatchingPartition_allEven
    [3] [(1 : ℚ)] (caiFuXZZMatchingRawCode input)
    (caiFuXZZMatchingRawCode_wellFormed input) hvertices,
    normalizedMatchingPartition_eq_perfectSelections]
  apply Finset.sum_pos'
  · intro matching _
    apply Finset.prod_nonneg
    intro row _
    exact caiFuXZZMatchingRawCode_graphWeight_nonneg
      input hvertices row
  · refine ⟨⟨selected, hperfect⟩, Finset.mem_univ _, ?_⟩
    have hnonneg := Finset.prod_nonneg (fun row _ =>
      caiFuXZZMatchingRawCode_graphWeight_nonneg input hvertices row)
      (s := selected)
    exact lt_of_le_of_ne hnonneg hweight.symm

/-- The automatic orientation and Pfaffian evaluator return a nonzero
number on the public cubic bipartite source. The zero-result branch of
the orientation solver is excluded by the positive unit matching value. -/
theorem caiFuXZZMatchingAutomaticPfaffian_nonzero
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    (automaticMatchingPfaffianProgram
      caiFuXZZMatchingPresentation [3]).run
        (caiFuXZZMatchingWeightedCode input) ≠ 0 := by
  change (automaticMatchingPfaffianProgram
      caiFuXZZMatchingPresentation [3]).run
        (caiFuXZZMatchingWeightedCode input) ≠ (0 : ℚ)
  let weighted := caiFuXZZMatchingWeightedCode input
  let raw := caiFuXZZMatchingRawCode input
  obtain ⟨m, hvertices, selected, hperfect, hweight⟩ :=
    caiFuXZZMatchingRawCode_existsPerfectSelection input
  have hholant : holant (palette [3] [(1 : ℚ)]) raw ≠ 0 :=
    ne_of_gt (caiFuXZZMatchingRawCode_unitHolant_pos input)
  cases hresult : rawCodeMatchingOddFaceOrientationProgram.run raw with
  | none =>
    have hnone : rawCodeMatchingOddFaceOrientationProgram.run
        weighted.val.1 = none := by simpa [weighted] using hresult
    have hz := automaticMatchingPfaffianProgram_eq_zero_of_oddFaces_none
      caiFuXZZMatchingPresentation [3] weighted hvertices hnone
    have hholant' :
        holant (palette [3] weighted.val.2) weighted.val.1 ≠ 0 := by
      change holant (palette [3] [(1 : ℚ)]) raw ≠ 0
      exact hholant
    exact False.elim (hholant' hz.2)
  | some toggles =>
    have hsome : rawCodeMatchingOddFaceOrientationProgram.run
        weighted.val.1 = some toggles := by
      simpa [weighted] using hresult
    have hvalue := automaticMatchingPfaffianProgram_eq_signedHolant
      caiFuXZZMatchingPresentation [3] weighted hvertices
      (caiFuXZZMatchingRawCode_isPlane input) toggles hsome
      selected hperfect hweight
    let edges := allMatchingGraphEdges [3] [(1 : ℚ)] raw
      (caiFuXZZMatchingRawCode_wellFormed input) hvertices
    let flip : Fin raw.right.length → Bool := fun row =>
      zmod2FlipBool (matchingFlipOfBits raw toggles row)
    let sign : ℤ :=
      orientationCharacter flip selected *
        matchingSetSign edges selected hperfect
    have hsignSq : sign * sign = 1 :=
      relativeSign_sq_one edges selected hperfect flip
    have hsignNe : (sign : ℚ) ≠ 0 := by
      intro hzero
      have hsignSqQ : (sign : ℚ) * (sign : ℚ) = 1 := by
        exact_mod_cast hsignSq
      rw [hzero] at hsignSqQ
      norm_num at hsignSqQ
    have hvalue' :
        (automaticMatchingPfaffianProgram
          caiFuXZZMatchingPresentation [3]).run weighted =
            (sign : ℚ) * holant (palette [3] [(1 : ℚ)]) raw := by
      convert hvalue using 1 <;> rfl
    have hproduct : (sign : ℚ) *
        holant (palette [3] [(1 : ℚ)]) raw ≠ 0 :=
      mul_ne_zero hsignNe hholant
    rw [hvalue']
    exact hproduct

/-- Unitizing the already-unit public matching palette does not change
the exact automatic Pfaffian request or its computed value. -/
theorem caiFuXZZMatchingUnitRequest_nonzero
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    (validEvenMatchingPfaffianProgram caiFuXZZMatchingPresentation [3]).run
      (unitWeightMatchingRequest caiFuXZZMatchingPresentation [3]
        (automaticMatchingRequest caiFuXZZMatchingPresentation [3]
          (caiFuXZZMatchingWeightedCode input))) ≠ 0 := by
  have hrequest :
      unitWeightMatchingRequest caiFuXZZMatchingPresentation [3]
        (automaticMatchingRequest caiFuXZZMatchingPresentation [3]
          (caiFuXZZMatchingWeightedCode input)) =
      automaticMatchingRequest caiFuXZZMatchingPresentation [3]
        (caiFuXZZMatchingWeightedCode input) := by
    apply Subtype.ext
    simp only [unitWeightMatchingRequest_val,
      automaticMatchingRequest_val, caiFuXZZMatchingWeightedCode_val]
    rfl
  rw [hrequest]
  exact caiFuXZZMatchingAutomaticPfaffian_nonzero input

/-- The paid mask is a perfect matching selection in the exact physical
unit-weight edge-row graph, with one Boolean bit per source occurrence. -/
theorem caiFuXZZCubicBipartitePerfectMaskProgram_perfectSelection
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    ∃ (m : ℕ)
      (hvertices : (caiFuXZZMatchingRawCode input).left.length = 2 * m),
      IsPerfectSelection
        (allMatchingGraphEdges [3] [(1 : ℚ)]
          (caiFuXZZMatchingRawCode input)
          (caiFuXZZMatchingRawCode_wellFormed input) hvertices)
        (bitKeepFinset
          (caiFuXZZCubicBipartitePerfectMaskProgram.run input)) := by
  obtain ⟨m, hm⟩ := caiFuXZZCubicBipartitePlaneSource_evenVertices input
  let hvertices : (caiFuXZZMatchingRawCode input).left.length = 2 * m :=
    (caiFuXZZMatchingRawCode_leftLength input).trans hm
  refine ⟨m, hvertices, ?_⟩
  have h := automaticUnitReferenceMaskProgram_perfect_of_nonzero
    caiFuXZZMatchingPresentation [3]
    (caiFuXZZMatchingWeightedCode input) hvertices
    (caiFuXZZMatchingUnitRequest_nonzero input)
  rw [caiFuXZZCubicBipartitePerfectMaskProgram_run]
  convert h using 1 <;> rfl

end SymPlGH.Bridge
