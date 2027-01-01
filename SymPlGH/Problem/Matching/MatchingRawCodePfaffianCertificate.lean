module

public import SymPlGH.Problem.Matching.MatchingBoolIncidenceBridge
public import SymPlGH.Problem.Matching.MatchingPlanarPfaffianCertificate

/-!
# RawCode Boolean face solver in the planar Pfaffian certificate

The certified RawCode producer prints the dense numeric incidence system
for odd-face orientation. A Boolean solution supplies the reorientation
used in the exact signed Pfaffian identity. If the Boolean system has no
solution, every reoriented Pfaffian and the Holant value are zero.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

noncomputable section

/-- A solved dense Boolean incidence system orients every proof-side
face orbit oddly. -/
theorem matchingNumericIncidenceSolution_oddFaces
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (toggles : List Bool)
    (hsolution : NumericIncidenceSolution
      (rawCodeMatchingDenseOddFaceTargetsProgram.run code)
      (rawCodeMatchingFaceEndpointPairsProgram.run code)
      toggles) :
    ∀ face : FaceOrbit
        (rowGraphSystem degrees weights code hcode),
      orientedFaceParity
        (rowGraphSystem degrees weights code hcode)
        (matchingFlipOfBits code toggles) face = 1 := by
  have hinc := matchingNumericIncidenceSolution_sound
    degrees weights code hcode toggles hsolution
  have hnumeric :=
    (numericFaceIncidence_eq_target_iff_odd
      degrees weights code hcode
        (matchingFlipOfBits code toggles)).mp hinc
  intro face
  let numeric :=
    (matchingNumericFaceEquiv degrees weights code hcode).symm
      face
  have hface := hnumeric numeric
  rw [numericOrientedFaceParity_bridge] at hface
  simpa [numeric] using hface

/-- A successful standard Boolean incidence solve supplies the exact
finite Pfaffian certificate for a planar matching RawCode. -/
theorem finiteEliminationValue_eq_holant_of_boolOddFaces
    {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {m : ℕ}
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (hplanar : code.IsPlane)
    (toggles : List Bool)
    (hresult : solveNumericIncidenceParity
      (rawCodeMatchingDenseOddFaceTargetsProgram.run code)
      (rawCodeMatchingFaceEndpointPairsProgram.run code) =
        some toggles)
    (base : Finset (Fin code.right.length))
    (hbase : IsPerfectSelection
      (allMatchingGraphEdges degrees weights code hcode
        hvertices) base)
    (hbaseWeight :
      (∏ row ∈ base,
        (allMatchingGraphEdges degrees weights code hcode
          hvertices row).weight) ≠ 0) :
    finiteEliminationValue m (skewAdjacency
      (reorientEdges
        (allMatchingGraphEdges degrees weights code hcode
          hvertices)
        (fun row => zmod2FlipBool
          (matchingFlipOfBits code toggles row)))) =
      ((orientationCharacter
          (fun row => zmod2FlipBool
            (matchingFlipOfBits code toggles row)) base *
        matchingSetSign
          (allMatchingGraphEdges degrees weights code hcode
            hvertices)
          base hbase : ℤ) : K) *
        holant (palette degrees weights) code := by
  exact finiteEliminationValue_eq_referenceSign_mul_holant_of_planar
    degrees weights code hcode hvertices hplanar
      (matchingFlipOfBits code toggles)
      (matchingNumericIncidenceSolution_oddFaces
        degrees weights code hcode toggles
          (solveNumericIncidenceParity_sound _ _ _ hresult))
      base hbase hbaseWeight

/-- If the dense Boolean incidence solver returns `none`, every
reoriented finite Pfaffian and the Holant value vanish. -/
theorem finiteEliminationValue_eq_zero_of_boolOddFaces_none
    {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {m : ℕ}
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (hnone : solveNumericIncidenceParity
      (rawCodeMatchingDenseOddFaceTargetsProgram.run code)
      (rawCodeMatchingFaceEndpointPairsProgram.run code) = none)
    (flip : Fin code.right.length → Bool) :
    finiteEliminationValue m (skewAdjacency
      (reorientEdges
        (allMatchingGraphEdges degrees weights code hcode
          hvertices) flip)) = 0 ∧
      holant (palette degrees weights) code = 0 := by
  apply finiteEliminationValue_eq_zero_of_no_oddFaceOrientation
    degrees weights code hcode hvertices flip
  intro ⟨faceFlip, hodd⟩
  apply (solveMatchingNumericIncidence_none_no_orientation
    degrees weights code hcode hnone)
  refine ⟨faceFlip, ?_⟩
  apply (numericFaceIncidence_eq_target_iff_odd
    degrees weights code hcode faceFlip).mpr
  intro face
  rw [numericOrientedFaceParity_bridge]
  exact hodd _

end
end SymPlGH.Problem.Matching
