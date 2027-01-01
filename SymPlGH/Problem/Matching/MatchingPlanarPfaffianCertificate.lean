module

public import SymPlGH.Problem.Matching.MatchingPlanarPfaffianTheorem
public import SymPlGH.Algorithm.Pfaffian.FiniteElimination

/-!
# Certified evaluation of a planar matching Holant input

An odd-face orientation and one contributing reference matching are
finite certificates for the *exact* sign of the Pfaffian expression.
The orientation can be chosen independently of the matching. These
theorems connect those certificates to the finite-scan elimination
function; they do not claim a polynomial-time machine to find the
certificates or run elimination on encoded field elements.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

noncomputable section

/-- Every odd-face orientation gives the correct Pfaffian sign relative
to any contributing reference matching. In particular, constructing
the orientation does not require choosing a matching first. -/
theorem pfaffian_eq_referenceSign_mul_holant_of_planar
    {K : Type} [Field K] [CharZero K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (hplanar : code.IsPlane)
    (flip : Fin code.right.length → ZMod 2)
    (hfaces : ∀ face : FaceOrbit
      (rowGraphSystem degrees weights code hcode),
      orientedFaceParity (rowGraphSystem degrees weights code hcode)
        flip face = 1)
    (base : Finset (Fin code.right.length))
    (hbase : IsPerfectSelection
      (allMatchingGraphEdges degrees weights code hcode hvertices) base)
    (hbaseWeight :
      (∏ row ∈ base,
        (allMatchingGraphEdges degrees weights code hcode hvertices row).weight) ≠ 0) :
    pfaffian (skewAdjacency
      (reorientEdges
        (allMatchingGraphEdges degrees weights code hcode hvertices)
        (fun row => zmod2FlipBool (flip row)))) =
      ((orientationCharacter (fun row => zmod2FlipBool (flip row)) base *
        matchingSetSign
          (allMatchingGraphEdges degrees weights code hcode hvertices)
          base hbase : ℤ) : K) *
        holant (palette degrees weights) code := by
  let edges := allMatchingGraphEdges degrees weights code hcode hvertices
  let flipBool : Fin code.right.length → Bool :=
    fun row => zmod2FlipBool (flip row)
  have hregions := hasSupportedAlternatingFaceRegions_of_planar
    degrees weights code hcode hvertices hplanar
  have hnegative : HasNegativeSupportedReorientedDirections edges flipBool :=
    hasNegativeSupportedReorientedDirections_of_faceRegions
      (rowGraphSystem degrees weights code hcode) edges
      hregions flip hfaces
  have hsign :=
    pfaffian_reorient_eq_referenceSign_mul_partition_of_negativeSupportedDirections
      edges flipBool hnegative base hbase hbaseWeight
  rw [holant_eq_normalizedMatchingPartition_allEven
    degrees weights code hcode hvertices]
  exact hsign

/-- With the same two certificates, finite pivot elimination returns
the signed Holant value. The sign is explicit and squares to one. -/
theorem finiteEliminationValue_eq_referenceSign_mul_holant_of_planar
    {K : Type} [Field K] [CharZero K] [DecidableEq K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (hplanar : code.IsPlane)
    (flip : Fin code.right.length → ZMod 2)
    (hfaces : ∀ face : FaceOrbit
      (rowGraphSystem degrees weights code hcode),
      orientedFaceParity (rowGraphSystem degrees weights code hcode)
        flip face = 1)
    (base : Finset (Fin code.right.length))
    (hbase : IsPerfectSelection
      (allMatchingGraphEdges degrees weights code hcode hvertices) base)
    (hbaseWeight :
      (∏ row ∈ base,
        (allMatchingGraphEdges degrees weights code hcode hvertices row).weight) ≠ 0) :
    finiteEliminationValue m (skewAdjacency
      (reorientEdges
        (allMatchingGraphEdges degrees weights code hcode hvertices)
        (fun row => zmod2FlipBool (flip row)))) =
      ((orientationCharacter (fun row => zmod2FlipBool (flip row)) base *
        matchingSetSign
          (allMatchingGraphEdges degrees weights code hcode hvertices)
          base hbase : ℤ) : K) *
        holant (palette degrees weights) code := by
  rw [finiteEliminationValue_eq_pfaffian m _
    (skewAdjacency_skew _)]
  exact pfaffian_eq_referenceSign_mul_holant_of_planar
    degrees weights code hcode hvertices hplanar
    flip hfaces base hbase hbaseWeight

/-- If no perfect matching has nonzero weight, every reorientation and
its finite elimination value are zero. -/
theorem finiteEliminationValue_eq_zero_of_no_contributingMatching
    {K : Type} [Field K] [CharZero K] [DecidableEq K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (flip : Fin code.right.length → Bool)
    (hnone : ∀ selected : Finset (Fin code.right.length),
      IsPerfectSelection
        (allMatchingGraphEdges degrees weights code hcode hvertices)
        selected →
      (∏ row ∈ selected,
        (allMatchingGraphEdges degrees weights code hcode hvertices row).weight) = 0) :
    finiteEliminationValue m (skewAdjacency
      (reorientEdges
        (allMatchingGraphEdges degrees weights code hcode hvertices)
        flip)) = 0 ∧
      holant (palette degrees weights) code = 0 := by
  let edges := allMatchingGraphEdges degrees weights code hcode hvertices
  obtain ⟨hpfaffian, hpartition⟩ :=
    pfaffian_reorient_eq_zero_of_no_supported_selection edges flip hnone
  constructor
  · rw [finiteEliminationValue_eq_pfaffian m _
      (skewAdjacency_skew _)]
    exact hpfaffian
  · rw [holant_eq_normalizedMatchingPartition_allEven
      degrees weights code hcode hvertices]
    exact hpartition

/-- If the finite face-parity equations have no solution, there is no
contributing matching. Thus the exact Holant value and every finite
Pfaffian elimination value vanish. This is the zero branch of a
face-parity solver, with no planarity assumption. -/
theorem finiteEliminationValue_eq_zero_of_no_oddFaceOrientation
    {K : Type} [Field K] [CharZero K] [DecidableEq K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (flip : Fin code.right.length → Bool)
    (hnoFace : ¬∃ faceFlip : Fin code.right.length → ZMod 2,
      ∀ face : FaceOrbit (rowGraphSystem degrees weights code hcode),
        orientedFaceParity (rowGraphSystem degrees weights code hcode)
          faceFlip face = 1) :
    finiteEliminationValue m (skewAdjacency
      (reorientEdges
        (allMatchingGraphEdges degrees weights code hcode hvertices)
        flip)) = 0 ∧
      holant (palette degrees weights) code = 0 := by
  apply finiteEliminationValue_eq_zero_of_no_contributingMatching
    degrees weights code hcode hvertices flip
  intro selected hperfect
  by_contra hweight
  exact hnoFace
    (supportedPerfectSelection_exists_oddFaceOrientation_allComponents
      degrees weights code hcode hvertices selected hperfect hweight)

end
end SymPlGH.Problem.Matching
