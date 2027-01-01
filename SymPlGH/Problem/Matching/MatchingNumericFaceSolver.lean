module

public import SymPlGH.Problem.Matching.MatchingNumericFaceBridge
public import SymPlGH.Algorithm.Pfaffian.FiniteGraphComponentPathSolver
public import SymPlGH.Algorithm.Pfaffian.OddFaceOrientation

/-!
# Numeric odd-face orientation solver for matching graphs

The graph map has a numbered dart table. Each face is represented by
its least dart number, so the generic finite incidence solver can run
on a computable finite subtype instead of the proof-side face quotient.
This module proves that the numeric face counts agree with the
`rowGraphSystem` counts used by the signed Pfaffian theorem.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open scoped BigOperators

variable {K : Type} [CommSemiring K]
variable (degrees : List ℕ) (weights : List K) (code : RawCode)
variable (hcode : code.WellFormed (palette degrees weights))

/-- Initial parity count at a numeric face. -/
def numericBaseFaceParity
    (face : NumericFace (graphMap degrees weights code hcode)) :
    ZMod 2 :=
  ∑ row : Fin code.right.length,
    if matchingNumericFaceSource degrees weights code hcode row =
        face then 1 else 0

/-- Face parity after flipping the indicated row directions. -/
def numericOrientedFaceParity
    (flip : Fin code.right.length → ZMod 2)
    (face : NumericFace (graphMap degrees weights code hcode)) :
    ZMod 2 :=
  ∑ row : Fin code.right.length, (
    (if matchingNumericFaceSource degrees weights code hcode row =
        face then 1 + flip row else 0) +
    (if matchingNumericFaceTarget degrees weights code hcode row =
        face then flip row else 0))

/-- Required incidence parity for an odd numeric face. -/
def numericOddFaceTarget
    (face : NumericFace (graphMap degrees weights code hcode)) :
    ZMod 2 :=
  1 + numericBaseFaceParity degrees weights code hcode face

open scoped Classical in
/-- Numeric and quotient oriented face counts agree. -/
theorem numericOrientedFaceParity_bridge
    (flip : Fin code.right.length → ZMod 2)
    (face : NumericFace (graphMap degrees weights code hcode)) :
    numericOrientedFaceParity degrees weights code hcode flip face =
      orientedFaceParity
        (rowGraphSystem degrees weights code hcode)
        flip
        (matchingNumericFaceEquiv degrees weights code hcode face) := by
  unfold numericOrientedFaceParity orientedFaceParity
  apply Finset.sum_congr rfl
  intro row _
  have hsource := matchingNumericFaceSource_eq_iff
    degrees weights code hcode row face
  have htarget := matchingNumericFaceTarget_eq_iff
    degrees weights code hcode row face
  by_cases hs : matchingNumericFaceSource
      degrees weights code hcode row = face <;>
    by_cases ht : matchingNumericFaceTarget
      degrees weights code hcode row = face
  · simp [hs, ht, hsource.mp hs, htarget.mp ht]
  · have ht' := mt htarget.mpr ht
    simp [hs, ht, hsource.mp hs, ht']
  · have hs' := mt hsource.mpr hs
    simp [hs, ht, hs', htarget.mp ht]
  · have hs' := mt hsource.mpr hs
    have ht' := mt htarget.mpr ht
    simp [hs, ht, hs', ht']

/-- Numeric row flips change the initial face parity by the ordinary
edge-incidence map over `ZMod 2`. -/
theorem numericOrientedFaceParity_eq_base_add_incidence
    (flip : Fin code.right.length → ZMod 2)
    (face : NumericFace (graphMap degrees weights code hcode)) :
    numericOrientedFaceParity degrees weights code hcode flip face =
      numericBaseFaceParity degrees weights code hcode face +
        edgeParityMap
          (matchingNumericFaceSource degrees weights code hcode)
          (matchingNumericFaceTarget degrees weights code hcode)
          flip face := by
  change (∑ row : Fin code.right.length, (
      (if matchingNumericFaceSource degrees weights code hcode row =
          face then 1 + flip row else 0) +
      (if matchingNumericFaceTarget degrees weights code hcode row =
          face then flip row else 0))) =
    (∑ row : Fin code.right.length,
      if matchingNumericFaceSource degrees weights code hcode row =
        face then 1 else 0) +
      (∑ row : Fin code.right.length,
        endpointIncidence
          (matchingNumericFaceSource degrees weights code hcode)
          (matchingNumericFaceTarget degrees weights code hcode)
          face row * flip row)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro row _
  by_cases hsource : matchingNumericFaceSource
      degrees weights code hcode row = face <;>
    by_cases htarget : matchingNumericFaceTarget
      degrees weights code hcode row = face <;>
    (simp [endpointIncidence, hsource, htarget,
      CharTwo.add_self_eq_zero] <;>
      (ring_nf; simp [show (2 : ZMod 2) = 0 by decide]))

/-- The numeric incidence equation is exactly the condition that
every numeric face have odd oriented count. -/
theorem numericFaceIncidence_eq_target_iff_odd
    (flip : Fin code.right.length → ZMod 2) :
    edgeParityMap
        (matchingNumericFaceSource degrees weights code hcode)
        (matchingNumericFaceTarget degrees weights code hcode)
        flip = numericOddFaceTarget degrees weights code hcode ↔
      ∀ face : NumericFace (graphMap degrees weights code hcode),
        numericOrientedFaceParity degrees weights code hcode
          flip face = 1 := by
  constructor
  · intro htarget face
    rw [numericOrientedFaceParity_eq_base_add_incidence, htarget]
    change numericBaseFaceParity degrees weights code hcode face +
      (1 + numericBaseFaceParity degrees weights code hcode face) = 1
    rw [add_left_comm, CharTwo.add_self_eq_zero]
    simp
  · intro hodd
    funext face
    have hface := hodd face
    rw [numericOrientedFaceParity_eq_base_add_incidence] at hface
    change numericBaseFaceParity degrees weights code hcode face +
      edgeParityMap
        (matchingNumericFaceSource degrees weights code hcode)
        (matchingNumericFaceTarget degrees weights code hcode)
        flip face = 1 at hface
    change edgeParityMap
        (matchingNumericFaceSource degrees weights code hcode)
        (matchingNumericFaceTarget degrees weights code hcode)
        flip face =
          1 + numericBaseFaceParity degrees weights code hcode face
    have htwice : numericBaseFaceParity degrees weights code hcode face +
        numericBaseFaceParity degrees weights code hcode face = 0 :=
      CharTwo.add_self_eq_zero _
    calc
      edgeParityMap
          (matchingNumericFaceSource degrees weights code hcode)
          (matchingNumericFaceTarget degrees weights code hcode)
          flip face =
        numericBaseFaceParity degrees weights code hcode face +
          (numericBaseFaceParity degrees weights code hcode face +
            edgeParityMap
              (matchingNumericFaceSource degrees weights code hcode)
              (matchingNumericFaceTarget degrees weights code hcode)
              flip face) := by
          rw [← add_assoc, htwice, zero_add]
      _ = (numericBaseFaceParity degrees weights code hcode face +
            edgeParityMap
              (matchingNumericFaceSource degrees weights code hcode)
              (matchingNumericFaceTarget degrees weights code hcode)
              flip face) +
            numericBaseFaceParity degrees weights code hcode face := by
              ac_rfl
      _ = 1 + numericBaseFaceParity degrees weights code hcode face := by
            rw [hface]

end SymPlGH.Problem.Matching
