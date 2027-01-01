module

public import SymPlGH.Bridge.MatchingPresentedSkewProducer
public import SymPlGH.Bridge.Presented.PresentedPfaffianEvaluator
public import SymPlGH.Problem.Matching.MatchingRawCodeOrientationProgram
/-!
# Matching Pfaffian evaluator from certified RawCode requests

The standard RawCode skew matrix producer composes with the standard
fixed-presentation Pfaffian evaluator on well-formed even-order inputs.
The program is polynomial time in the literal request encoding, including
the exact weights and orientation bits. Its semantic result agrees with
the planar matching certificate, with its explicit reference sign.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured
open scoped Classical

/-- Complete standard TM2 matrix construction followed by exact
Pfaffian elimination. -/
noncomputable def validEvenMatchingPfaffianProgram
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ) :
    Program
      (ValidEvenMatchingRequest P degrees)
      P.K
      (validEvenMatchingRequestEncoding P degrees)
      P.bitEncoding :=
  (certifiedPresentedPfaffianFoldProgram P).comp
    (validEvenMatchingSkewRowsProgram P degrees)

/-- The composed machine computes the Pfaffian of the literal
reoriented skew adjacency matrix represented by its RawCode request. -/
theorem validEvenMatchingPfaffianProgram_run_eq_pfaffian
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees)
    {m : ℕ}
    (hvertices : request.val.1.left.length = 2 * m) :
    let code := request.val.1
    let weights := request.val.2.1
    let toggles := request.val.2.2
    let hcode := request.property.1
    (validEvenMatchingPfaffianProgram
      P degrees).run request =
      pfaffian
        (skewAdjacency
          (reorientEdges
            (allMatchingGraphEdges
              degrees weights code hcode hvertices)
            (fun edge => toggles[edge.val]?.getD false))) := by
  dsimp only
  rw [validEvenMatchingPfaffianProgram,
    Program.comp_run,
    validEvenMatchingSkewRowsProgram_run,
    certifiedPresentedPfaffianFoldProgram_run,
    presentedPfaffianFold_eq_numericFold,
    matchingPresentedSkewRows_val]
  rw [rawCodeMatchingSkewRowsProgram_eq_skewAdjacency
    P degrees request.val.2.1 request.val.1
      request.property.1 hvertices request.val.2.2]
  exact presentationNumericPfaffianFold_eq_pfaffian
    P _ (skewAdjacency_skew _)

/-- The same output in the finite elimination language used by the
planar matching identity. -/
theorem validEvenMatchingPfaffianProgram_run_eq_finiteElimination
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees)
    {m : ℕ}
    (hvertices : request.val.1.left.length = 2 * m) :
    let code := request.val.1
    let weights := request.val.2.1
    let toggles := request.val.2.2
    let hcode := request.property.1
    (validEvenMatchingPfaffianProgram
      P degrees).run request =
      finiteEliminationValue m
        (skewAdjacency
          (reorientEdges
            (allMatchingGraphEdges
              degrees weights code hcode hvertices)
            (fun edge => toggles[edge.val]?.getD false))) := by
  letI : CharZero P.K :=
    Algebra.charZero_of_charZero ℚ P.K
  rw [validEvenMatchingPfaffianProgram_run_eq_pfaffian
    P degrees request hvertices]
  exact (finiteEliminationValue_eq_pfaffian
    m _ (skewAdjacency_skew _)).symm

/-- With a successful standard odd-face solve, the full matching TM2
returns the reference-signed Holant value of a plane code. -/
theorem validEvenMatchingPfaffianProgram_eq_signedHolant
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees)
    {m : ℕ}
    (hvertices : request.val.1.left.length = 2 * m)
    (hplanar : request.val.1.IsPlane)
    (hresult : rawCodeMatchingOddFaceOrientationProgram.run
      request.val.1 = some request.val.2.2)
    (base : Finset (Fin request.val.1.right.length))
    (hbase : IsPerfectSelection
      (allMatchingGraphEdges
        degrees request.val.2.1 request.val.1
        request.property.1 hvertices) base)
    (hbaseWeight :
      (∏ edge ∈ base,
        (allMatchingGraphEdges
          degrees request.val.2.1 request.val.1
          request.property.1 hvertices edge).weight) ≠ 0) :
    (validEvenMatchingPfaffianProgram
      P degrees).run request =
      ((orientationCharacter
          (fun edge => zmod2FlipBool
            (matchingFlipOfBits request.val.1
              request.val.2.2 edge)) base *
        matchingSetSign
          (allMatchingGraphEdges
            degrees request.val.2.1 request.val.1
            request.property.1 hvertices)
          base hbase : ℤ) : P.K) *
        holant (palette degrees request.val.2.1)
          request.val.1 := by
  letI : CharZero P.K :=
    Algebra.charZero_of_charZero ℚ P.K
  have hvalue :=
    validEvenMatchingPfaffianProgram_run_eq_finiteElimination
      P degrees request hvertices
  have hflip :
      (fun edge : Fin request.val.1.right.length =>
        request.val.2.2[edge.val]?.getD false) =
      (fun edge => zmod2FlipBool
        (matchingFlipOfBits request.val.1
          request.val.2.2 edge)) := by
    funext edge
    exact (zmod2FlipBool_matchingFlipOfBits
      request.val.1 request.val.2.2 edge).symm
  dsimp only at hvalue
  rw [hflip] at hvalue
  exact hvalue.trans
    (finiteEliminationValue_eq_holant_of_encodedOddFaces
      degrees request.val.2.1 request.val.1
        request.property.1 hvertices hplanar
        request.val.2.2 hresult base hbase hbaseWeight)

/-- If the standard odd-face solver returns `none`, the full matching
Pfaffian program and the matching Holant value are both zero. -/
theorem validEvenMatchingPfaffianProgram_eq_zero_of_oddFaces_none
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees)
    {m : ℕ}
    (hvertices : request.val.1.left.length = 2 * m)
    (hresult : rawCodeMatchingOddFaceOrientationProgram.run
      request.val.1 = none) :
    (validEvenMatchingPfaffianProgram
      P degrees).run request = 0 ∧
      holant (palette degrees request.val.2.1)
        request.val.1 = 0 := by
  letI : CharZero P.K :=
    Algebra.charZero_of_charZero ℚ P.K
  have hvalue :=
    validEvenMatchingPfaffianProgram_run_eq_finiteElimination
      P degrees request hvertices
  have hzero :=
    finiteEliminationValue_eq_zero_of_encodedOddFaces_none
      degrees request.val.2.1 request.val.1
        request.property.1 hvertices hresult
        (fun edge => request.val.2.2[edge.val]?.getD false)
  exact ⟨hvalue.trans hzero.1, hzero.2⟩

end SymPlGH.Bridge
