module

public import SymPlGH.Bridge.MatchingReferenceSelectorProgram
public import SymPlGH.Problem.Matching.MatchingBitMaskSupport
public import SymPlGH.Algorithm.Pfaffian.MatchingReferenceSelector

/-!
# The standard selector realizes Pfaffian support pruning

The physical Boolean mask, the masked Pfaffian query, and each deletion
step agree exactly with their finite-edge semantic counterparts. This
module then simulates the complete fixed scan schedule.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

def orientedRequestEdges
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees)
    {m : ℕ}
    (hvertices : request.val.1.left.length = 2 * m) :
    Fin request.val.1.right.length → Edge P.K (2 * m) :=
  reorientEdges
    (allMatchingGraphEdges
      degrees request.val.2.1 request.val.1
      request.property.1 hvertices)
    (fun row => request.val.2.2[row.val]?.getD false)

private theorem matchingPruneStep_bitKeepFinset
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees)
    {m : ℕ}
    (hvertices : request.val.1.left.length = 2 * m)
    (bits : List Bool)
    (hlength : bits.length = request.val.1.right.length)
    (edge : Fin request.val.1.right.length) :
    bitKeepFinset
      ((matchingPruneStep P degrees
        (request, bits) edge.val).2) =
      pruneNonzeroStep
        (matchingMaskedValue
          (orientedRequestEdges P degrees request hvertices))
        (bitKeepFinset bits) edge := by
  have hsupport := bitKeepFinset_set_false
    bits hlength edge
  have hquery :=
    validEvenMatchingMaskedPfaffianProgram_run
      P degrees request (bits.set edge.val false)
        hvertices
  change (validEvenMatchingMaskedPfaffianProgram
      P degrees).run (request, bits.set edge.val false) =
    matchingMaskedValue
      (orientedRequestEdges P degrees request hvertices)
      (bitKeepFinset (bits.set edge.val false)) at hquery
  rw [matchingPruneStep_eq_query]
  unfold pruneNonzeroStep
  rw [← hsupport]
  rw [← hquery]
  split_ifs <;> rfl

private theorem matchingPruneBits_fold_length
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees)
    (indices : List ℕ) (bits : List Bool) :
    (indices.foldl
      (fun current index =>
        (matchingPruneStep P degrees
          (request, current) index).2)
      bits).length = bits.length := by
  induction indices generalizing bits with
  | nil => rfl
  | cons index rest ih =>
      simp only [List.foldl_cons]
      rw [ih, matchingPruneStep_length]

private theorem matchingPruneBits_fold_finIndices
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees)
    {m : ℕ}
    (hvertices : request.val.1.left.length = 2 * m)
    (bits : List Bool)
    (hlength : bits.length = request.val.1.right.length)
    (indices : List (Fin request.val.1.right.length)) :
    bitKeepFinset
      ((indices.map Fin.val).foldl
        (fun current index =>
          (matchingPruneStep P degrees
            (request, current) index).2)
        bits) =
      indices.foldl
        (pruneNonzeroStep
          (matchingMaskedValue
            (orientedRequestEdges
              P degrees request hvertices)))
        (bitKeepFinset bits) := by
  induction indices generalizing bits with
  | nil => rfl
  | cons edge rest ih =>
      simp only [List.map_cons, List.foldl_cons]
      have hnext := matchingPruneBits_fold_length
        P degrees request [edge.val] bits
      simp only [List.foldl_cons, List.foldl_nil] at hnext
      have hlength' :
          (matchingPruneStep P degrees
            (request, bits) edge.val).2.length =
            request.val.1.right.length := by
        rw [matchingPruneStep_length]
        exact hlength
      rw [ih _ hlength']
      rw [matchingPruneStep_bitKeepFinset
        P degrees request hvertices bits hlength edge]

private theorem matchingPruneBits_oneSweep
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees)
    {m : ℕ}
    (hvertices : request.val.1.left.length = 2 * m)
    (bits : List Bool)
    (hlength : bits.length = request.val.1.right.length) :
    bitKeepFinset
      ((List.range request.val.1.right.length).foldl
        (fun current index =>
          (matchingPruneStep P degrees
            (request, current) index).2)
        bits) =
      pruneNonzeroSweep
        (matchingMaskedValue
          (orientedRequestEdges P degrees request hvertices))
        (bitKeepFinset bits) := by
  have hrange :
      (List.finRange request.val.1.right.length).map Fin.val =
      List.range request.val.1.right.length :=
    List.map_coe_finRange_eq_range
  rw [← hrange]
  exact matchingPruneBits_fold_finIndices
    P degrees request hvertices bits hlength
      (List.finRange request.val.1.right.length)

private theorem matchingPruneBits_rounds
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees)
    {m : ℕ}
    (hvertices : request.val.1.left.length = 2 * m)
    (rounds : ℕ) (bits : List Bool)
    (hlength : bits.length = request.val.1.right.length) :
    bitKeepFinset
      ((List.replicate rounds
          (List.range request.val.1.right.length)).flatten.foldl
        (fun current index =>
          (matchingPruneStep P degrees
            (request, current) index).2)
        bits) =
      (pruneNonzeroSweep
        (matchingMaskedValue
          (orientedRequestEdges
            P degrees request hvertices)))^[rounds]
        (bitKeepFinset bits) := by
  induction rounds generalizing bits with
  | zero => rfl
  | succ rounds ih =>
      simp only [List.replicate_succ,
        List.flatten_cons, List.foldl_append]
      let next :=
        (List.range request.val.1.right.length).foldl
          (fun current index =>
            (matchingPruneStep P degrees
              (request, current) index).2)
          bits
      have hnext : next.length = request.val.1.right.length := by
        rw [matchingPruneBits_fold_length]
        exact hlength
      rw [ih next hnext]
      rw [matchingPruneBits_oneSweep
        P degrees request hvertices bits hlength]
      rw [Function.iterate_succ_apply]

/-- The complete standard TM2 returns exactly the edge support selected
by the abstract bounded Pfaffian self-reduction. -/
theorem validEvenMatchingReferenceMaskProgram_support
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees)
    {m : ℕ}
    (hvertices : request.val.1.left.length = 2 * m) :
    bitKeepFinset
      ((validEvenMatchingReferenceMaskProgram
        P degrees).run request) =
      selectReferenceMatching
        (orientedRequestEdges
          P degrees request hvertices) := by
  rw [validEvenMatchingReferenceMaskProgram_run]
  have h := matchingPruneBits_rounds
    P degrees request hvertices
      (request.val.1.right.length + 1)
      (List.replicate request.val.1.right.length true)
      (by simp)
  rw [h, bitKeepFinset_replicate_true]
  rfl

/-- A nonzero automatic Pfaffian has a supported reference perfect
matching, and the standard TM2 selector computes its edge mask. -/
theorem validEvenMatchingReferenceMaskProgram_perfect_of_nonzero
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees)
    {m : ℕ}
    (hvertices : request.val.1.left.length = 2 * m)
    (hnonzero :
      (validEvenMatchingPfaffianProgram
        P degrees).run request ≠ 0) :
    let edges := orientedRequestEdges
      P degrees request hvertices
    let selected := bitKeepFinset
      ((validEvenMatchingReferenceMaskProgram
        P degrees).run request)
    IsPerfectSelection edges selected ∧
      (∏ edge ∈ selected, (edges edge).weight) ≠ 0 := by
  letI : CharZero P.K :=
    Algebra.charZero_of_charZero ℚ P.K
  have hvalue := validEvenMatchingPfaffianProgram_run_eq_pfaffian
    P degrees request hvertices
  change (validEvenMatchingPfaffianProgram
      P degrees).run request =
    pfaffian (skewAdjacency
      (orientedRequestEdges
        P degrees request hvertices)) at hvalue
  have hpfaffian :
      pfaffian (skewAdjacency
        (orientedRequestEdges
          P degrees request hvertices)) ≠ 0 := by
    intro hzero
    exact hnonzero (hvalue.trans hzero)
  have hselected := selectReferenceMatching_perfect
    (orientedRequestEdges
      P degrees request hvertices) hpfaffian
  rw [← validEvenMatchingReferenceMaskProgram_support
    P degrees request hvertices] at hselected
  exact hselected

end SymPlGH.Bridge
