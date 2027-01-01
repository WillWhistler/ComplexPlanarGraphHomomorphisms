module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinPhaseCompletion
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.NaturalListSum

/-!
# Charge of a completed bipartite input

The charge is the difference of the two sums of site residues modulo
the common phase period. The degree promises force it to be a multiple
of the gcd grade. Its canonical representative is computed from the
literal site lists.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Complexity.Structured
open scoped BigOperators

/-- Each occurrence contributes once to the charge count on the left. -/
theorem GraphCode.sum_leftDegree (g : GraphCode) (valid : g.Valid) :
    (∑ v : Fin g.leftVertices, g.leftDegree v) = g.edges.length := by
  classical
  let endpoint (e : Fin g.edges.length) : Fin g.leftVertices :=
    ⟨(g.edges.get e).1, (valid e).1⟩
  simpa [GraphCode.leftDegree, endpoint, Fin.ext_iff] using
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ endpoint

/-- Each occurrence contributes once to the charge count on the right. -/
theorem GraphCode.sum_rightDegree (g : GraphCode) (valid : g.Valid) :
    (∑ v : Fin g.rightVertices, g.rightDegree v) = g.edges.length := by
  classical
  let endpoint (e : Fin g.edges.length) : Fin g.rightVertices :=
    ⟨(g.edges.get e).2, (valid e).2⟩
  simpa [GraphCode.rightDegree, endpoint, Fin.ext_iff] using
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ endpoint

namespace TwinPhaseCompletionData

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

/-- The charge of a completed input: the sum of the left residues minus the sum of the right
    residues, modulo the period. -/
def charge (input : D.CompletedInput) : ZMod D.period :=
  (∑ v : Fin input.val.graph.val.leftVertices, ((D.leftResidue input v).val : ZMod D.period)) -
  (∑ v : Fin input.val.graph.val.rightVertices, ((D.rightResidue input v).val : ZMod D.period))

/-- Natural representative. Both summands are reduced before the
subtraction, so adding one full period suffices. -/
def chargeNat (input : D.CompletedInput) : ℕ :=
  let left := ∑ v : Fin input.val.graph.val.leftVertices, (D.leftResidue input v).val
  let right := ∑ v : Fin input.val.graph.val.rightVertices, (D.rightResidue input v).val
  (left % D.period + D.period - right % D.period) % D.period

/-- The natural charge is below the period. -/
theorem chargeNat_lt (input : D.CompletedInput) : D.chargeNat input < D.period :=
  Nat.mod_lt _ D.period_pos

/-- The natural charge of a completed input, cast to `ZMod period`, is its charge. -/
theorem chargeNat_cast (input : D.CompletedInput) :
    (D.chargeNat input : ZMod D.period) = D.charge input := by
  unfold chargeNat
  dsimp only
  rw [ZMod.natCast_mod, Nat.cast_sub]
  · simp only [Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_self, add_zero, Nat.cast_sum, charge]
  · exact (Nat.mod_lt _ D.period_pos).le.trans (Nat.le_add_left _ _)

abbrev NatBits_twoSortedCompletedResidueCharge := natBitEncoding
abbrev RowsBits_twoSortedCompletedResidueCharge := listBitEncoding (listBitEncoding NatBits_twoSortedCompletedResidueCharge)

def remainderBy (period : ℕ) : Program ℕ ℕ NatBits_twoSortedCompletedResidueCharge NatBits_twoSortedCompletedResidueCharge :=
  (projectSecond NatBits_twoSortedCompletedResidueCharge NatBits_twoSortedCompletedResidueCharge).comp
    (naturalDivMod.comp ((Program.identity NatBits_twoSortedCompletedResidueCharge).fanout (constant NatBits_twoSortedCompletedResidueCharge NatBits_twoSortedCompletedResidueCharge period)))

@[simp] theorem remainderBy_run (period n : ℕ) :
    (remainderBy period).run n = n % period := by simp [remainderBy]

theorem TwoSortedCompletedResidueCharge.flatten_ofFn_singletons {n : ℕ} {A : Type*} (f : Fin n → A) :
    (List.ofFn fun i => [f i]).flatten = List.ofFn f := by
  have h : List.ofFn (fun i => [f i]) = (List.ofFn f).map (fun x => [x]) := by
    rw [List.map_ofFn]
    rfl
  rw [h, List.flatten_eq_flatMap, List.flatMap_map]
  exact List.flatMap_singleton' _
open TwoSortedCompletedResidueCharge

/-- Read the two paid mark lists, sum them, and print their difference
in canonical residue form. -/
def chargeProgram :
    Program D.CompletedInput ℕ (singleResidueBits D.completedPalette) NatBits_twoSortedCompletedResidueCharge := by
  let inBits := singleResidueBits D.completedPalette
  let pair_rows := prodBitEncoding RowsBits_twoSortedCompletedResidueCharge RowsBits_twoSortedCompletedResidueCharge
  let rows := ((projectSecond publicInputBits pair_rows).comp
    (fieldedCanonicalRecordProgram D.completedPresentation)).restrictInput
      (predicate := D.completedPalette.SingleLaw)
  let sumRows := naturalListSum.comp (flattenFramedList NatBits_twoSortedCompletedResidueCharge)
  let leftSum := sumRows.comp ((projectFirst RowsBits_twoSortedCompletedResidueCharge RowsBits_twoSortedCompletedResidueCharge).comp rows)
  let rightSum := sumRows.comp ((projectSecond RowsBits_twoSortedCompletedResidueCharge RowsBits_twoSortedCompletedResidueCharge).comp rows)
  let left := (remainderBy D.period).comp leftSum
  let right := (remainderBy D.period).comp rightSum
  let leftPlus := add.comp (left.fanout (constant inBits NatBits_twoSortedCompletedResidueCharge D.period))
  let raw := (remainderBy D.period).comp (subtract.comp (leftPlus.fanout right))
  exact raw.transport D.chargeNat (fun input => by
    have hleft : leftSum.run input =
        ∑ v : Fin input.val.graph.val.leftVertices, (D.leftResidue input v).val := by
      change input.val.publicRecord.2.1.flatten.sum = _
      rw [D.completed_publicRecord input]
      simp only [flatten_ofFn_singletons, List.sum_ofFn]
    have hright : rightSum.run input =
        ∑ v : Fin input.val.graph.val.rightVertices, (D.rightResidue input v).val := by
      change input.val.publicRecord.2.2.flatten.sum = _
      rw [D.completed_publicRecord input]
      simp only [flatten_ofFn_singletons, List.sum_ofFn]
    change ((leftSum.run input % D.period + D.period) -
      rightSum.run input % D.period) % D.period = _
    rw [hleft, hright]
    rfl)

/-- The charge program computes the natural charge. -/
@[simp] theorem chargeProgram_run (input : D.CompletedInput) :
    D.chargeProgram.run input = D.chargeNat input := rfl

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
