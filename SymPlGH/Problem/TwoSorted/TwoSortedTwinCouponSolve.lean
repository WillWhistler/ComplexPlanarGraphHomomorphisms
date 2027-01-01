module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinCouponDemands
public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceReplication
public import SymPlGH.Problem.TwoSorted.TwoSortedIncidenceOffset
public import SymPlGH.Algorithm.IncidenceCongruence

/-! The fixed-modulus coupon solver on an actual completed input and flagged support. -/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Algorithm.Pfaffian SymPlGH.IncidenceCongruence
open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Matrix BigOperators

/-- The numeric row order is the usual finite equivalence from the
disjoint union of shores. Under this equivalence each row is the typed
unsigned incidence row of the same multigraph. -/
theorem GraphCode.residueIncidenceMatrix_apply (g : GraphCode) (hgraph : g.Valid) (M : ℕ)
    (v : Fin g.leftVertices ⊕ Fin g.rightVertices) (edge : Fin g.edges.length) :
    g.residueIncidenceMatrix M (finSumFinEquiv v) edge =
      unsignedIncidence M (g.toGraph hgraph).src (g.toGraph hgraph).dst v edge := by
  cases v <;>
    simp [GraphCode.residueIncidenceMatrix, unsignedIncidence, GraphCode.toGraph, Fin.ext_iff]

/-- The residue incidence matrix applied to edge weights is the unsigned incidence of the graph
    applied to them. -/
theorem GraphCode.residueIncidenceMatrix_mulVec (g : GraphCode) (hgraph : g.Valid) (M : ℕ)
    (weight : Fin g.edges.length → ZMod M)
    (v : Fin g.leftVertices ⊕ Fin g.rightVertices) :
    (g.residueIncidenceMatrix M *ᵥ weight) (finSumFinEquiv v) =
      (unsignedIncidence M (g.toGraph hgraph).src (g.toGraph hgraph).dst *ᵥ weight) v := by
  simp only [Matrix.mulVec, dotProduct, GraphCode.residueIncidenceMatrix_apply g hgraph]

/-- For a connected bipartite graph, equal shore sums guarantee that
the numeric solver returns a residue at every physical edge occurrence. -/
theorem incidenceDeficitOffsetProgram_some_of_shoreBalance
    {M : ℕ} (hM : 0 < M) (g : GraphCode) (hgraph : g.Valid)
    (root : Fin g.leftVertices ⊕ Fin g.rightVertices)
    (hconnected : ∀ v, Relation.EqvGen
      (EndpointStep (g.toGraph hgraph).src (g.toGraph hgraph).dst) v root)
    (left : Fin g.leftVertices → ZMod M) (right : Fin g.rightVertices → ZMod M)
    (hbalance : (∑ v, left v) = ∑ v, right v) :
    ∃ word, (incidenceDeficitOffsetProgram M hM).run
      (g, residueVectorWord left, residueVectorWord right) = some word := by
  let side : Fin g.leftVertices ⊕ Fin g.rightVertices → Bool :=
    Sum.elim (fun _ => false) (fun _ => true)
  let charge : Fin g.leftVertices ⊕ Fin g.rightVertices → ZMod M := Sum.elim left right
  have hsums : (∑ v ∈ Finset.univ.filter (fun v => side v = false), charge v) =
      ∑ v ∈ Finset.univ.filter (fun v => side v = true), charge v := by
    simpa [Finset.sum_filter, Fintype.sum_sum_type, side, charge] using hbalance
  obtain ⟨weight, hweight⟩ := exists_unsignedEdgeWeights_of_shoreBalance M
    (g.toGraph hgraph).src (g.toGraph hgraph).dst side
    (fun _ => rfl) (fun _ => rfl) root hconnected charge hsums
  have hmatrix : g.residueIncidenceMatrix M *ᵥ weight = Fin.addCases left right := by
    funext i
    obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective i
    rw [g.residueIncidenceMatrix_mulVec hgraph, hweight]
    cases v <;> simp [charge]
  have hsome : (incidenceDeficitOffsetProgram M hM).run
      (g, residueVectorWord left, residueVectorWord right) ≠ none := by
    intro hnone
    exact (incidenceDeficitOffsetProgram_none_iff hM g left right).mp hnone ⟨weight, hmatrix⟩
  exact Option.ne_none_iff_exists'.mp hsome

end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement
open SymPlGH SymPlGH.Algorithm.Pfaffian
open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped BigOperators Matrix

noncomputable section

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

abbrev TwoSortedTwinCouponSolve.WordBits := listBitEncoding natBitEncoding
open TwoSortedTwinCouponSolve

/-- The support retains the completed graph's entire ordinary edge list
and adds the flagged coupon occurrences. The connectivity certificate
uses every occurrence of this support. -/
def CouponSupportLaw (pair : D.CompletedInput × FlaggedPlaneInput) : Prop :=
  D.charge pair.1 = 0 ∧
    (pair.2.replicateEdges 1 0).val = pair.1.val.graph.val ∧
    let support := pair.2.val.1.val
    let graph := support.toGraph (Classical.choose pair.2.val.1.property)
    ∃ root : Fin support.leftVertices ⊕ Fin support.rightVertices,
      ∀ vertex, Relation.EqvGen (EndpointStep graph.src graph.dst) vertex root

/-- Pairs of a completed input and a flagged support satisfying the coupon support law. -/
abbrev CouponSupportInput := {pair : D.CompletedInput × FlaggedPlaneInput // D.CouponSupportLaw pair}

/-- The bit encoding of `D.CouponSupportInput`. -/
def couponSupportInputBits : BitEncoding D.CouponSupportInput :=
  BitEncoding.restrict
    (prodBitEncoding (singleResidueBits D.completedPalette) flaggedPlaneInputBits)
    D.CouponSupportLaw

/-- The support has the left vertices of the input. -/
theorem couponSupportLeftCount_eq (input : D.CouponSupportInput) :
    input.val.2.val.1.val.leftVertices = input.val.1.val.graph.val.leftVertices :=
  calc
    _ = (input.val.2.replicateEdges 1 0).val.leftVertices := rfl
    _ = _ := congrArg GraphCode.leftVertices input.property.2.1

/-- The support has the right vertices of the input. -/
theorem couponSupportRightCount_eq (input : D.CouponSupportInput) :
    input.val.2.val.1.val.rightVertices = input.val.1.val.graph.val.rightVertices :=
  calc
    _ = (input.val.2.replicateEdges 1 0).val.rightVertices := rfl
    _ = _ := congrArg GraphCode.rightVertices input.property.2.1

/-- The base demands have the same numerical vertex indices as the
support, even when the latter contains extra edges. -/
def couponSupportLeftDemand (input : D.CouponSupportInput)
    (v : Fin input.val.2.val.1.val.leftVertices) : ZMod D.couponModulus :=
  let base := Fin.cast (D.couponSupportLeftCount_eq input) v
  D.requiredCouponCount (D.leftResidue input.val.1 base) (input.val.1.val.graph.val.leftDegree base)

/-- The coupon demand at a right vertex of the support, modulo the coupon modulus. -/
def couponSupportRightDemand (input : D.CouponSupportInput)
    (v : Fin input.val.2.val.1.val.rightVertices) : ZMod D.couponModulus :=
  let base := Fin.cast (D.couponSupportRightCount_eq input) v
  D.requiredCouponCount (D.rightResidue input.val.1 base) (input.val.1.val.graph.val.rightDegree base)

/-- The demand program writes the support demands. -/
theorem couponDemandProgram_supportWord (input : D.CouponSupportInput) :
    D.couponDemandProgram.run input.val.1 =
      (residueVectorWord (D.couponSupportLeftDemand input),
        residueVectorWord (D.couponSupportRightDemand input)) := by
  rw [D.couponDemandProgram_run]
  exact Prod.ext
    (List.ofFn_congr (D.couponSupportLeftCount_eq input).symm _)
    (List.ofFn_congr (D.couponSupportRightCount_eq input).symm _)

/-- The left and right support demands balance. -/
theorem couponSupportDemand_balanced (input : D.CouponSupportInput) :
    (∑ v, D.couponSupportLeftDemand input v) = ∑ v, D.couponSupportRightDemand input v := by
  calc
    _ = ∑ v, D.requiredCouponCount (D.leftResidue input.val.1 v)
        (input.val.1.val.graph.val.leftDegree v) :=
      Fintype.sum_equiv (finCongr (D.couponSupportLeftCount_eq input)) _ _ (fun _ => rfl)
    _ = ∑ v, D.requiredCouponCount (D.rightResidue input.val.1 v)
        (input.val.1.val.graph.val.rightDegree v) :=
      D.requiredCouponCount_balanced input.val.1 input.property.1
    _ = _ := (Fintype.sum_equiv (finCongr (D.couponSupportRightCount_eq input)) _ _
      (fun _ => rfl)).symm

def couponSolverInputProgram :
    Program D.CouponSupportInput IncidenceDeficitInput D.couponSupportInputBits incidenceDeficitInputBits := by
  let completed := projectFirst (singleResidueBits D.completedPalette) flaggedPlaneInputBits
  let flagged := projectSecond (singleResidueBits D.completedPalette) flaggedPlaneInputBits
  let support := PlaneInput.publicToNumericProgram.comp (flaggedGraphProgram.comp flagged)
  exact (support.fanout (D.couponDemandProgram.comp completed)).restrictInput

private theorem couponSolverInputProgram_run (input : D.CouponSupportInput) :
    D.couponSolverInputProgram.run input =
      (input.val.2.val.1.val, residueVectorWord (D.couponSupportLeftDemand input),
        residueVectorWord (D.couponSupportRightDemand input)) := by
  change (input.val.2.val.1.val, D.couponDemandProgram.run input.val.1) = _
  rw [D.couponDemandProgram_supportWord]

def couponResidueOptionProgram :
    Program D.CouponSupportInput (Option (List ℕ)) D.couponSupportInputBits (optionBitEncoding WordBits) :=
  (incidenceDeficitOffsetProgram D.couponModulus D.couponModulus_pos).comp D.couponSolverInputProgram

private theorem couponResidueOptionProgram_some (input : D.CouponSupportInput) :
    ∃ word, D.couponResidueOptionProgram.run input = some word := by
  obtain ⟨root, hconnected⟩ := input.property.2.2
  rw [couponResidueOptionProgram, Program.comp_run, D.couponSolverInputProgram_run]
  exact incidenceDeficitOffsetProgram_some_of_shoreBalance D.couponModulus_pos
    input.val.2.val.1.val (Classical.choose input.val.2.val.1.property) root hconnected
    (D.couponSupportLeftDemand input) (D.couponSupportRightDemand input)
    (D.couponSupportDemand_balanced input)

/-- Paid canonical coupon count at every physical support edge. -/
def couponResidueProgram :
    Program D.CouponSupportInput (List ℕ) D.couponSupportInputBits WordBits :=
  (optionGetD WordBits []).comp D.couponResidueOptionProgram

/-- The physical coupon counts solve the exact left and right demands
of the completed input on the full support. -/
theorem couponResidueProgram_exact (input : D.CouponSupportInput) :
    let g := input.val.2.val.1.val
    let word := D.couponResidueProgram.run input
    word.length = g.edges.length ∧ (∀ entry ∈ word, entry < D.couponModulus) ∧
      (g.residueIncidenceMatrix D.couponModulus).mulVec
        (residueWordVector D.couponModulus g.edges.length word) =
        Fin.addCases (D.couponSupportLeftDemand input) (D.couponSupportRightDemand input) := by
  obtain ⟨word, hword⟩ := D.couponResidueOptionProgram_some input
  have hrun : D.couponResidueProgram.run input = word := by
    rw [couponResidueProgram, Program.comp_run, hword, optionGetD_run, Option.getD_some]
  rw [couponResidueOptionProgram, Program.comp_run, D.couponSolverInputProgram_run] at hword
  dsimp
  rw [hrun]
  exact incidenceDeficitOffsetProgram_some_solution D.couponModulus_pos _ _ _ word hword

end
end SymPlGH.TwoSorted.TwinPhaseCompletionData
