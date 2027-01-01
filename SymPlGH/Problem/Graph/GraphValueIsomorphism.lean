module

public import SymPlGH.Problem.TwoSorted.TwoSortedSideIndex

/-!
# GH values under vertex renaming and edge reorientation

For a symmetric interaction, the finite assignment sum depends only on
the unoriented multigraph. These lemmas retain every edge occurrence.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped Classical

noncomputable section

/-- The graph homomorphism value of a finite multigraph. -/
def finiteGraphValue {V E : Type} {C K : Type*}
    [Fintype V] [Fintype E] [Fintype C] [CommSemiring K]
    (G : MultiGraph V E) (M : C → C → K) : K :=
  ∑ σ : V → C, ∏ edge : E,
    M (σ (G.src edge)) (σ (G.dst edge))

/-- For a symmetric interaction, reorienting edges does not change the graph value. -/
theorem finiteGraphValue_reorient {V E : Type} {C K : Type*}
    [Fintype V] [Fintype E] [Fintype C] [CommSemiring K]
    (G : MultiGraph V E) (M : C → C → K)
    (hsymm : ∀ i j, M i j = M j i)
    (flip : E → Bool) :
    finiteGraphValue (G.reorient flip) M = finiteGraphValue G M := by
  classical
  unfold finiteGraphValue
  apply Finset.sum_congr (by
    ext assignment
    constructor <;> intro _ <;> exact Finset.mem_univ _)
  intro σ _
  apply Finset.prod_congr (by ext; simp)
  intro edge _
  by_cases hflip : flip edge
  · simp [MultiGraph.reorient, hflip, hsymm]
  · simp [MultiGraph.reorient, hflip]

/-- Relabelling vertices and edges does not change the graph value. -/
theorem finiteGraphValue_relabel
    {V V' E E' : Type} {C K : Type*}
    [Fintype V] [Fintype V'] [Fintype E] [Fintype E']
    [Fintype C] [CommSemiring K]
    (G : MultiGraph V E) (M : C → C → K)
    (vertices : V ≃ V') (edges : E ≃ E') :
    finiteGraphValue (G.relabel vertices edges) M =
      finiteGraphValue G M := by
  classical
  unfold finiteGraphValue
  symm
  apply Fintype.sum_equiv
    (Equiv.arrowCongr vertices (Equiv.refl C))
  intro σ
  apply Fintype.prod_equiv edges
  intro edge
  simp [MultiGraph.relabel, Equiv.arrowCongr,
    Function.comp_def]

/-- The GH value of an input is the finite graph value of its graph. -/
theorem value_eq_finiteGraphValue {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput) :
    value P input =
      finiteGraphValue
        (input.val.toGraph (Classical.choose input.property))
        P.interaction.table := by
  classical
  simp only [value, finiteGraphValue]
  apply Finset.sum_congr (by ext; simp)
  intro assignment _
  apply Finset.prod_congr (by ext; simp)
  intro edge _
  rfl

end
end SymPlGH.GHStatement

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open scoped Classical

noncomputable section

/-- Equality of complete finite sums is independent of which classical
decidable-equality instance was used to build `Finset.univ`. -/
private theorem univ_eq_univ_of_fintype {α : Type*}
    (first second : Fintype α) :
    @Finset.univ α first = @Finset.univ α second := by
  apply Finset.ext
  intro x
  exact iff_of_true (@Finset.mem_univ α first x)
    (@Finset.mem_univ α second x)

/-- Numbering the two sorted shores as one ordinary vertex range
preserves the exact assignment sum. -/
theorem GraphCode.toOrdinary_finiteGraphValue
    {C K : Type*} [Fintype C] [CommSemiring K]
    (g : GraphCode) (h : g.Valid) (M : C → C → K) :
    finiteGraphValue
      (g.toOrdinaryCode.toGraph (g.toOrdinaryCode_valid h)) M =
      finiteGraphValue (g.numberedGraph h) M := by
  classical
  unfold finiteGraphValue
  apply Finset.sum_congr (univ_eq_univ_of_fintype _ _)
  intro assignment _
  symm
  apply Fintype.prod_equiv g.edgeEquiv
  intro edge
  rw [g.toOrdinaryCode_src h edge,
    g.toOrdinaryCode_dst h edge]

/-- The typed graph's public ordinary value is its sorted graph value. -/
theorem PlaneInput.toOrdinary_finiteGraphValue
    {C K : Type*} [Fintype C] [CommSemiring K]
    (input : PlaneInput) (M : C → C → K) :
    finiteGraphValue
      (input.toOrdinaryInput.val.toGraph
        (Classical.choose input.toOrdinaryInput.property)) M =
      finiteGraphValue
        (input.val.toGraph
          (Classical.choose input.property)) M := by
  let h := Classical.choose input.property
  have hpublic := input.val.toOrdinary_finiteGraphValue h M
  have hnumbered :
      finiteGraphValue (input.val.numberedGraph h) M =
        finiteGraphValue (input.val.toGraph h) M :=
    finiteGraphValue_relabel _ _ finSumFinEquiv (Equiv.refl _)
  calc
    _ = finiteGraphValue
          (input.val.toOrdinaryCode.toGraph
            (input.val.toOrdinaryCode_valid h)) M := by
          rfl
    _ = finiteGraphValue (input.val.numberedGraph h) M := hpublic
    _ = _ := hnumbered

/-- The checked two-sorted graph obtained from a proper colouring has
the original symmetric-block GH value. -/
theorem numberedPlaneInput_symmetricBlock_value_eq
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (hproper : IsProperSide input side) :
    value P.symmetricBlockPresentation
      (numberedPlaneInput input side hproper).toOrdinaryInput =
    value P.symmetricBlockPresentation input := by
  classical
  let typed := numberedPlaneInput input side hproper
  rw [value_eq_finiteGraphValue, value_eq_finiteGraphValue]
  rw [typed.toOrdinary_finiteGraphValue]
  change finiteGraphValue
    ((numberedCode input side).toGraph
      (numberedCode_valid input side hproper))
      P.symmetricBlockPresentation.interaction.table = _
  rw [numberedCode_graph input side hproper]
  change finiteGraphValue
    ((orientedGraph input side).relabel
      (shoreNumbering input side).symm
      (numberedEdgeEquiv input side))
      P.symmetricBlockPresentation.interaction.table = _
  rw [finiteGraphValue_relabel]
  exact finiteGraphValue_reorient _ _
    P.symmetricBlockPresentation.interaction.symmetric _

end
end SymPlGH.TwoSorted
