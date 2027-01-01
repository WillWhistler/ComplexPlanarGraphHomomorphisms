module

public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedValue
public import SymPlGH.Problem.TwoSorted.TwoSortedSwap

/-!
# The complementary shore orientation of a symmetric block

The complementary orientation assigns right-block colours to the
declared left vertices and left-block colours to the declared right
vertices. It is evaluated by the same rectangular block on the
shore-swapped two-sorted input.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open scoped Classical

/-- Exchange the two consecutive colour blocks. -/
def colourBlockSwap (leftColours rightColours : ℕ) :
    Fin (leftColours + rightColours) ≃
      Fin (rightColours + leftColours) :=
  ((finSumFinEquiv (m := leftColours) (n := rightColours)).symm.trans
    (Equiv.sumComm _ _)).trans
      (finSumFinEquiv (m := rightColours) (n := leftColours))

/-- The block swap sends left colours to right colours. -/
@[simp] theorem colourBlockSwap_left
    {leftColours rightColours : ℕ} (colour : Fin leftColours) :
    colourBlockSwap leftColours rightColours
      (Fin.castAdd rightColours colour) =
      Fin.natAdd rightColours colour := by
  change colourBlockSwap leftColours rightColours
    (finSumFinEquiv (Sum.inl colour)) =
      finSumFinEquiv (Sum.inr colour)
  simp [colourBlockSwap]

/-- The block swap sends right colours to left colours. -/
@[simp] theorem colourBlockSwap_right
    {leftColours rightColours : ℕ} (colour : Fin rightColours) :
    colourBlockSwap leftColours rightColours
      (Fin.natAdd leftColours colour) =
      Fin.castAdd leftColours colour := by
  change colourBlockSwap leftColours rightColours
    (finSumFinEquiv (Sum.inr colour)) =
      finSumFinEquiv (Sum.inl colour)
  simp [colourBlockSwap]

/-- The inverse block swap sends left colours to right colours. -/
@[simp] theorem colourBlockSwap_symm_left
    {leftColours rightColours : ℕ} (colour : Fin rightColours) :
    (colourBlockSwap leftColours rightColours).symm
      (Fin.castAdd leftColours colour) =
      Fin.natAdd leftColours colour := by
  apply (colourBlockSwap leftColours rightColours).injective
  simp

/-- The inverse block swap sends right colours to left colours. -/
@[simp] theorem colourBlockSwap_symm_right
    {leftColours rightColours : ℕ} (colour : Fin leftColours) :
    (colourBlockSwap leftColours rightColours).symm
      (Fin.natAdd rightColours colour) =
      Fin.castAdd rightColours colour := by
  apply (colourBlockSwap leftColours rightColours).injective
  simp

/-- The block swap flips the colour side. -/
theorem colourSide_colourBlockSwap
    {leftColours rightColours : ℕ}
    (colour : Fin (leftColours + rightColours)) :
    colourSide (colourBlockSwap leftColours rightColours colour) =
      !colourSide colour := by
  cases hcolour : finSumFinEquiv.symm colour with
  | inl left =>
      have heq : colour = Fin.castAdd rightColours left := by
        have h := finSumFinEquiv.apply_symm_apply colour
        rw [hcolour] at h
        exact h.symm
      subst colour
      simp
  | inr right =>
      have heq : colour = Fin.natAdd leftColours right := by
        have h := finSumFinEquiv.apply_symm_apply colour
        rw [hcolour] at h
        exact h.symm
      subst colour
      simp

/-- The inverse block swap flips the colour side. -/
theorem colourSide_colourBlockSwap_symm
    {leftColours rightColours : ℕ}
    (colour : Fin (rightColours + leftColours)) :
    colourSide ((colourBlockSwap leftColours rightColours).symm colour) =
      !colourSide colour := by
  have h := colourSide_colourBlockSwap
    ((colourBlockSwap leftColours rightColours).symm colour)
  simpa using (congrArg Bool.not h).symm

/-- Public block assignments using the opposite shore orientation. -/
abbrev GraphCode.OppositeAssignment (g : GraphCode)
    (leftColours rightColours : ℕ) :=
  {assignment : Fin (g.leftVertices + g.rightVertices) →
      Fin (leftColours + rightColours) //
    ∀ vertex,
      colourSide (assignment vertex) = !g.vertexSide vertex}

/-- Opposite assignments correspond to side assignments with the colour blocks swapped. -/
def GraphCode.oppositeSideEquiv (g : GraphCode)
    (leftColours rightColours : ℕ) :
    g.OppositeAssignment leftColours rightColours ≃
      g.SideAssignment rightColours leftColours where
  toFun assignment :=
    ⟨fun vertex => colourBlockSwap leftColours rightColours
      (assignment.val vertex), by
      intro vertex
      rw [colourSide_colourBlockSwap, assignment.property]
      simp⟩
  invFun assignment :=
    ⟨fun vertex => (colourBlockSwap leftColours rightColours).symm
      (assignment.val vertex), by
      intro vertex
      rw [colourSide_colourBlockSwap_symm, assignment.property]⟩
  left_inv assignment := by
    apply Subtype.ext
    funext vertex
    simp
  right_inv assignment := by
    apply Subtype.ext
    funext vertex
    simp

/-- A pair of assignments, with opposite colour blocks at the two
declared shores, embedded in the public one-sorted colour set. -/
def GraphCode.oppositeTaggedAssignment
    {leftColours rightColours : ℕ} (g : GraphCode)
    (leftAssignment : Fin g.leftVertices → Fin rightColours)
    (rightAssignment : Fin g.rightVertices → Fin leftColours) :
    Fin (g.leftVertices + g.rightVertices) →
      Fin (leftColours + rightColours) :=
  fun vertex => (colourBlockSwap leftColours rightColours).symm
    (g.taggedAssignment leftAssignment rightAssignment vertex)

/-- Summing over assignments with opposite sides is summing over opposite shore assignments. -/
theorem GraphCode.sum_oppositeAssignments
    {leftColours rightColours : ℕ}
    {K : Type} [AddCommMonoid K]
    (g : GraphCode)
    (f : (Fin (g.leftVertices + g.rightVertices) →
      Fin (leftColours + rightColours)) → K) :
    (∑ assignment,
      if (∀ vertex,
        colourSide (assignment vertex) = !g.vertexSide vertex) then
        f assignment else 0) =
      ∑ leftAssignment : Fin g.leftVertices → Fin rightColours,
        ∑ rightAssignment : Fin g.rightVertices → Fin leftColours,
          f (g.oppositeTaggedAssignment
            leftAssignment rightAssignment) := by
  classical
  calc
    _ = ∑ assignment : g.OppositeAssignment leftColours rightColours,
          f assignment.val := by
      rw [← Finset.sum_filter]
      rw [← Finset.sum_subtype_eq_sum_filter]
      simp
    _ = ∑ pair : (Fin g.leftVertices → Fin rightColours) ×
          (Fin g.rightVertices → Fin leftColours),
          f (g.oppositeTaggedAssignment pair.1 pair.2) := by
      symm
      exact Fintype.sum_equiv
        ((g.sideAssignmentEquiv).trans
          (g.oppositeSideEquiv leftColours rightColours).symm)
        (fun pair => f (g.oppositeTaggedAssignment pair.1 pair.2))
        (fun assignment => f assignment.val) (by intro pair; rfl)
    _ = _ := by rw [Fintype.sum_prod_type]

/-- The opposite tagged assignment gives left vertices right colours. -/
@[simp] theorem GraphCode.oppositeTaggedAssignment_left
    {leftColours rightColours : ℕ}
    (g : GraphCode)
    (leftAssignment : Fin g.leftVertices → Fin rightColours)
    (rightAssignment : Fin g.rightVertices → Fin leftColours)
    (vertex : Fin g.leftVertices) :
    g.oppositeTaggedAssignment leftAssignment rightAssignment
      (Fin.castAdd g.rightVertices vertex) =
      Fin.natAdd leftColours (leftAssignment vertex) := by
  simp [GraphCode.oppositeTaggedAssignment]

/-- The opposite tagged assignment gives right vertices left colours. -/
@[simp] theorem GraphCode.oppositeTaggedAssignment_right
    {leftColours rightColours : ℕ}
    (g : GraphCode)
    (leftAssignment : Fin g.leftVertices → Fin rightColours)
    (rightAssignment : Fin g.rightVertices → Fin leftColours)
    (vertex : Fin g.rightVertices) :
    g.oppositeTaggedAssignment leftAssignment rightAssignment
      (Fin.natAdd g.leftVertices vertex) =
      Fin.castAdd rightColours (rightAssignment vertex) := by
  simp [GraphCode.oppositeTaggedAssignment]

/-- One public edge in the opposite orientation reads the original
rectangular block with its argument colours at opposite graph shores. -/
theorem GraphCode.oppositeTaggedAssignment_edge
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (g : GraphCode) (h : g.Valid)
    (leftAssignment : Fin g.leftVertices → Fin rightColours)
    (rightAssignment : Fin g.rightVertices → Fin leftColours)
    (edge : Fin g.edges.length) :
    P.symmetricBlockPresentation.interaction.table
        (g.oppositeTaggedAssignment leftAssignment rightAssignment
          ((g.toOrdinaryCode.toGraph (g.toOrdinaryCode_valid h)).src
            (g.edgeEquiv edge)))
        (g.oppositeTaggedAssignment leftAssignment rightAssignment
          ((g.toOrdinaryCode.toGraph (g.toOrdinaryCode_valid h)).dst
            (g.edgeEquiv edge))) =
      P.block
        (rightAssignment ⟨(g.edges.get edge).2, (h edge).2⟩)
        (leftAssignment ⟨(g.edges.get edge).1, (h edge).1⟩) := by
  rw [g.toOrdinaryCode_src h edge, g.toOrdinaryCode_dst h edge,
    g.numberedGraph_src h edge, g.numberedGraph_dst h edge]
  simp only [GraphCode.oppositeTaggedAssignment_left,
    GraphCode.oppositeTaggedAssignment_right]
  simp [Presentation.symmetricBlockPresentation]

/-- The opposite orientation's sum, indexed by the original vertex shores. -/
noncomputable def oppositeBareValue {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput) : P.field.K := by
  classical
  let g := input.val
  let h := Classical.choose input.property
  exact ∑ leftAssignment : Fin g.leftVertices → Fin rightColours,
    ∑ rightAssignment : Fin g.rightVertices → Fin leftColours,
      ∏ edge : Fin g.edges.length,
        P.block
          (rightAssignment ⟨(g.edges.get edge).2, (h edge).2⟩)
          (leftAssignment ⟨(g.edges.get edge).1, (h edge).1⟩)

/-- The value of a plane input with the shores of the symmetric block oriented oppositely. -/
noncomputable def publicOppositeValue {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput) : P.field.K := by
  classical
  let g := input.val
  let h := Classical.choose input.property
  exact ∑ leftAssignment : Fin g.leftVertices → Fin rightColours,
    ∑ rightAssignment : Fin g.rightVertices → Fin leftColours,
      ∏ edge : Fin g.edges.length,
        P.symmetricBlockPresentation.interaction.table
          (g.oppositeTaggedAssignment leftAssignment rightAssignment
            ((g.toOrdinaryCode.toGraph (g.toOrdinaryCode_valid h)).src
              (g.edgeEquiv edge)))
          (g.oppositeTaggedAssignment leftAssignment rightAssignment
            ((g.toOrdinaryCode.toGraph (g.toOrdinaryCode_valid h)).dst
              (g.edgeEquiv edge)))

/-- The public opposite value is the opposite bare value. -/
theorem publicOppositeValue_eq_oppositeBareValue
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput) :
    publicOppositeValue P input = oppositeBareValue P input := by
  classical
  unfold publicOppositeValue oppositeBareValue
  apply Finset.sum_congr rfl
  intro leftAssignment _
  apply Finset.sum_congr rfl
  intro rightAssignment _
  apply Finset.prod_congr rfl
  intro edge _
  exact input.val.oppositeTaggedAssignment_edge P
    (Classical.choose input.property)
    leftAssignment rightAssignment edge

/-- The complementary orientation of the public symmetric block is
the opposite two-sorted sum on the original graph code. -/
theorem orientationValue_opposite_eq_oppositeBareValue
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput) :
    orientationValue P input.toOrdinaryInput
        (fun vertex => !input.val.vertexSide vertex) =
      oppositeBareValue P input := by
  classical
  calc
    orientationValue P input.toOrdinaryInput
        (fun vertex => !input.val.vertexSide vertex) =
      publicOppositeValue P input := by
      let graph := input.toOrdinaryInput.val.toGraph
        (Classical.choose input.toOrdinaryInput.property)
      let f : (Fin (input.val.leftVertices + input.val.rightVertices) →
          Fin (leftColours + rightColours)) → P.field.K :=
        fun assignment =>
          ∏ edge : Fin input.toOrdinaryInput.val.edges.length,
            P.symmetricBlockPresentation.interaction.table
              (assignment (graph.src edge))
              (assignment (graph.dst edge))
      calc
        orientationValue P input.toOrdinaryInput
            (fun vertex => !input.val.vertexSide vertex) =
          ∑ leftAssignment : Fin input.val.leftVertices → Fin rightColours,
            ∑ rightAssignment : Fin input.val.rightVertices → Fin leftColours,
              f (input.val.oppositeTaggedAssignment
                leftAssignment rightAssignment) := by
          change (∑ assignment,
            if (∀ vertex,
              colourSide (assignment vertex) =
                !input.val.vertexSide vertex) then f assignment else 0) = _
          exact input.val.sum_oppositeAssignments f
        _ = publicOppositeValue P input := by
          unfold publicOppositeValue
          apply Finset.sum_congr rfl
          intro leftAssignment _
          apply Finset.sum_congr rfl
          intro rightAssignment _
          symm
          apply Fintype.prod_equiv input.val.edgeEquiv
          intro edge
          rfl
    _ = oppositeBareValue P input :=
      publicOppositeValue_eq_oppositeBareValue P input

/-- The opposite two-sorted sum is the original block evaluated after
swapping the graph shores. The block itself is unchanged. -/
theorem oppositeBareValue_eq_bareValue_swapShores
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput) :
    oppositeBareValue P input = bareValue P input.swapShores := by
  classical
  unfold oppositeBareValue bareValue
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro leftAssignment _
  apply Finset.sum_congr rfl
  intro rightAssignment _
  apply Fintype.prod_equiv input.val.swapShoresEdgeEquiv
  intro edge
  congr 1
  · apply congrArg rightAssignment
    apply Fin.ext
    simpa [PlaneInput.swapShores, GraphCode.swapShoresEdgeEquiv,
      List.get_eq_getElem] using
        (congrArg Prod.fst (input.val.swapShores_get
          (input.val.swapShoresEdgeEquiv edge))).symm
  · apply congrArg leftAssignment
    apply Fin.ext
    simpa [PlaneInput.swapShores, GraphCode.swapShoresEdgeEquiv,
      List.get_eq_getElem] using
        (congrArg Prod.snd (input.val.swapShores_get
          (input.val.swapShoresEdgeEquiv edge))).symm

/-- The complementary public block orientation is the bare value of
the shore-swapped two-sorted input. -/
theorem orientationValue_opposite_eq_bareValue_swapShores
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput) :
    orientationValue P input.toOrdinaryInput
        (fun vertex => !input.val.vertexSide vertex) =
      bareValue P input.swapShores := by
  rw [orientationValue_opposite_eq_oppositeBareValue,
    oppositeBareValue_eq_bareValue_swapShores]

/-- The connected unmarked two-sorted block identity on the official
public plane graph. Both terms are values of valid two-sorted plane
inputs, with the same rectangular block. -/
theorem PlaneInput.symmetricBlock_value_eq_bareValue_add_swapped
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput)
    (hnonempty : 0 < input.val.leftVertices + input.val.rightVertices)
    (hconnected : (input.toOrdinaryInput.val.toGraph
      (Classical.choose input.toOrdinaryInput.property)).Preconnected) :
    SymPlGH.GHStatement.value P.symmetricBlockPresentation
      input.toOrdinaryInput =
      bareValue P input + bareValue P input.swapShores := by
  rw [input.symmetricBlock_value_eq_bareValue_add_reverse P
    hnonempty hconnected,
    orientationValue_opposite_eq_bareValue_swapShores]

end SymPlGH.TwoSorted
