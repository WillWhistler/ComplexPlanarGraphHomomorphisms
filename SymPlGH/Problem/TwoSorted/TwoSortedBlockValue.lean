module

public import SymPlGH.Problem.TwoSorted.TwoSortedBlock

/-!
# The specified shore orientation in the numbered block graph

The two-sorted value is the contribution of assignments that put the
declared left vertices in the left colour block and the declared right
vertices in the right colour block. The edge identity below uses the
actual public one-sorted graph code, including its edge-occurrence
renumbering.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open scoped Classical

/-- The declared sort of each consecutively numbered vertex. -/
def GraphCode.vertexSide (g : GraphCode) :
    Fin (g.leftVertices + g.rightVertices) → Bool :=
  fun vertex =>
    colourSide (leftColours := g.leftVertices)
      (rightColours := g.rightVertices) vertex

/-- Put a pair of shore assignments into the corresponding colour blocks. -/
def GraphCode.taggedAssignment {leftColours rightColours : ℕ}
    (g : GraphCode)
    (leftAssignment : Fin g.leftVertices → Fin leftColours)
    (rightAssignment : Fin g.rightVertices → Fin rightColours) :
    Fin (g.leftVertices + g.rightVertices) →
      Fin (leftColours + rightColours) :=
  fun vertex =>
    match finSumFinEquiv.symm vertex with
    | Sum.inl left => Fin.castAdd rightColours (leftAssignment left)
    | Sum.inr right => Fin.natAdd leftColours (rightAssignment right)

/-- The tagged assignment gives a left vertex its left colour, embedded among the first
    `leftColours` colours. -/
@[simp] theorem GraphCode.taggedAssignment_left
    {leftColours rightColours : ℕ}
    (g : GraphCode)
    (leftAssignment : Fin g.leftVertices → Fin leftColours)
    (rightAssignment : Fin g.rightVertices → Fin rightColours)
    (vertex : Fin g.leftVertices) :
    g.taggedAssignment leftAssignment rightAssignment
      (Fin.castAdd g.rightVertices vertex) =
      Fin.castAdd rightColours (leftAssignment vertex) := by
  change g.taggedAssignment leftAssignment rightAssignment
    (finSumFinEquiv (Sum.inl vertex)) = _
  simp [GraphCode.taggedAssignment]

/-- The tagged assignment gives a right vertex its right colour, shifted by `leftColours`. -/
@[simp] theorem GraphCode.taggedAssignment_right
    {leftColours rightColours : ℕ}
    (g : GraphCode)
    (leftAssignment : Fin g.leftVertices → Fin leftColours)
    (rightAssignment : Fin g.rightVertices → Fin rightColours)
    (vertex : Fin g.rightVertices) :
    g.taggedAssignment leftAssignment rightAssignment
      (Fin.natAdd g.leftVertices vertex) =
      Fin.natAdd leftColours (rightAssignment vertex) := by
  change g.taggedAssignment leftAssignment rightAssignment
    (finSumFinEquiv (Sum.inr vertex)) = _
  simp [GraphCode.taggedAssignment]

/-- The tagged assignment puts every vertex on its declared side. -/
theorem GraphCode.taggedAssignment_side
    {leftColours rightColours : ℕ}
    (g : GraphCode)
    (leftAssignment : Fin g.leftVertices → Fin leftColours)
    (rightAssignment : Fin g.rightVertices → Fin rightColours) :
    ∀ vertex,
      colourSide (g.taggedAssignment leftAssignment rightAssignment
        vertex) = g.vertexSide vertex := by
  intro vertex
  cases hvertex : finSumFinEquiv.symm vertex with
  | inl left =>
      have heq : vertex = Fin.castAdd g.rightVertices left := by
        have := finSumFinEquiv.apply_symm_apply vertex
        rw [hvertex] at this
        exact this.symm
      subst vertex
      simp [GraphCode.vertexSide, colourSide]
  | inr right =>
      have heq : vertex = Fin.natAdd g.leftVertices right := by
        have := finSumFinEquiv.apply_symm_apply vertex
        rw [hvertex] at this
        exact this.symm
      subst vertex
      simp [GraphCode.vertexSide, colourSide]

/-- A colour is on the left side exactly when its index is below the number of left colours. -/
theorem colourSide_eq_false_iff_lt
    {leftColours rightColours : ℕ}
    (colour : Fin (leftColours + rightColours)) :
    colourSide colour = false ↔ colour.val < leftColours := by
  cases hcolour : finSumFinEquiv.symm colour with
  | inl left =>
      have heq : colour = Fin.castAdd rightColours left := by
        have := finSumFinEquiv.apply_symm_apply colour
        rw [hcolour] at this
        exact this.symm
      subst colour
      simp [colourSide]
  | inr right =>
      have heq : colour = Fin.natAdd leftColours right := by
        have := finSumFinEquiv.apply_symm_apply colour
        rw [hcolour] at this
        exact this.symm
      subst colour
      simp [colourSide]

/-- A colour is on the right side exactly when its index is at least the number of left colours. -/
theorem colourSide_eq_true_iff_ge
    {leftColours rightColours : ℕ}
    (colour : Fin (leftColours + rightColours)) :
    colourSide colour = true ↔ leftColours ≤ colour.val := by
  constructor
  · intro htrue
    by_contra hnot
    have hfalse :=
      (colourSide_eq_false_iff_lt colour).2 (Nat.lt_of_not_ge hnot)
    simp [hfalse] at htrue
  · intro hge
    cases hside : colourSide colour with
    | false =>
        have hlt := (colourSide_eq_false_iff_lt colour).1 hside
        omega
    | true => rfl

/-- One public graph edge reads the original ordered block entry. -/
theorem GraphCode.taggedAssignment_edge
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (g : GraphCode) (h : g.Valid)
    (leftAssignment : Fin g.leftVertices → Fin leftColours)
    (rightAssignment : Fin g.rightVertices → Fin rightColours)
    (edge : Fin g.edges.length) :
    P.symmetricBlockPresentation.interaction.table
        (g.taggedAssignment leftAssignment rightAssignment
          ((g.toOrdinaryCode.toGraph (g.toOrdinaryCode_valid h)).src
            (g.edgeEquiv edge)))
        (g.taggedAssignment leftAssignment rightAssignment
          ((g.toOrdinaryCode.toGraph (g.toOrdinaryCode_valid h)).dst
            (g.edgeEquiv edge))) =
      P.block
        (leftAssignment ⟨(g.edges.get edge).1, (h edge).1⟩)
        (rightAssignment ⟨(g.edges.get edge).2, (h edge).2⟩) := by
  rw [g.toOrdinaryCode_src h edge, g.toOrdinaryCode_dst h edge,
    g.numberedGraph_src h edge, g.numberedGraph_dst h edge]
  simp only [GraphCode.taggedAssignment_left,
    GraphCode.taggedAssignment_right]
  simp [Presentation.symmetricBlockPresentation]

/-- The fixed-orientation public block sum. The edge equivalence
keeps each occurrence once, including repeated edges. -/
noncomputable def publicTaggedValue {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput) : P.field.K := by
  classical
  let g := input.val
  let h := Classical.choose input.property
  exact ∑ leftAssignment : Fin g.leftVertices → Fin leftColours,
    ∑ rightAssignment : Fin g.rightVertices → Fin rightColours,
      ∏ edge : Fin g.edges.length,
        P.symmetricBlockPresentation.interaction.table
          (g.taggedAssignment leftAssignment rightAssignment
            ((g.toOrdinaryCode.toGraph (g.toOrdinaryCode_valid h)).src
              (g.edgeEquiv edge)))
          (g.taggedAssignment leftAssignment rightAssignment
            ((g.toOrdinaryCode.toGraph (g.toOrdinaryCode_valid h)).dst
              (g.edgeEquiv edge)))

/-- The public tagged value is the bare value. -/
theorem publicTaggedValue_eq_bareValue {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput) :
    publicTaggedValue P input = bareValue P input := by
  classical
  unfold publicTaggedValue bareValue
  apply Finset.sum_congr rfl
  intro leftAssignment _
  apply Finset.sum_congr rfl
  intro rightAssignment _
  apply Finset.prod_congr rfl
  intro edge _
  exact input.val.taggedAssignment_edge P
    (Classical.choose input.property)
    leftAssignment rightAssignment edge

/-- Assignments of the public block graph respecting the declared shores. -/
abbrev GraphCode.SideAssignment (g : GraphCode)
    (leftColours rightColours : ℕ) :=
  {assignment : Fin (g.leftVertices + g.rightVertices) →
      Fin (leftColours + rightColours) //
    ∀ vertex, colourSide (assignment vertex) = g.vertexSide vertex}

def GraphCode.leftOfSideAssignment
    {leftColours rightColours : ℕ}
    (g : GraphCode) (assignment : g.SideAssignment leftColours rightColours) :
    Fin g.leftVertices → Fin leftColours := by
  intro vertex
  have hside : colourSide
      (assignment.val (Fin.castAdd g.rightVertices vertex)) = false := by
    simpa [GraphCode.vertexSide] using
      assignment.property (Fin.castAdd g.rightVertices vertex)
  exact ⟨(assignment.val (Fin.castAdd g.rightVertices vertex)).val,
    (colourSide_eq_false_iff_lt _).1 hside⟩

def GraphCode.rightOfSideAssignment
    {leftColours rightColours : ℕ}
    (g : GraphCode) (assignment : g.SideAssignment leftColours rightColours) :
    Fin g.rightVertices → Fin rightColours := by
  intro vertex
  have hside : colourSide
      (assignment.val (Fin.natAdd g.leftVertices vertex)) = true := by
    simpa [GraphCode.vertexSide] using
      assignment.property (Fin.natAdd g.leftVertices vertex)
  have hge := (colourSide_eq_true_iff_ge _).1 hside
  exact ⟨(assignment.val (Fin.natAdd g.leftVertices vertex)).val -
      leftColours, by
    have hlt := (assignment.val
      (Fin.natAdd g.leftVertices vertex)).isLt
    omega⟩

/-- A pair of shore assignments is exactly a public block assignment
whose colours respect the specified shore orientation. -/
noncomputable def GraphCode.sideAssignmentEquiv
    {leftColours rightColours : ℕ} (g : GraphCode) :
    ((Fin g.leftVertices → Fin leftColours) ×
      (Fin g.rightVertices → Fin rightColours)) ≃
      g.SideAssignment leftColours rightColours where
  toFun pair :=
    ⟨g.taggedAssignment pair.1 pair.2,
      g.taggedAssignment_side pair.1 pair.2⟩
  invFun assignment :=
    (g.leftOfSideAssignment assignment,
      g.rightOfSideAssignment assignment)
  left_inv pair := by
    cases pair with
    | mk leftAssignment rightAssignment =>
        apply Prod.ext
        · funext vertex
          apply Fin.ext
          simp [GraphCode.leftOfSideAssignment]
        · funext vertex
          apply Fin.ext
          simp [GraphCode.rightOfSideAssignment]
  right_inv assignment := by
    apply Subtype.ext
    funext vertex
    cases hvertex : finSumFinEquiv.symm vertex with
    | inl left =>
        have heq : vertex = Fin.castAdd g.rightVertices left := by
          have := finSumFinEquiv.apply_symm_apply vertex
          rw [hvertex] at this
          exact this.symm
        subst vertex
        change g.taggedAssignment
            (g.leftOfSideAssignment assignment)
            (g.rightOfSideAssignment assignment)
            (Fin.castAdd g.rightVertices left) =
          assignment.val (Fin.castAdd g.rightVertices left)
        rw [g.taggedAssignment_left]
        apply Fin.ext
        rfl
    | inr right =>
        have heq : vertex = Fin.natAdd g.leftVertices right := by
          have := finSumFinEquiv.apply_symm_apply vertex
          rw [hvertex] at this
          exact this.symm
        subst vertex
        change g.taggedAssignment
            (g.leftOfSideAssignment assignment)
            (g.rightOfSideAssignment assignment)
            (Fin.natAdd g.leftVertices right) =
          assignment.val (Fin.natAdd g.leftVertices right)
        rw [g.taggedAssignment_right]
        apply Fin.ext
        have hside := assignment.property
          (Fin.natAdd g.leftVertices right)
        have hge : leftColours ≤
            (assignment.val (Fin.natAdd g.leftVertices right)).val := by
          exact (colourSide_eq_true_iff_ge _).1
            (by simpa [GraphCode.vertexSide] using hside)
        simp only [GraphCode.rightOfSideAssignment,
          Fin.val_natAdd]
        omega

/-- A sum over shore-typed assignments of all vertices equals a sum over separate left and right
    assignments. -/
theorem GraphCode.sum_typedAssignments
    {leftColours rightColours : ℕ}
    {K : Type} [AddCommMonoid K]
    (g : GraphCode)
    (f : (Fin (g.leftVertices + g.rightVertices) →
      Fin (leftColours + rightColours)) → K) :
    (∑ assignment,
      if (∀ vertex,
        colourSide (assignment vertex) = g.vertexSide vertex) then
        f assignment else 0) =
      ∑ leftAssignment : Fin g.leftVertices → Fin leftColours,
        ∑ rightAssignment : Fin g.rightVertices → Fin rightColours,
          f (g.taggedAssignment leftAssignment rightAssignment) := by
  classical
  calc
    _ = ∑ assignment : g.SideAssignment leftColours rightColours,
          f assignment.val := by
      rw [← Finset.sum_filter]
      rw [← Finset.sum_subtype_eq_sum_filter]
      simp
    _ = ∑ pair : (Fin g.leftVertices → Fin leftColours) ×
          (Fin g.rightVertices → Fin rightColours),
          f (g.taggedAssignment pair.1 pair.2) := by
      symm
      exact Fintype.sum_equiv (g.sideAssignmentEquiv)
        (fun pair => f (g.taggedAssignment pair.1 pair.2))
        (fun assignment => f assignment.val) (by intro pair; rfl)
    _ = _ := by rw [Fintype.sum_prod_type]

/-- The specified shore orientation of the official block-matrix GH
instance is exactly the two-sorted value. -/
theorem orientationValue_declared_eq_bareValue
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput) :
    orientationValue P input.toOrdinaryInput
        input.val.vertexSide = bareValue P input := by
  classical
  calc
    orientationValue P input.toOrdinaryInput
        input.val.vertexSide = publicTaggedValue P input := by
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
            input.val.vertexSide =
          ∑ leftAssignment : Fin input.val.leftVertices → Fin leftColours,
            ∑ rightAssignment : Fin input.val.rightVertices → Fin rightColours,
              f (input.val.taggedAssignment
                leftAssignment rightAssignment) := by
          change (∑ assignment,
            if (∀ vertex,
              colourSide (assignment vertex) =
                input.val.vertexSide vertex) then f assignment else 0) = _
          exact input.val.sum_typedAssignments f
        _ = publicTaggedValue P input := by
          unfold publicTaggedValue
          apply Finset.sum_congr rfl
          intro leftAssignment _
          apply Finset.sum_congr rfl
          intro rightAssignment _
          symm
          apply Fintype.prod_equiv input.val.edgeEquiv
          intro edge
          rfl
    _ = bareValue P input := publicTaggedValue_eq_bareValue P input

/-- The declared sides of a plane input form a proper 2-colouring. -/
theorem PlaneInput.declaredSide_proper (input : PlaneInput) :
    IsProperSide input.toOrdinaryInput input.val.vertexSide := by
  intro edge
  let g := input.val
  let h : g.Valid := Classical.choose input.property
  let originalEdge := g.edgeEquiv.symm edge
  have hEdge : g.edgeEquiv originalEdge = edge := by
    dsimp [originalEdge]
    exact g.edgeEquiv.apply_symm_apply edge
  have hsrc :
      (g.toOrdinaryCode.toGraph (g.toOrdinaryCode_valid h)).src edge =
        (g.numberedGraph h).src originalEdge := by
    simpa only [hEdge] using
      g.toOrdinaryCode_src h originalEdge
  have hdst :
      (g.toOrdinaryCode.toGraph (g.toOrdinaryCode_valid h)).dst edge =
        (g.numberedGraph h).dst originalEdge := by
    simpa only [hEdge] using
      g.toOrdinaryCode_dst h originalEdge
  change g.vertexSide
      ((g.toOrdinaryCode.toGraph (g.toOrdinaryCode_valid h)).src edge) ≠
    g.vertexSide
      ((g.toOrdinaryCode.toGraph (g.toOrdinaryCode_valid h)).dst edge)
  rw [hsrc, hdst, g.numberedGraph_src h originalEdge,
    g.numberedGraph_dst h originalEdge]
  change colourSide (Fin.castAdd g.rightVertices
      ⟨(g.edges.get originalEdge).1, (h originalEdge).1⟩) ≠
    colourSide (Fin.natAdd g.leftVertices
      ⟨(g.edges.get originalEdge).2, (h originalEdge).2⟩)
  rw [colourSide_left, colourSide_right]
  decide

end SymPlGH.TwoSorted
