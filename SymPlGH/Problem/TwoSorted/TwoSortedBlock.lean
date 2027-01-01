module

public import SymPlGH.Problem.Two.TwoSorted
public import SymPlGH.Statement.GHDefs
public import SymPlGH.Statement.PlaneGraphRelabel

/-!
# Symmetric block presentation of a two-sorted interaction

For a rectangular block `B`, the symmetric interaction has `B` in its
upper-right corner, `Bᵀ` in its lower-left corner, and zero diagonal
blocks. The two-sorted value is the contribution from assignments with
the specified shore orientation. The full graph-homomorphism value also
includes other orientations.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open scoped Classical

/-- Number the two shores consecutively without changing edge occurrences. -/
def GraphCode.numberedGraph (g : GraphCode) (h : g.Valid) :
    MultiGraph (Fin (g.leftVertices + g.rightVertices))
      (Fin g.edges.length) :=
  (g.toGraph h).relabel finSumFinEquiv (Equiv.refl _)

/-- Each edge of the numbered graph starts at its left endpoint, numbered first. -/
@[simp] theorem GraphCode.numberedGraph_src (g : GraphCode)
    (h : g.Valid) (edge : Fin g.edges.length) :
    (g.numberedGraph h).src edge =
      Fin.castAdd g.rightVertices
        ⟨(g.edges.get edge).1, (h edge).1⟩ := by
  simp [GraphCode.numberedGraph, MultiGraph.relabel,
    GraphCode.toGraph]

/-- Each edge of the numbered graph ends at its right endpoint, numbered after the left vertices. -/
@[simp] theorem GraphCode.numberedGraph_dst (g : GraphCode)
    (h : g.Valid) (edge : Fin g.edges.length) :
    (g.numberedGraph h).dst edge =
      Fin.natAdd g.leftVertices
        ⟨(g.edges.get edge).2, (h edge).2⟩ := by
  simp [GraphCode.numberedGraph, MultiGraph.relabel,
    GraphCode.toGraph]

/-- The numbered graph of a plane input is plane. -/
theorem PlaneInput.numberedGraph_isPlane (input : PlaneInput) :
    (input.val.numberedGraph
      (Classical.choose input.property)).IsPlane :=
  (Classical.choose_spec input.property).relabel
    finSumFinEquiv (Equiv.refl _)

/-- The public one-sorted graph code uses consecutive vertex blocks. -/
def GraphCode.toOrdinaryCode (g : GraphCode) :
    PlanarCounting.Statement.GraphCode where
  vertices := g.leftVertices + g.rightVertices
  edges := g.edges.map fun ends =>
    (ends.1, g.leftVertices + ends.2)

/-- The ordinary code of a valid two-sorted graph code is valid. -/
theorem GraphCode.toOrdinaryCode_valid (g : GraphCode)
    (h : g.Valid) : g.toOrdinaryCode.Valid := by
  intro edge
  dsimp [GraphCode.toOrdinaryCode] at edge ⊢
  have hends := h ⟨edge.val, by simpa using edge.isLt⟩
  simp at *
  omega

/-- Edge positions are unchanged by the public graph-code conversion. -/
def GraphCode.edgeEquiv (g : GraphCode) :
    Fin g.edges.length ≃ Fin g.toOrdinaryCode.edges.length where
  toFun edge := ⟨edge.val,
    by simp [GraphCode.toOrdinaryCode]⟩
  invFun edge := ⟨edge.val,
    by simpa [GraphCode.toOrdinaryCode] using edge.isLt⟩
  left_inv edge := by apply Fin.ext; rfl
  right_inv edge := by apply Fin.ext; rfl

/-- The edge equivalence to the ordinary code preserves edge indices. -/
@[simp] theorem GraphCode.edgeEquiv_val (g : GraphCode)
    (edge : Fin g.edges.length) :
    (g.edgeEquiv edge).val = edge.val := rfl

/-- The ordinary code's graph has the same source at each edge as the numbered two-sorted graph. -/
@[simp] theorem GraphCode.toOrdinaryCode_src (g : GraphCode)
    (h : g.Valid) (edge : Fin g.edges.length) :
    ((g.toOrdinaryCode).toGraph (g.toOrdinaryCode_valid h)).src
      (g.edgeEquiv edge) = (g.numberedGraph h).src edge := by
  apply Fin.ext
  simp [PlanarCounting.Statement.GraphCode.toGraph,
    GraphCode.toOrdinaryCode,
    GraphCode.numberedGraph, GraphCode.toGraph,
    MultiGraph.relabel]
  rfl

/-- The ordinary code's graph has the same target at each edge as the numbered two-sorted graph. -/
@[simp] theorem GraphCode.toOrdinaryCode_dst (g : GraphCode)
    (h : g.Valid) (edge : Fin g.edges.length) :
    ((g.toOrdinaryCode).toGraph (g.toOrdinaryCode_valid h)).dst
      (g.edgeEquiv edge) = (g.numberedGraph h).dst edge := by
  apply Fin.ext
  simp [PlanarCounting.Statement.GraphCode.toGraph,
    GraphCode.toOrdinaryCode,
    GraphCode.numberedGraph, GraphCode.toGraph,
    MultiGraph.relabel]
  rfl

/-- The numbered public graph retains the supplied plane promise. -/
theorem PlaneInput.toOrdinaryCode_plane (input : PlaneInput) :
    ∃ h : input.val.toOrdinaryCode.Valid,
      (input.val.toOrdinaryCode.toGraph h).IsPlane := by
  let g := input.val
  let h : g.Valid := Classical.choose input.property
  let hPublic := g.toOrdinaryCode_valid h
  obtain ⟨drawing⟩ := input.numberedGraph_isPlane
  refine ⟨hPublic, ⟨{
    point := drawing.point
    point_injective := drawing.point_injective
    curve := fun edge => drawing.curve (g.edgeEquiv.symm edge)
    curve_zero := ?_
    curve_one := ?_
    interior_injective := ?_
    interior_avoids := ?_
  }⟩⟩
  · intro edge
    have hsrc :
        (g.toOrdinaryCode.toGraph hPublic).src edge =
          (g.numberedGraph h).src (g.edgeEquiv.symm edge) := by
      simpa only [Equiv.apply_symm_apply] using
        g.toOrdinaryCode_src h (g.edgeEquiv.symm edge)
    rw [hsrc]
    exact drawing.curve_zero _
  · intro edge
    have hdst :
        (g.toOrdinaryCode.toGraph hPublic).dst edge =
          (g.numberedGraph h).dst (g.edgeEquiv.symm edge) := by
      simpa only [Equiv.apply_symm_apply] using
        g.toOrdinaryCode_dst h (g.edgeEquiv.symm edge)
    rw [hdst]
    exact drawing.curve_one _
  · intro edge edge' s t hs ht hcurve
    obtain ⟨heq, hst⟩ := drawing.interior_injective
      (g.edgeEquiv.symm edge) (g.edgeEquiv.symm edge')
      s t hs ht hcurve
    exact ⟨g.edgeEquiv.symm.injective heq, hst⟩
  · intro edge t ht vertex
    exact drawing.interior_avoids (g.edgeEquiv.symm edge) t ht vertex

/-- The official plane-graph input obtained by numbering both shores. -/
noncomputable def PlaneInput.toOrdinaryInput (input : PlaneInput) :
    PlaneGraphInput :=
  ⟨input.val.toOrdinaryCode, input.toOrdinaryCode_plane⟩

/-- The symmetric off-diagonal matrix associated to a rectangular block. -/
def symmetricBlock {K : Type} [Zero K] {leftColours rightColours : ℕ}
    (B : Fin leftColours → Fin rightColours → K) :
    Fin (leftColours + rightColours) →
      Fin (leftColours + rightColours) → K :=
  fun i j =>
    match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inl a, Sum.inr b => B a b
    | Sum.inr b, Sum.inl a => B a b
    | _, _ => 0

/-- The symmetric block matrix of a rectangular block is symmetric. -/
theorem symmetricBlock_symmetric {K : Type} [Zero K]
    {leftColours rightColours : ℕ}
    (B : Fin leftColours → Fin rightColours → K) (i j) :
    symmetricBlock B i j = symmetricBlock B j i := by
  unfold symmetricBlock
  cases hi : finSumFinEquiv.symm i <;>
    cases hj : finSumFinEquiv.symm j <;>
    simp_all

/-- A left-right entry of the symmetric block matrix is the block entry. -/
@[simp] theorem symmetricBlock_left_right {K : Type} [Zero K]
    {leftColours rightColours : ℕ}
    (B : Fin leftColours → Fin rightColours → K)
    (a : Fin leftColours) (b : Fin rightColours) :
    symmetricBlock B (Fin.castAdd rightColours a)
      (Fin.natAdd leftColours b) = B a b := by
  change symmetricBlock B
    (finSumFinEquiv (Sum.inl a))
    (finSumFinEquiv (Sum.inr b)) = B a b
  simp [symmetricBlock]

/-- A right-left entry of the symmetric block matrix is the block entry. -/
@[simp] theorem symmetricBlock_right_left {K : Type} [Zero K]
    {leftColours rightColours : ℕ}
    (B : Fin leftColours → Fin rightColours → K)
    (a : Fin leftColours) (b : Fin rightColours) :
    symmetricBlock B (Fin.natAdd leftColours b)
      (Fin.castAdd rightColours a) = B a b := by
  rw [symmetricBlock_symmetric]
  exact symmetricBlock_left_right B a b

/-- Two left colours give a zero entry of the symmetric block matrix. -/
@[simp] theorem symmetricBlock_left_left {K : Type} [Zero K]
    {leftColours rightColours : ℕ}
    (B : Fin leftColours → Fin rightColours → K)
    (a a' : Fin leftColours) :
    symmetricBlock B (Fin.castAdd rightColours a)
      (Fin.castAdd rightColours a') = 0 := by
  change symmetricBlock B
    (finSumFinEquiv (Sum.inl a))
    (finSumFinEquiv (Sum.inl a')) = 0
  simp [symmetricBlock]

/-- Two right colours give a zero entry of the symmetric block matrix. -/
@[simp] theorem symmetricBlock_right_right {K : Type} [Zero K]
    {leftColours rightColours : ℕ}
    (B : Fin leftColours → Fin rightColours → K)
    (b b' : Fin rightColours) :
    symmetricBlock B (Fin.natAdd leftColours b)
      (Fin.natAdd leftColours b') = 0 := by
  change symmetricBlock B
    (finSumFinEquiv (Sum.inr b))
    (finSumFinEquiv (Sum.inr b')) = 0
  simp [symmetricBlock]

/-- The public symmetric GH presentation of a two-sorted block. -/
def Presentation.symmetricBlockPresentation
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    SymPlGH.GHStatement.Presentation (leftColours + rightColours) where
  field := P.field
  interaction :=
    { table := symmetricBlock P.block
      symmetric := symmetricBlock_symmetric P.block }

/-- The colour sort selected by a state of the symmetric block matrix. -/
def colourSide {leftColours rightColours : ℕ}
    (colour : Fin (leftColours + rightColours)) : Bool :=
  match finSumFinEquiv.symm colour with
  | Sum.inl _ => false
  | Sum.inr _ => true

/-- A left colour lies on the left side. -/
@[simp] theorem colourSide_left {leftColours rightColours : ℕ}
    (colour : Fin leftColours) :
    colourSide (Fin.castAdd rightColours colour) = false := by
  change colourSide (finSumFinEquiv (Sum.inl colour)) = false
  simp [colourSide]

/-- A right colour lies on the right side. -/
@[simp] theorem colourSide_right {leftColours rightColours : ℕ}
    (colour : Fin rightColours) :
    colourSide (Fin.natAdd leftColours colour) = true := by
  change colourSide (finSumFinEquiv (Sum.inr colour)) = true
  simp [colourSide]

/-- A same-sort edge has zero weight in the symmetric block matrix. -/
theorem symmetricBlock_zero_of_sameSide {K : Type} [Zero K]
    {leftColours rightColours : ℕ}
    (B : Fin leftColours → Fin rightColours → K)
    (i j : Fin (leftColours + rightColours))
    (hside : colourSide i = colourSide j) :
    symmetricBlock B i j = 0 := by
  unfold colourSide at hside
  unfold symmetricBlock
  cases hi : finSumFinEquiv.symm i <;>
    cases hj : finSumFinEquiv.symm j <;>
    simp_all

noncomputable def orientationGraph (input : PlaneGraphInput) :
    MultiGraph (Fin input.val.vertices) (Fin input.val.edges.length) :=
  input.val.toGraph (Classical.choose input.property)

/-- The summand in which every vertex is assigned the specified sort. -/
noncomputable def orientationValue {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool) : P.field.K := by
  classical
  exact ∑ assignment : Fin input.val.vertices →
      Fin (leftColours + rightColours),
    if ∀ v, colourSide (assignment v) = side v then
      ∏ edge : Fin input.val.edges.length,
        P.symmetricBlockPresentation.interaction.table
          (assignment ((orientationGraph input).src edge))
          (assignment ((orientationGraph input).dst edge))
    else 0

/-- The ordinary symmetric-block GH value is the sum of all shore
orientations, including independent choices on isolated components. -/
theorem value_eq_sum_orientationValue {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneGraphInput) :
    SymPlGH.GHStatement.value P.symmetricBlockPresentation input =
      ∑ side : Fin input.val.vertices → Bool,
        orientationValue P input side := by
  classical
  unfold SymPlGH.GHStatement.value orientationValue
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro assignment _
  have hcond : ∀ side : Fin input.val.vertices → Bool,
      (∀ v, colourSide (assignment v) = side v) ↔
        side = (fun v => colourSide (assignment v)) := by
    intro side
    constructor
    · intro h
      funext v
      exact (h v).symm
    · intro h v
      simp [h]
  simp_rw [hcond]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-- A sort assignment is proper when every edge joins different sorts. -/
def IsProperSide (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool) : Prop :=
  ∀ edge : Fin input.val.edges.length,
    side ((orientationGraph input).src edge) ≠
      side ((orientationGraph input).dst edge)

/-- The orientation value vanishes when some edge joins vertices on the wrong sides. -/
theorem orientationValue_zero_of_badEdge
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (edge : Fin input.val.edges.length)
    (hbad : side ((orientationGraph input).src edge) =
      side ((orientationGraph input).dst edge)) :
    orientationValue P input side = 0 := by
  classical
  unfold orientationValue
  apply Finset.sum_eq_zero
  intro assignment _
  split_ifs with htyped
  · have hside :
        colourSide (assignment ((orientationGraph input).src edge)) =
          colourSide (assignment ((orientationGraph input).dst edge)) :=
      (htyped _).trans (hbad.trans (htyped _).symm)
    apply Finset.prod_eq_zero (Finset.mem_univ edge)
    exact symmetricBlock_zero_of_sameSide P.block _ _ hside
  · rfl

/-- Terms whose proposed sort assignment violates an edge vanish. -/
theorem value_eq_sum_properOrientations {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneGraphInput) :
    SymPlGH.GHStatement.value P.symmetricBlockPresentation input =
      ∑ side : Fin input.val.vertices → Bool,
        if IsProperSide input side then orientationValue P input side
        else 0 := by
  classical
  rw [value_eq_sum_orientationValue]
  apply Finset.sum_congr rfl
  intro side _
  by_cases hproper : IsProperSide input side
  · simp [hproper]
    rfl
  · have hbad : ∃ edge : Fin input.val.edges.length,
        side ((orientationGraph input).src edge) =
          side ((orientationGraph input).dst edge) := by
      simpa [IsProperSide] using hproper
    obtain ⟨edge, hbad⟩ := hbad
    simp [hproper, orientationValue_zero_of_badEdge P input side edge hbad]
    rfl

end SymPlGH.TwoSorted
