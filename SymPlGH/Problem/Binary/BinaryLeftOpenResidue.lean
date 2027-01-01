module

public import SymPlGH.Problem.Binary.BinaryLeftOpenGraph
public import PlanarHom.PlanarStretchDegree

/-!
# Residues and parallel binary plane gadgets

Private degrees are unchanged under a parallel join. Only the two
identified terminal degrees add. Numbering the resulting finite graph
therefore keeps the empty interior mark words legal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom PlanarHom.MultiGraph unitInterval
open scoped Classical

/-- The left degree in a graph code is the vertex degree in its multigraph. -/
theorem GraphCode.leftDegree_eq_multigraphDegree (g : GraphCode) (valid : g.Valid)
    (v : Fin g.leftVertices) :
    g.leftDegree v = (toPlanarHomGraph (g.toGraph valid)).degree (.inl v) := by
  classical
  simp [GraphCode.leftDegree, MultiGraph.degree, toPlanarHomGraph, GraphCode.toGraph, Fin.ext_iff]

/-- The right degree in a graph code is the vertex degree in its multigraph. -/
theorem GraphCode.rightDegree_eq_multigraphDegree (g : GraphCode) (valid : g.Valid)
    (v : Fin g.rightVertices) :
    g.rightDegree v = (toPlanarHomGraph (g.toGraph valid)).degree (.inr v) := by
  classical
  simp [GraphCode.rightDegree, MultiGraph.degree, toPlanarHomGraph, GraphCode.toGraph, Fin.ext_iff]

namespace LeftOpenGraph

variable {L R E L' R' E' : Type}

/-- Forget the numbering while retaining the two chosen left ports. -/
def ofCode (g : GraphCode) (valid : g.Valid) (left : Fin g.leftVertices ≃ Fin 2 ⊕ L) :
    LeftOpenGraph L (Fin g.rightVertices) (Fin g.edges.length) where
  left e := left ⟨(g.edges.get e).1, (valid e).1⟩
  right e := ⟨(g.edges.get e).2, (valid e).2⟩

/-- The incidence equivalence of a valid code with two open left vertices. -/
def ofCodeIncidence (g : GraphCode) (valid : g.Valid) (left : Fin g.leftVertices ≃ Fin 2 ⊕ L) :
    IncidenceEquiv (toPlanarHomGraph (g.toGraph valid)) (ofCode g valid left).twoTerminal where
  vertex := (Equiv.sumCongr left (Equiv.refl _)).trans (vertexOrder L _)
  edge := Equiv.refl _
  src_eq _ := rfl
  dst_eq _ := rfl

/-- The two open ports of a code. -/
def codePorts (g : GraphCode) (left : Fin g.leftVertices ≃ Fin 2 ⊕ L) :
    Fin 2 ↪ Fin g.leftVertices ⊕ Fin g.rightVertices :=
  ⟨fun i => Sum.inl (left.symm (.inl i)), fun _ _ h =>
    Sum.inl.inj (left.symm.injective (Sum.inl.inj h))⟩

/-- The two exposed ordered vertices of the official input are an
outer-cofacial terminal pair for the two-terminal operations. -/
theorem ofCode_exists_strip (g : PlaneInput) (left : Fin g.val.leftVertices ≃ Fin 2 ⊕ L)
    (ordered : g.HasOrderedBoundary (codePorts g.val left)) [Finite L] :
    Nonempty (TwoTerminal.StripDrawing
      (ofCode g.val (Classical.choose g.property) left).twoTerminal) := by
  obtain ⟨d, point, curve, portsOnAxis, _⟩ := ordered
  let i := ofCodeIncidence g.val (Classical.choose g.property) left
  have support : ∀ x ∈ d.support, 0 ≤ x.2 := by
    intro x h
    rcases h with (⟨v, rfl⟩ | h)
    · exact point v
    · simp only [Set.mem_iUnion, Set.mem_range] at h
      obtain ⟨e, t, rfl⟩ := h
      by_cases t0 : t = 0
      · rw [t0, d.curve_zero]
        exact point _
      by_cases t1 : t = 1
      · rw [t1, d.curve_one]
        exact point _
      exact (curve e t (PlaneDrawing.inside_of_ne_endpoints t0 t1)).le
  have outer := d.outerCofacial_of_upperHalfPlane support (codePorts g.val left 0)
    (codePorts g.val left 1) (portsOnAxis 0) (portsOnAxis 1)
  have native := (d.outerCofacial_transport_iff i _ _).mpr outer
  have reset (j : Fin 2) : i.vertex (codePorts g.val left j) = Sum.inl (finTwoEquiv j) := by
    change vertexOrder _ _ (.inl (left (left.symm (.inl j)))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  rw [reset 0, reset 1] at native
  exact TwoTerminal.PlanarEdgeGadget.exists_stripDrawing ⟨d.transport i, native⟩

/-- The private vertices obey the unmarked residue law. -/
def Neutral [Fintype E] (G : LeftOpenGraph L R E) (leftOrder rightOrder : ℕ) : Prop :=
  (∀ v : L, leftOrder ∣ G.twoTerminal.degree (.inr (.inl v))) ∧
  (∀ v : R, rightOrder ∣ G.twoTerminal.degree (.inr (.inr v)))

/-- If every private left degree of a valid code is divisible by the left order and every right
    degree by the right order, the left-open graph of the code is neutral. -/
theorem ofCode_neutral (g : GraphCode) (valid : g.Valid) (left : Fin g.leftVertices ≃ Fin 2 ⊕ L)
    (leftOrder rightOrder : ℕ)
    (leftDegrees : ∀ v : L, leftOrder ∣ g.leftDegree (left.symm (.inr v)))
    (rightDegrees : ∀ v, rightOrder ∣ g.rightDegree v) :
    (ofCode g valid left).Neutral leftOrder rightOrder := by
  constructor
  · intro v
    have deg := (ofCodeIncidence g valid left).degree_eq (Sum.inl (left.symm (.inr v)))
    have atV : (ofCodeIncidence g valid left).vertex (.inl (left.symm (.inr v))) =
        Sum.inr (Sum.inl v) := by
      change vertexOrder _ _ (.inl (left (left.symm (.inr v)))) = _
      rw [Equiv.apply_symm_apply]
      rfl
    rw [atV, ← g.leftDegree_eq_multigraphDegree valid] at deg
    rw [deg]
    exact leftDegrees v
  · intro v
    have deg := (ofCodeIncidence g valid left).degree_eq (Sum.inr v)
    change (ofCode g valid left).twoTerminal.degree (.inr (.inr v)) =
      (toPlanarHomGraph (g.toGraph valid)).degree (.inr v) at deg
    rw [deg, ← g.rightDegree_eq_multigraphDegree valid]
    exact rightDegrees v

/-- A parallel composition of left-open graphs has a strip. -/
theorem parallel_exists_strip (G : LeftOpenGraph L R E) (H : LeftOpenGraph L' R' E')
    [Finite L] [Finite R] [Finite E] [Finite L'] [Finite R'] [Finite E']
    (first : TwoTerminal.StripDrawing G.twoTerminal)
    (second : TwoTerminal.StripDrawing H.twoTerminal) :
    Nonempty (TwoTerminal.StripDrawing (G.parallel H).twoTerminal) := by
  let i := G.parallelIncidence H
  let drawing := (first.parallel second).toPlaneDrawing
  have h := (drawing.outerCofacial_transport_iff i (.inl false) (.inl true)).mpr
    (first.parallel second).outerCofacial
  exact TwoTerminal.PlanarEdgeGadget.exists_stripDrawing ⟨drawing.transport i, h⟩

/-- The parallel composition of neutral left-open graphs is neutral. -/
theorem neutral_parallel [Fintype E] [Fintype E'] (G : LeftOpenGraph L R E) (H : LeftOpenGraph L' R' E')
    (leftOrder rightOrder : ℕ) (first : G.Neutral leftOrder rightOrder)
    (second : H.Neutral leftOrder rightOrder) :
    (G.parallel H).Neutral leftOrder rightOrder := by
  let i := G.parallelIncidence H
  constructor
  · rintro (v | v)
    · have deg := i.degree_eq (.inr (.inl (.inl v)))
      change (G.parallel H).twoTerminal.degree (.inr (.inl (.inl v))) = _ at deg
      rw [deg, TwoTerminal.degree_parallel_left]
      exact first.1 v
    · have deg := i.degree_eq (.inr (.inr (.inl v)))
      change (G.parallel H).twoTerminal.degree (.inr (.inl (.inr v))) = _ at deg
      rw [deg, TwoTerminal.degree_parallel_right]
      exact second.1 v
  · rintro (v | v)
    · have deg := i.degree_eq (.inr (.inl (.inr v)))
      change (G.parallel H).twoTerminal.degree (.inr (.inr (.inl v))) = _ at deg
      rw [deg, TwoTerminal.degree_parallel_left]
      exact first.2 v
    · have deg := i.degree_eq (.inr (.inr (.inr v)))
      change (G.parallel H).twoTerminal.degree (.inr (.inr (.inr v))) = _ at deg
      rw [deg, TwoTerminal.degree_parallel_right]
      exact second.2 v

variable [Fintype L] [Fintype R] [Fintype E]

/-- A private left vertex keeps its degree in the code. -/
theorem private_left_degree (G : LeftOpenGraph L R E) (v : L) :
    G.code.leftDegree (leftNumber L (.inr v)) = G.twoTerminal.degree (.inr (.inl v)) :=
  (G.code.leftDegree_eq_multigraphDegree G.code_valid _).trans
    (G.codeIncidence.degree_eq (.inr (.inl v)))

/-- A private right vertex keeps its degree in the code. -/
theorem private_right_degree (G : LeftOpenGraph L R E) (v : R) :
    G.code.rightDegree (Fintype.equivFin R v) = G.twoTerminal.degree (.inr (.inr v)) :=
  (G.code.rightDegree_eq_multigraphDegree G.code_valid _).trans
    (G.codeIncidence.degree_eq (.inr (.inr v)))

variable {l r : ℕ} {P : Presentation l r}

/-- The numbered unmarked binary in the original residue palette. -/
def residueGadget (G : LeftOpenGraph L R E) (palette : ResiduePalette P)
    (drawing : TwoTerminal.StripDrawing G.twoTerminal)
    (neutral : G.Neutral palette.leftOrder palette.rightOrder) :
    ResidueBoundaryGadget palette (fun _ : Fin 2 => false) where
  input := noFieldsInput P (G.planeInput drawing)
  ports := G.ports
  typed := fun _ => rfl
  ordered := G.planeInput_ordered drawing
  legal := by
    constructor
    · intro v inner
      change Fin G.code.leftVertices at v
      change 0 % palette.leftOrder = G.code.leftDegree v % palette.leftOrder
      obtain ⟨x, rfl⟩ := (leftNumber L).surjective v
      rcases x with (i | x)
      · exact (inner ⟨i, rfl⟩).elim
      · have degree := congrArg (· % palette.leftOrder) (G.private_left_degree x)
        exact (Nat.zero_mod _).trans (degree.trans (Nat.mod_eq_zero_of_dvd (neutral.1 x))).symm
    · intro v _
      change Fin G.code.rightVertices at v
      change 0 % palette.rightOrder = G.code.rightDegree v % palette.rightOrder
      obtain ⟨x, rfl⟩ := (Fintype.equivFin R).surjective v
      have degree := congrArg (· % palette.rightOrder) (G.private_right_degree x)
      exact (Nat.zero_mod _).trans (degree.trans (Nat.mod_eq_zero_of_dvd (neutral.2 x))).symm

end LeftOpenGraph
end SymPlGH.TwoSorted
