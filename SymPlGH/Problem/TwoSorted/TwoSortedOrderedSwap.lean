module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedSwap
public import SymPlGH.Problem.Binary.BinaryLeftOpenResidue
public import PlanarHom.PlaneDrawingReverse
public import PlanarHom.RankOne

/-!
# Swap the shores of an ordered residue gadget

The edge directions are reversed and the two numbered shores are
exchanged. The drawing keeps the same vertex positions and port
order. Each mark word and incidence degree stays on its old vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom PlanarHom.MultiGraph unitInterval
open scoped Classical

variable {l r n : ℕ} {P : Presentation l r}

/-- The two grade laws follow their corresponding mark palettes. -/
def ResiduePalette.transpose (R : ResiduePalette P) : ResiduePalette P.transpose where
  leftOrder := R.rightOrder
  rightOrder := R.leftOrder
  leftPositive := R.rightPositive
  rightPositive := R.leftPositive
  left_grade := R.right_grade
  right_grade := R.left_grade
  leftGrade_lt := R.rightGrade_lt
  rightGrade_lt := R.leftGrade_lt

/-- The swapped occurrence list assigns the same edge numbers,
with all endpoints reversed and the vertex shores exchanged. -/
def PlaneInput.swapShoresIncidence (input : PlaneInput) :
    IncidenceEquiv (toPlanarHomGraph (input.val.toGraph (Classical.choose input.property))).reverse
      (toPlanarHomGraph (input.swapShores.val.toGraph (Classical.choose input.swapShores.property))) where
  vertex := Equiv.sumComm _ _
  edge := input.val.swapShoresEdgeEquiv
  src_eq e := by
    apply congrArg Sum.inl
    apply Fin.ext
    exact congrArg Prod.fst (input.val.swapShores_get (input.val.swapShoresEdgeEquiv e))
  dst_eq e := by
    apply congrArg Sum.inr
    apply Fin.ext
    exact congrArg Prod.snd (input.val.swapShores_get (input.val.swapShoresEdgeEquiv e))

/-- Ordered vertex pins follow the same original positions. -/
def PlaneInput.swapPorts (input : PlaneInput) (ports : Fin n ↪ ShoreVertices input.val) :
    Fin n ↪ ShoreVertices input.swapShores.val :=
  ports.trans (Equiv.sumComm _ _).toEmbedding

/-- Swapping shores keeps the boundary ordered. -/
theorem PlaneInput.swapShores_ordered (input : PlaneInput) {ports : Fin n ↪ ShoreVertices input.val}
    (ordered : input.HasOrderedBoundary ports) : input.swapShores.HasOrderedBoundary (input.swapPorts ports) := by
  obtain ⟨d, height, curves, axis, order⟩ := ordered
  let e := input.swapShoresIncidence
  let picture := d.reverse.transport e
  refine ⟨picture, ?_, ?_, ?_, ?_⟩
  · intro v
    exact height (e.vertex.symm v)
  · intro f t inside
    exact curves (e.edge.symm f) (unitInterval.symm t) ((MultiGraph.inside_symm_iff t).mpr inside)
  · intro i
    change (d.point (e.vertex.symm (e.vertex (ports i)))).2 = 0
    rw [Equiv.symm_apply_apply]
    exact axis i
  · intro i j ij
    change (d.point (e.vertex.symm (e.vertex (ports i)))).1 <
      (d.point (e.vertex.symm (e.vertex (ports j)))).1
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact order ij

/-- After swapping, left degrees are the old right degrees. -/
theorem PlaneInput.swapShores_degree_left (input : PlaneInput) (v : Fin input.val.rightVertices) :
    input.swapShores.val.leftDegree v = input.val.rightDegree v := by
  have degree := input.swapShoresIncidence.degree_eq (Sum.inr v)
  rw [MultiGraph.degree_reverse] at degree
  exact (GraphCode.leftDegree_eq_multigraphDegree _ (Classical.choose input.swapShores.property) v).trans
    (degree.trans (GraphCode.rightDegree_eq_multigraphDegree _ (Classical.choose input.property) v).symm)

/-- After swapping, right degrees are the old left degrees. -/
theorem PlaneInput.swapShores_degree_right (input : PlaneInput) (v : Fin input.val.leftVertices) :
    input.swapShores.val.rightDegree v = input.val.leftDegree v := by
  have degree := input.swapShoresIncidence.degree_eq (Sum.inl v)
  rw [MultiGraph.degree_reverse] at degree
  exact (GraphCode.rightDegree_eq_multigraphDegree _ (Classical.choose input.swapShores.property) v).trans
    (degree.trans (GraphCode.leftDegree_eq_multigraphDegree _ (Classical.choose input.property) v).symm)

/-- Swapping a sum value negates its shore. -/
@[simp] theorem shoreSide_swap {L R : Type*} (v : L ⊕ R) : shoreSide v.swap = !shoreSide v := by
  cases v <;> rfl

namespace ResidueBoundaryGadget

variable {R : ResiduePalette P} {word reversed : Fin n → Bool}
  (G : ResidueBoundaryGadget R word) (flip : ∀ i, reversed i = !word i)

/-- The original boundary order and the exchanged shore types coexist
with the swapped private residue laws. -/
def swapShores : ResidueBoundaryGadget R.transpose reversed where
  input := G.input.swapShores
  ports := G.input.graph.swapPorts G.ports
  typed := by
    intro i
    change shoreSide (G.ports i).swap = reversed i
    rw [shoreSide_swap, G.typed, flip]
  ordered := G.input.graph.swapShores_ordered G.ordered
  legal := by
    have off (a : ShoreVertices G.input.graph.val)
        (h : a.swap ∉ Set.range (G.input.graph.swapPorts G.ports)) : a ∉ Set.range G.ports := by
      rintro ⟨i, same⟩
      exact h ⟨i, congrArg Sum.swap same⟩
    constructor
    · intro v privateV
      change ((G.input.rightMarks v).map R.right_grade).sum % R.rightOrder =
        G.input.graph.swapShores.val.leftDegree v % R.rightOrder
      exact (G.legal.2 v (off (.inr v) privateV)).trans
        (congrArg (· % R.rightOrder) (G.input.graph.swapShores_degree_left v)).symm
    · intro v privateV
      change ((G.input.leftMarks v).map R.left_grade).sum % R.leftOrder =
        G.input.graph.swapShores.val.rightDegree v % R.leftOrder
      exact (G.legal.1 v (off (.inl v) privateV)).trans
        (congrArg (· % R.leftOrder) (G.input.graph.swapShores_degree_right v)).symm

end ResidueBoundaryGadget
end SymPlGH.TwoSorted
