module

public import SymPlGH.Problem.Native.NativeRailFieldedCurrent
public import SymPlGH.Problem.NativeSeam.NativeSeamAssignmentChart

/-!
# Numeric current equals the sum at the original seam fibre

A piece contributes at most one vertex to any final address
on a given shore. The sum printed by the numbered roster is
therefore precisely the sum over the actual identified vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamGraph

open SymPlGH.TwoSorted.NativeRailPlacement
open scoped BigOperators Classical

variable {l r : ℕ} {P : Presentation l r} {C Wire : Type} {Port : C → Type}
    (A : NativeSeamGraph P Port Wire)

/-- The vertex map of a single piece is injective when that
piece uses distinct wire names at its distinct ports. -/
theorem vertex_injective_of_seams (c : C) (seams : Function.Injective (A.seam c)) :
    Function.Injective (A.vertex c) := by
  intro a b equal
  obtain ⟨x|x,rfl⟩ := (SymPlGH.orderedPortVertexEquiv (A.ports c)).surjective a <;>
    obtain ⟨y|y,rfl⟩ := (SymPlGH.orderedPortVertexEquiv (A.ports c)).surjective b
  · simp only [SymPlGH.orderedPortVertexEquiv_port,vertex_port] at equal
    exact congrArg _ (congrArg Sum.inl (seams (Sum.inl.inj equal)))
  · simp only [SymPlGH.orderedPortVertexEquiv_port,SymPlGH.orderedPortVertexEquiv_private,
      vertex_port,vertex_private] at equal
    exact (Sum.inl_ne_inr equal).elim
  · simp only [SymPlGH.orderedPortVertexEquiv_port,SymPlGH.orderedPortVertexEquiv_private,
      vertex_port,vertex_private] at equal
    exact (Sum.inr_ne_inl equal).elim
  · simp only [SymPlGH.orderedPortVertexEquiv_private,vertex_private] at equal
    exact congrArg _ (congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj equal)).2))

/-- All original vertices whose names denote the one assembled vertex. -/
abbrev CurrentFibre (g : A.Vertex) := {p : (c : C) × A.Local c // A.vertex p.1 p.2 = g}

variable [Fintype C] [Fintype Wire]

private theorem rightAddress_injective (c : C) (seams : Function.Injective (A.seam c)) :
    Function.Injective (A.rightAddress c) := by
  intro a b eq
  have named := congrArg Subtype.val (A.occurrence.rightNumber.injective eq)
  exact Sum.inr.inj (A.vertex_injective_of_seams c seams named)

variable (R : ResiduePalette P)

omit [Fintype Wire] in
private theorem fibreSum {G : Type} [AddCommMonoid G] (v : A.Vertex) (read : ((c : C) × A.Local c) → G) :
    (∑ c, ∑ p : A.Local c, if A.vertex c p = v then read ⟨c,p⟩ else 0) =
      ∑ p : A.CurrentFibre v, read p.val := by
  rw [← Fintype.sum_sigma',← Finset.sum_filter]
  have sums := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset ((c : C) × A.Local c)))
    (p := fun a => A.vertex a.fst a.snd = v) read
  exact (by simpa only [Finset.subtype_univ] using sums.symm)

end SymPlGH.TwoSorted.NativeSeamGraph
