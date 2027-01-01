module

public import SymPlGH.Problem.BoundaryGramDrawing
public import SymPlGH.Problem.BoundaryGraphValue

/-!
# Exact values of boundary Gram graphs

The two graph copies have independent private colourings and one
shared colouring on the seam. Conjugating the second copy's edge
labels conjugates its entire tensor. Projective representatives for
those labels contribute just the product of their scalars.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped Classical Matrix

variable {a b : ℕ} {V E C K : Type} [Fintype V] [Fintype E] [Fintype C] [Field K]

private def joinedBoundary (first second : Fin a → C) : Fin (a+a) → C :=
  Fin.append first (second ∘ Fin.rev)

omit [Fintype V] [Fintype E] [Fintype C] in
private theorem boundaryGramColour_left (x y : Fin a → C) (z : Fin b → C)
    (f g : V → C) (v : Fin a ⊕ (Fin b ⊕ V)) :
    Sum.elim (joinedBoundary x y) (Sum.elim z (Sum.elim f g)) (boundaryGramVertex false v) =
      Sum.elim x (Sum.elim z f) v := by
  rcases v with i | (j | v)
  · simp [boundaryGramVertex,joinedBoundary]
  · rfl
  · rfl

omit [Fintype V] [Fintype E] [Fintype C] in
private theorem boundaryGramColour_right (x y : Fin a → C) (z : Fin b → C)
    (f g : V → C) (v : Fin a ⊕ (Fin b ⊕ V)) :
    Sum.elim (joinedBoundary x y) (Sum.elim z (Sum.elim f g)) (boundaryGramVertex true v) =
      Sum.elim y (Sum.elim z g) v := by
  rcases v with i | (j | v)
  · change Fin.append x (y ∘ Fin.rev) (Fin.natAdd a i.rev) = y i
    rw [Fin.append_right,Function.comp_apply,Fin.rev_rev]
  · rfl
  · rfl

/-- Regard both intervals as exposed before taking their boundary Gram. -/
def splitBoundaryArray (G : MultiGraph (Fin a ⊕ (Fin b ⊕ V)) E)
    (W : E → Matrix C C K) : Matrix (Fin a → C) (Fin b → C) K :=
  fun x z => boundaryGraphValue
    (G.reindex (Equiv.sumAssoc (Fin a) (Fin b) V).symm (Equiv.refl E))
    W (fun _ => 1) (Sum.elim x z)

private theorem splitBoundaryArray_apply
    (G : MultiGraph (Fin a ⊕ (Fin b ⊕ V)) E) (W : E → Matrix C C K)
    (x : Fin a → C) (z : Fin b → C) :
    splitBoundaryArray G W x z =
      ∑ f : V → C, ∏ e, W e (Sum.elim x (Sum.elim z f) (G.src e))
        (Sum.elim x (Sum.elim z f) (G.dst e)) := by
  have colour (f : V → C) (v : Fin a ⊕ (Fin b ⊕ V)) :
      Sum.elim (Sum.elim x z) f ((Equiv.sumAssoc (Fin a) (Fin b) V).symm v) =
        Sum.elim x (Sum.elim z f) v := by
    rcases v with i | (j | v) <;> rfl
  simp only [splitBoundaryArray, boundaryGraphValue, MultiGraph.reindex,
    Equiv.refl_symm, Equiv.refl_apply, Finset.prod_const_one, one_mul, colour]

/-- The value of a boundary Gram graph at a pair of boundary colourings is the sum over shared
    boundary colourings of the product of the two split boundary arrays. -/
theorem boundaryGraphValue_boundaryGramGraph
    (G : MultiGraph (Fin a ⊕ (Fin b ⊕ V)) E)
    (W Z : E → Matrix C C K) (x y : Fin a → C) :
    boundaryGraphValue (boundaryGramGraph G) (Sum.elim W Z) (fun _ => 1)
      (Fin.append x (y ∘ Fin.rev)) =
      ∑ z : Fin b → C, splitBoundaryArray G W x z * splitBoundaryArray G Z y z := by
  change boundaryGraphValue _ _ _ (joinedBoundary x y) = _
  simp only [splitBoundaryArray_apply, boundaryGraphValue, Finset.prod_const_one, one_mul,
    sum_colorings_sum, Fintype.prod_sum_type, boundaryGramGraph, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, boundaryGramColour_left, boundaryGramColour_right, Finset.sum_mul_sum]
  apply Finset.sum_congr (by ext z; simp)
  intro z _
  rfl

/-- Conjugating the edge weights conjugates the split boundary array. -/
theorem splitBoundaryArray_map
    (G : MultiGraph (Fin a ⊕ (Fin b ⊕ V)) E)
    (W : E → Matrix C C K) (conjugate : K →+* K) (x : Fin a → C) (z : Fin b → C) :
    splitBoundaryArray G (fun e => (W e).map conjugate) x z =
      conjugate (splitBoundaryArray G W x z) := by
  simp only [splitBoundaryArray_apply, Matrix.map_apply, map_sum, map_prod]

/-- Projectively conjugate labels multiply the reflected copy by
one known factor. This identity retains the raw graph occurrences. -/
theorem boundaryGraphValue_boundaryGramGraph_conjugate
    (G : MultiGraph (Fin a ⊕ (Fin b ⊕ V)) E)
    (W Z : E → Matrix C C K) (conjugate : K →+* K)
    (factor : E → Kˣ) (labels : ∀ e, Z e = (factor e : K) • (W e).map conjugate)
    (x y : Fin a → C) :
    boundaryGraphValue (boundaryGramGraph G) (Sum.elim W Z) (fun _ => 1)
      (Fin.append x (y ∘ Fin.rev)) =
      (∏ e, (factor e : K)) *
        ∑ z : Fin b → C, splitBoundaryArray G W x z *
          conjugate (splitBoundaryArray G W y z) := by
  rw [boundaryGraphValue_boundaryGramGraph, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have value : splitBoundaryArray G Z y z =
      (∏ e, (factor e : K)) * conjugate (splitBoundaryArray G W y z) := by
    rw [← splitBoundaryArray_map]
    simp only [splitBoundaryArray_apply, labels, Matrix.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib, ← Finset.mul_sum]
  rw [value]
  ring

end SymPlGH
