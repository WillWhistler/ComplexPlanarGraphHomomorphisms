module

public import PlanarHom.Structures

/-!
# The weighted positive classification at a strictly positive matrix

Lemma 19.1, first step: for a nonnegative symmetric
matrix with constant strictly positive diagonal, the weighted
classification of Theorem 2.4 (as
`PlanarHom.Structures.PositiveVertexWeightClass`) gives one aggregated
weight per component. For a strictly positive matrix there is one
component, so the sums of the vertex weights over the identical-row
classes are all equal (`quotientWeight_eq_of_positiveVertexWeightClass`).
The bipartite and zero alternatives are excluded by the diagonal, and
the rank-one side factor has length one after merging identical rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Rectangular

open PlanarHom PlanarHom.Structures PlanarHom.Twins
open scoped Classical

variable {C : Type} [Fintype C]

omit [Fintype C] in
private theorem quotient_pos (M : Matrix C C ℝ) (hM : ∀ i j, M i j = M j i)
    (positive : ∀ i j, 0 < M i j) (x y : Quotient (rowSetoid M)) :
    0 < quotientMatrix M hM x y := by
  induction x using Quotient.inductionOn with
  | h i => induction y using Quotient.inductionOn with
    | h j => exact positive i j

omit [Fintype C] in
private theorem quotient_diag (M : Matrix C C ℝ) (hM : ∀ i j, M i j = M j i) (δ : ℝ)
    (diagonal : ∀ i, M i i = δ) (x : Quotient (rowSetoid M)) :
    quotientMatrix M hM x x = δ := by
  induction x using Quotient.inductionOn with
  | h i => exact diagonal i

/-- **Weighted classification at a strictly positive matrix** (Lemma 19.1):
all identical-row classes carry the same total weight. -/
theorem quotientWeight_eq_of_positiveVertexWeightClass (M : Matrix C C ℝ)
    (hM : ∀ i j, M i j = M j i) (positive : ∀ i j, 0 < M i j) (δ : ℝ)
    (diagonal : ∀ i, M i i = δ) (w : C → ℝ) (classified : PositiveVertexWeightClass M w hM)
    (x y : Quotient (rowSetoid M)) : quotientWeight M w x = quotientWeight M w y := by
  obtain ⟨t, block, _, off, blocks⟩ := classified
  let Q := quotientMatrix M hM
  have sameBlock (a b : Quotient (rowSetoid M)) : block a = block b := by
    by_contra h
    exact (quotient_pos M hM positive a b).ne' (off a b h)
  let r := block x
  let X : {c // block c = r} := ⟨x, rfl⟩
  let Y : {c // block c = r} := ⟨y, (sameBlock y x)⟩
  have allIn (c : Quotient (rowSetoid M)) : block c = r := sameBlock c x
  rcases blocks r with ⟨e, hZ, _⟩ | ⟨k, d, _, a, mass, ρ, ha, _, hρ, e, hQ, hw⟩ |
      ⟨k, l, d, _, _, a, mX, b, mY, ρ, ha, hb, _, _, _, e, hQ, _⟩
  · exact absurd (hZ X X) (quotient_pos M hM positive x x).ne'
  · -- the side factor is constant
    have side (c : {c // block c = r}) : a (e c).1 ^ 2 = δ := by
      have h := hQ c c
      rw [PlanarHom.Boolean.tensor_diag, mul_one, quotient_diag M hM δ diagonal] at h
      rw [h, sq]
    have sideEq (p p' : Fin k) : a p = a p' := by
      obtain ⟨c, hc⟩ := e.surjective (p, (e X).2)
      obtain ⟨c', hc'⟩ := e.surjective (p', (e X).2)
      have h1 := side c
      have h2 := side c'
      rw [hc] at h1
      rw [hc'] at h2
      exact (pow_left_inj₀ (ha p).le (ha p').le two_ne_zero).mp (h1.trans h2.symm)
    -- moving the side index does not change the row
    obtain ⟨Z, hZ⟩ := e.surjective ((e Y).1, (e X).2)
    have rows : ∀ m : Quotient (rowSetoid M), Q x m = Q Z.val m := by
      intro m
      have h1 := hQ X ⟨m, allIn m⟩
      have h2 := hQ Z ⟨m, allIn m⟩
      change Q x m = _ at h1
      change Q Z.val m = _ at h2
      rw [h1, h2, hZ, sideEq (e X).1 (e Y).1]
    have equal : x = Z.val := quotientMatrix_rows_injective M hM (funext rows)
    have sameSide : (e X).1 = (e Y).1 := by
      have : X = Z := Subtype.ext equal
      rw [this, hZ]
    -- the weights read the side index only
    have wx := hw X
    have wy := hw Y
    change quotientWeight M w x = mass (e X).1 at wx
    change quotientWeight M w y = mass (e Y).1 at wy
    rw [wx, wy, sameSide]
  · exfalso
    have h := hQ X X
    rw [PlanarHom.Boolean.tensor_diag, mul_one] at h
    change Q x x = _ at h
    have zero : bipartiteAmplitude a b (e X).1 (e X).1 = 0 := by
      rcases (e X).1 with p | p <;> rfl
    rw [zero] at h
    exact (quotient_pos M hM positive x x).ne' h

end SymPlGH.Structure.Rectangular
