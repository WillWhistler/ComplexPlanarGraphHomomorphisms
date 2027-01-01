module

public import SymPlGH.Hardness.Sorted.PumpOneOps

/-!
# The plane box: the two halves of the annulus of `Φ`

Section 28: this is a plane annulus (Section 26). Write `w_cd(r) = K(r,c) conj K(r,d)` for the ratio vectors. The
entries of `Φ` are
`Φ(X)(r,r') = q⁻³ ∑_{c,d} w_cd(r) conj w_cd(r') W(c,d)` with
`W(c,d) = ∑_{s,s'} conj w_cd(s) X(s,s') w_cd(s')`. Both steps have the
same plane shape, the **box**: a two-mark piece `X` at marks `u, v`,
both joined by bundles to two new marks `p₁, p₂` of the other shore,

  `box(X)(p₁,p₂) = ∑_{u,v} X(u,v) E(u,p₁)^{a₁} E(u,p₂)^{a₂} E(v,p₁)^{b₁} E(v,p₂)^{b₂}`.

It is plane with `p₁, p₂` on the outer face: the cycle `p₁ u p₂ v`
bounds the face holding `X`. As ordered operations: the cherry at `p₁`
(two bundles from `p₁`, a gathering of two edges) is joined along the
interval `(u, v)` to the product of `X` with the cherry at `p₂` (side by
side, then two gatherings of adjacent marks). The conjugate edges are
bundles of `h - 1` parallel edges, as everywhere in Pump.

* `edge`, `mem_edge`, `edge_apply`: a bundle between marks of opposite
  shores, in either order.
* `mem_cherry`, `mem_cherryX`: the two pieces.
* `box`, `mem_box`: the box is a sorted tensor with both new marks on
  the other shore.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.PumpOne

open PlanarHom SymPlGH SymPlGH.FiniteType
open scoped BigOperators Classical

variable {L R K : Type} [Fintype L] [Fintype R] [Field K] (B : Matrix L R K)

omit [Fintype L] [Fintype R] in
/-- The double table is symmetric. -/
theorem doubleTable_symm (u v : L ⊕ R) : doubleTable B u v = doubleTable B v u := by
  rcases u with x | y <;> rcases v with x' | y' <;> simp [doubleTable]

/-- A bundle of `k` edges from a mark of shore `σ` to a mark of the
other shore. -/
def edge (σ : Fin 2) (k : ℕ) : (Fin 2 → L ⊕ R) → K :=
  fun p => if σ = 0 then edgePow B k p else edgePow B k (p ∘ Fin.rev)

/-- The edge from shore one is the reversed edge power. -/
theorem edge_one (k : ℕ) : edge B 1 k = fun p => edgePow B k (p ∘ Fin.rev) := by
  funext p; simp [edge]

/-- The edge from shore zero with exponent `k` is the edge power. -/
theorem edge_zero (k : ℕ) : edge B 0 k = edgePow B k := by
  funext p; simp [edge]

/-- Every shore edge is a sorted marked tensor. -/
theorem mem_edge (σ : Fin 2) (k : ℕ) : edge B σ k ∈ sortedMarkedTensors B ![σ, 1 - σ] := by
  rcases Fin.exists_fin_two.mp ⟨σ, rfl⟩ with h | h <;> subst h
  · have e : (![(0 : Fin 2), 1 - 0] : Fin 2 → Fin 2) = ![0, 1] := by
      funext i; fin_cases i <;> rfl
    rw [e, edge_zero]
    exact mem_edgePow B k
  · have e : (![(1 : Fin 2), 1 - 1] : Fin 2 → Fin 2) ∘ Fin.rev = ![0, 1] := by
      funext i; fin_cases i <;> rfl
    rw [edge_one]
    exact mem_reflect B (w := ![(1 : Fin 2), 1 - 1]) (f := edgePow B k) (by rw [e]; exact mem_edgePow B k)

/-- The shore edge is the `k`-th power of the double table across the two shores and zero
    otherwise. -/
theorem edge_apply (σ : Fin 2) (k : ℕ) (u p : L ⊕ R) :
    edge B σ k ![u, p] =
      if shoreOf u = σ ∧ shoreOf p = 1 - σ then doubleTable B u p ^ k else 0 := by
  rcases Fin.exists_fin_two.mp ⟨σ, rfl⟩ with h | h <;> subst h
  · rw [edge_zero, edgePow_eq]
    simp
  · rw [edge_one]
    have hrev : (![u, p] ∘ Fin.rev : Fin 2 → L ⊕ R) = ![p, u] := by
      funext i; fin_cases i <;> rfl
    simp only [hrev, edgePow_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [doubleTable_symm B p u]
    have e : (1 : Fin 2) - 1 = 0 := rfl
    rw [e]
    by_cases h1 : shoreOf u = 1 <;> by_cases h2 : shoreOf p = 0 <;> simp [h1, h2]

/-- **The cherry**: marks `(v, u, p)`, bundles `u–p` of `k₁` and `v–p`
of `k₂` edges. -/
theorem mem_cherry (σ : Fin 2) (k₁ k₂ : ℕ) :
    (fun q : Fin 3 → L ⊕ R => edge B σ k₁ ![q 1, q 2] * edge B σ k₂ ![q 0, q 2]) ∈
      sortedMarkedTensors B ![σ, σ, 1 - σ] := by
  have h1 := mem_juxtaposeRev B (mem_edge B σ k₁) (mem_edge B σ k₂)
  have e2 : (![σ, σ, 1 - σ, 1 - σ] ∘ finRotate 4 : Fin 4 → Fin 2) =
      Fin.append ![σ, 1 - σ] (fun j => (![σ, 1 - σ] : Fin 2 → Fin 2) j.rev) := by
    funext i; fin_cases i <;> rfl
  have h2 := mem_rotate B (a := 2) (w := ![σ, σ, 1 - σ, 1 - σ]) (by rw [e2]; exact h1)
  have e3 : (![σ, σ, 1 - σ] ∘ gatherMap 2 1 : Fin 4 → Fin 2) = ![σ, σ, 1 - σ, 1 - σ] := by
    funext i; fin_cases i <;> rfl
  have h3 := mem_gather B (a := 2) (b := 1) (w := ![σ, σ, 1 - σ]) (by rw [e3]; exact h2)
  convert h3 using 1
  funext q
  congr 1

/-- **The cherry with the piece `X`**: marks `(p, u, v)`, value
`X(u,v) E(u,p)^{k₁} E(v,p)^{k₂}`. -/
theorem mem_cherryX (σ : Fin 2) (k₁ k₂ : ℕ) {X : (Fin 2 → L ⊕ R) → K}
    (hX : X ∈ sortedMarkedTensors B ![σ, σ]) :
    (fun q : Fin 3 → L ⊕ R => X ![q 1, q 2] * (edge B σ k₁ ![q 1, q 0] * edge B σ k₂ ![q 2, q 0])) ∈
      sortedMarkedTensors B ![1 - σ, σ, σ] := by
  -- the cherry with marks `(u, p, v)`
  have c0 := mem_cherry B σ k₁ k₂
  have e1 : (![σ, 1 - σ, σ] ∘ finRotate 3 : Fin 3 → Fin 2) = ![1 - σ, σ, σ] := by
    funext i; fin_cases i <;> rfl
  have e1' : (![1 - σ, σ, σ] ∘ finRotate 3 : Fin 3 → Fin 2) = ![σ, σ, 1 - σ] := by
    funext i; fin_cases i <;> rfl
  have c1 := mem_rotate B (a := 1) (w := ![1 - σ, σ, σ]) (by rw [e1']; exact c0)
  have c2 := mem_rotate B (a := 1) (w := ![σ, 1 - σ, σ]) (by rw [e1]; exact c1)
  -- side by side with `X`
  have j := mem_juxtaposeRev B hX c2
  have w1 : (![1 - σ, σ, σ, σ, σ] ∘ finRotate 5 : Fin 5 → Fin 2) = ![σ, σ, σ, σ, 1 - σ] := by
    funext i; fin_cases i <;> rfl
  have w0 : (![σ, σ, σ, σ, 1 - σ] ∘ finRotate 5 : Fin 5 → Fin 2) =
      Fin.append ![σ, σ] (fun j => (![σ, 1 - σ, σ] : Fin 3 → Fin 2) j.rev) := by
    funext i; fin_cases i <;> rfl
  have r1 := mem_rotate B (a := 3) (w := ![σ, σ, σ, σ, 1 - σ]) (by rw [w0]; exact j)
  have r2 := mem_rotate B (a := 3) (w := ![1 - σ, σ, σ, σ, σ]) (by rw [w1]; exact r1)
  have g1w : (![1 - σ, σ, σ, σ] ∘ gatherMap 3 1 : Fin 5 → Fin 2) = ![1 - σ, σ, σ, σ, σ] := by
    funext i; fin_cases i <;> rfl
  have g1 := mem_gather B (a := 3) (b := 1) (w := ![1 - σ, σ, σ, σ]) (by rw [g1w]; exact r2)
  have r3w : (![σ, 1 - σ, σ, σ] ∘ finRotate 4 : Fin 4 → Fin 2) = ![1 - σ, σ, σ, σ] := by
    funext i; fin_cases i <;> rfl
  have r3 := mem_rotate B (a := 2) (w := ![σ, 1 - σ, σ, σ]) (by rw [r3w]; exact g1)
  have g2w : (![σ, 1 - σ, σ] ∘ gatherMap 2 1 : Fin 4 → Fin 2) = ![σ, 1 - σ, σ, σ] := by
    funext i; fin_cases i <;> rfl
  have g2 := mem_gather B (a := 2) (b := 1) (w := ![σ, 1 - σ, σ]) (by rw [g2w]; exact r3)
  have r4w : (![σ, σ, 1 - σ] ∘ finRotate 3 : Fin 3 → Fin 2) = ![σ, 1 - σ, σ] := by
    funext i; fin_cases i <;> rfl
  have r4 := mem_rotate B (a := 1) (w := ![σ, σ, 1 - σ]) (by rw [r4w]; exact g2)
  have r5 := mem_rotate B (a := 1) (w := ![1 - σ, σ, σ]) (by rw [e1']; exact r4)
  convert r5 using 1
  funext q
  congr 1
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **The box** of a two-mark piece `X` at marks of shore `σ`: both
marks joined by bundles to two new marks of the other shore. -/
def box (σ : Fin 2) (a₁ a₂ b₁ b₂ : ℕ) (X : (Fin 2 → L ⊕ R) → K) (p : Fin 2 → L ⊕ R) : K :=
  ∑ z : Fin 2 → L ⊕ R, (edge B σ b₁ ![z 1, p 0] * edge B σ a₁ ![z 0, p 0]) *
    (X ![z 0, z 1] * (edge B σ a₂ ![z 0, p 1] * edge B σ b₂ ![z 1, p 1]))

/-- **The box is plane** with both new marks on the outer face. -/
theorem mem_box (σ : Fin 2) (a₁ a₂ b₁ b₂ : ℕ) {X : (Fin 2 → L ⊕ R) → K}
    (hX : X ∈ sortedMarkedTensors B ![σ, σ]) :
    box B σ a₁ a₂ b₁ b₂ X ∈ sortedMarkedTensors B ![1 - σ, 1 - σ] := by
  have c0 := mem_cherry B σ b₁ a₁
  have e1' : (![1 - σ, σ, σ] ∘ finRotate 3 : Fin 3 → Fin 2) = ![σ, σ, 1 - σ] := by
    funext i; fin_cases i <;> rfl
  have f1 := mem_rotate B (a := 1) (w := ![1 - σ, σ, σ]) (by rw [e1']; exact c0)
  have f2 := mem_cherryX B σ a₂ b₂ hX
  have s := mem_joinSeam B (a := 1) (b := 2) (c := 1) (u := ![1 - σ, σ, σ]) (v := ![1 - σ, σ, σ])
    (fun j => by fin_cases j <;> rfl) f1 f2
  have w : boundarySeamWord (a := 1) (b := 2) (c := 1) (![1 - σ, σ, σ] : Fin 3 → Fin 2)
      ![1 - σ, σ, σ] = ![1 - σ, 1 - σ] := by
    funext i; fin_cases i <;> rfl
  rw [w] at s
  convert s using 1
  funext p
  simp only [box, boundarySeamContraction]
  refine Finset.sum_congr rfl fun z _ => ?_
  rfl

end SymPlGH.Hardness.Sorted.PumpOne
