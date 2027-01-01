module

public import SymPlGH.Paper.WeightedPartsPrinted

/-!
# Finite type of `Ψ` and of its two-power part (Theorem 11.1(b))

* `gadgetInstanceValue`: the value of a gadget of a weighted Hadamard matrix with
  the matrix `M`, at the indices of its terminals.
* `TwinnedHadamardBlock.sidedClassValue_factor`: the value on twin classes of a
  gadget of `Ψ` separates into the value of the gadget of the odd part at the odd
  coordinates of the terminals and of the two-power part at their two-power
  coordinates (Lemma 11.2, with terminals).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement
open scoped BigOperators Classical

/-- **The value of a gadget of a weighted Hadamard matrix** with the matrix `M`:
the graph `G` with the sides `sort`, the weight `w v` at the inner vertex `v`, at
the indices `αT` of the terminals. -/
def gadgetInstanceValue {k p : ℕ} (M : Matrix (Fin k) (Fin k) Qbar) {V E : Type} [Fintype V]
    [Fintype E] (G : MultiGraph (Fin p ⊕ V) E) (sort : Fin p ⊕ V → Fin 2) (w : V → Fin k → Qbar)
    (αT : Fin p → Fin k) : Qbar :=
  ∑ α : V → Fin k, (∏ v, w v (α v)) *
    ∏ e, readSides M (sort (G.src e)) (sort (G.dst e)) (Sum.elim αT α (G.src e))
      (Sum.elim αT α (G.dst e))

namespace TwinnedHadamardBlock

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock Ψ)

/-- The Hadamard factor on an edge splits into the two factors. -/
theorem sideRead_split {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar)
    (Cm : Matrix (Fin n) (Fin n) Qbar) (row column : Fin T.order ≃ Fin m × Fin n)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (s s' : Fin 2) (a b : Fin T.order) :
    T.sideRead s s' a b =
      readSides χ s s' ((if s = 0 then row else column) a).1 ((if s' = 0 then row else column) b).1 *
      readSides Cm s s' ((if s = 0 then row else column) a).2 ((if s' = 0 then row else column) b).2 := by
  unfold sideRead readSides
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  by_cases h1 : s = 0 ∧ s' = 1
  · obtain ⟨rfl, rfl⟩ := h1
    simp [h10, tensor]
  · by_cases h2 : s = 1 ∧ s' = 0
    · obtain ⟨rfl, rfl⟩ := h2
      simp [h10, tensor]
    · simp [h1, h2]

/-- **The value on twin classes separates** (Lemma 11.2): with the Hadamard factor
`χ ⊗ C` and the moments in product form on both sides, the value on twin classes
of a gadget with sides at the classes `γ` of its terminals is the product over the
inner vertices of the numbers of their degrees, times the value of the gadget of the
odd part at the odd coordinates of `γ`, times the value of the gadget of the
two-power part at the two-power coordinates. -/
theorem sidedClassValue_factor {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar)
    (Cm : Matrix (Fin n) (Fin n) Qbar) (row column : Fin T.order ≃ Fin m × Fin n)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (c c' : ℕ → Qbar) (g g' : ℕ → Fin m → Qbar) (f f' : ℕ → Fin n → Qbar)
    (left : ∀ d a b, T.sideMoment 0 (row.symm (a, b)) d = c d * g d a * f d b)
    (right : ∀ d a b, T.sideMoment 1 (column.symm (a, b)) d = c' d * g' d a * f' d b)
    {p : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin p ⊕ V) E)
    (sort : Fin p ⊕ V → Fin 2) (γ : Fin p → Fin T.order) :
    T.sidedClassValue G sort γ =
      (∏ v, if sort (.inr v) = 0 then c (vertexDegree G (.inr v)) else c' (vertexDegree G (.inr v))) *
        gadgetInstanceValue χ G sort (fun v =>
          if sort (.inr v) = 0 then g (vertexDegree G (.inr v)) else g' (vertexDegree G (.inr v)))
          (fun i => ((if sort (.inl i) = 0 then row else column) (γ i)).1) *
        gadgetInstanceValue Cm G sort (fun v =>
          if sort (.inr v) = 0 then f (vertexDegree G (.inr v)) else f' (vertexDegree G (.inr v)))
          (fun i => ((if sort (.inl i) = 0 then row else column) (γ i)).2) := by
  unfold sidedClassValue gadgetInstanceValue
  let e : V → (Fin T.order ≃ Fin m × Fin n) := fun v => if sort (.inr v) = 0 then row else column
  let Φ : (V → Fin T.order) ≃ (V → Fin m) × (V → Fin n) :=
    (Equiv.piCongrRight e).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  rw [← Φ.symm.sum_comp, Fintype.sum_prod_type]
  have hΦ (α : V → Fin m) (x : V → Fin n) (v : V) : Φ.symm (α, x) v = (e v).symm (α v, x v) := rfl
  have mom (α : V → Fin m) (x : V → Fin n) (v : V) :
      T.sideMoment (sort (.inr v)) (Φ.symm (α, x) v) (vertexDegree G (.inr v)) =
        (if sort (.inr v) = 0 then c (vertexDegree G (.inr v)) else c' (vertexDegree G (.inr v))) *
        (if sort (.inr v) = 0 then g (vertexDegree G (.inr v)) else g' (vertexDegree G (.inr v))) (α v) *
        (if sort (.inr v) = 0 then f (vertexDegree G (.inr v)) else f' (vertexDegree G (.inr v))) (x v) := by
    rw [hΦ]
    by_cases h : sort (.inr v) = 0
    · simp only [e, h, ite_true]; exact left _ _ _
    · have h1 : sort (.inr v) = 1 := by omega
      simp only [e, h, ite_false]; rw [h1]; exact right _ _ _
  have edge (α : V → Fin m) (x : V → Fin n) (u w : Fin p ⊕ V) :
      T.sideRead (sort u) (sort w) (Sum.elim γ (Φ.symm (α, x)) u) (Sum.elim γ (Φ.symm (α, x)) w) =
      readSides χ (sort u) (sort w)
          (Sum.elim (fun i => ((if sort (.inl i) = 0 then row else column) (γ i)).1) α u)
          (Sum.elim (fun i => ((if sort (.inl i) = 0 then row else column) (γ i)).1) α w) *
        readSides Cm (sort u) (sort w)
          (Sum.elim (fun i => ((if sort (.inl i) = 0 then row else column) (γ i)).2) x u)
          (Sum.elim (fun i => ((if sort (.inl i) = 0 then row else column) (γ i)).2) x w) := by
    rw [T.sideRead_split χ Cm row column tensor]
    have pt (z : Fin p ⊕ V) :
        (if sort z = 0 then row else column) (Sum.elim γ (Φ.symm (α, x)) z) =
          (Sum.elim (fun i => ((if sort (.inl i) = 0 then row else column) (γ i)).1) α z,
           Sum.elim (fun i => ((if sort (.inl i) = 0 then row else column) (γ i)).2) x z) := by
      rcases z with i | v
      · rfl
      · simp only [Sum.elim_inr, hΦ, e]
        split_ifs <;> simp
    rw [pt u, pt w]
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mom, edge, Finset.prod_mul_distrib]
  ring

end TwinnedHadamardBlock

end SymPlGH.Paper
