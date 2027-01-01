module

public import SymPlGH.Paper.LegsEncodingSided

/-!
# The value of `Ψ` separates (Theorem 11.1(a))

Let `Ψ` be a bipartite twinned Hadamard matrix with scalar one and a choice `T`
whose Hadamard factor is `H((α,x),(β,y)) = χ(α,β) C(x,y)`, and whose moments are in
product form, `μ_{(α,x)}(d) = c_d g_d(α) f_d(x)` on the left and
`μ'_{(β,y)}(d) = c'_d g'_d(β) f'_d(y)` on the right. For every bipartite graph `G`
with named sides the value of `Ψ` is

  `Z(Ψ; G) = ∏_v c_{deg v} · Z(𝒲_odd; G, g) · Z(𝒲; G, f)`,

the product over the vertices of the numbers of their degrees (`c` on the left,
`c'` on the right), times the value of the instance of the odd part (matrix `χ`,
the weight `g_{deg v}` or `g'_{deg v}` at each vertex), times the value of the
instance of the two-power part (matrix `C`, the weight `f_{deg v}` or `f'_{deg v}`).
The formula is an identity; it uses no drawing.

* `instanceValue`: the value of an instance of a weighted Hadamard matrix.
* `TwinnedHadamardBlock.value_factor`: Theorem 11.1(a).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement
open scoped BigOperators Classical

/-- The entry of a square matrix on an edge between ends of the sides `s`, `s'`,
read with the index of the end on the left first; zero inside one side. -/
def readSides {k : ℕ} (M : Matrix (Fin k) (Fin k) Qbar) (s s' : Fin 2) (a b : Fin k) : Qbar :=
  if s = 0 ∧ s' = 1 then M a b else if s = 1 ∧ s' = 0 then M b a else 0

/-- **The value of an instance** `(G, w)` of a weighted Hadamard matrix with the
matrix `M`: the graph `G` with the sides `sort`, and the weight `w v` at the vertex
`v`; the sum over the indices of the vertices of the weights times the entries of
`M` on the edges. -/
def instanceValue {k : ℕ} (M : Matrix (Fin k) (Fin k) Qbar) {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin 0 ⊕ V) E) (sort : Fin 0 ⊕ V → Fin 2) (w : V → Fin k → Qbar) : Qbar :=
  ∑ α : V → Fin k, (∏ v, w v (α v)) *
    ∏ e, readSides M (sort (G.src e)) (sort (G.dst e)) (Sum.elim Fin.elim0 α (G.src e))
      (Sum.elim Fin.elim0 α (G.dst e))

namespace TwinnedHadamardBlock

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock Ψ)

/-- **Theorem 11.1(a), the value separates.** With scalar one, the Hadamard
factor `χ ⊗ C` and the moments in product form on both sides, the value of `Ψ` on
every graph `G` with named sides `sort` is the product over the vertices of the
numbers of their degrees, times the value of the instance of the odd part with
the weights `g`, times the value of the instance of the two-power part with the
weights `f`. -/
theorem value_factor (scaleOne : T.scale = 1) {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar)
    (Cm : Matrix (Fin n) (Fin n) Qbar) (row column : Fin T.order ≃ Fin m × Fin n)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (c c' : ℕ → Qbar) (g g' : ℕ → Fin m → Qbar) (f f' : ℕ → Fin n → Qbar)
    (left : ∀ d a b, T.sideMoment 0 (row.symm (a, b)) d = c d * g d a * f d b)
    (right : ∀ d a b, T.sideMoment 1 (column.symm (a, b)) d = c' d * g' d a * f' d b)
    {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin 0 ⊕ V) E)
    (sort : Fin 0 ⊕ V → Fin 2) :
    blockGadgetValue (Matrix.of Ψ) G sort Fin.elim0 =
      (∏ v, if sort (.inr v) = 0 then c (vertexDegree G (.inr v)) else c' (vertexDegree G (.inr v))) *
        instanceValue χ G sort (fun v =>
          if sort (.inr v) = 0 then g (vertexDegree G (.inr v)) else g' (vertexDegree G (.inr v))) *
        instanceValue Cm G sort (fun v =>
          if sort (.inr v) = 0 then f (vertexDegree G (.inr v)) else f' (vertexDegree G (.inr v))) := by
  rw [T.blockGadgetValue_eq_sidedClassValue G sort Fin.elim0 (fun i => i.elim0), scaleOne, one_pow,
    one_mul, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  unfold sidedClassValue instanceValue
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
  have edge (α : V → Fin m) (x : V → Fin n) (u w : Fin 0 ⊕ V) :
      T.sideRead (sort u) (sort w) (Sum.elim (T.colourClass ∘ Fin.elim0) (Φ.symm (α, x)) u)
        (Sum.elim (T.colourClass ∘ Fin.elim0) (Φ.symm (α, x)) w) =
      readSides χ (sort u) (sort w) (Sum.elim Fin.elim0 α u) (Sum.elim Fin.elim0 α w) *
        readSides Cm (sort u) (sort w) (Sum.elim Fin.elim0 x u) (Sum.elim Fin.elim0 x w) := by
    rcases u with i | u
    · exact i.elim0
    rcases w with i | w
    · exact i.elim0
    simp only [Sum.elim_inr, hΦ]
    unfold sideRead readSides
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    have h01 : ((0 : Fin 2) = 1) = False := by decide
    by_cases h1 : sort (.inr u) = 0 ∧ sort (.inr w) = 1
    · have hw : ¬ sort (.inr w) = 0 := by rw [h1.2]; decide
      simp only [h1, and_self, ite_true, e, h1.1, hw, ite_false, tensor, Equiv.apply_symm_apply,
        h10, h01, false_and, and_false]
    · by_cases h2 : sort (.inr u) = 1 ∧ sort (.inr w) = 0
      · have hu : ¬ sort (.inr u) = 0 := by rw [h2.1]; decide
        simp only [h1, h2, and_self, ite_true, ite_false, e, h2.2, hu, tensor, Equiv.apply_symm_apply,
          h10, h01, false_and, and_false]
      · simp only [h1, h2, ite_false, mul_zero]
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mom, edge, Finset.prod_mul_distrib]
  ring

end TwinnedHadamardBlock

end SymPlGH.Paper
