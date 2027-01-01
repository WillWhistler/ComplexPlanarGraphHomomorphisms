module

public import SymPlGH.Decision.Negative.CandValue
public import PlanarHom.RankOne

/-!
# Scalings of the value of a gadget on classes

Three changes of the data of the two-mark sum `gval` (Section 43.1): a multiple of the edge
multiplies the value by a power of the multiple (`gval_smul_edge`); multiples of the weights at the
inner vertices multiply it by their product (`gval_smul_wt`); and a change of the edge by a factor at
each end (the change of a choice to one with unit diagonal, Lemma 6.3(i)) moves the factors to the
vertices, as powers of their degrees (`gval_gauge`). A weight that vanishes at every colour makes the
value zero (`gval_eq_zero_of_wt`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.OddMomentCode

open PlanarHom
open scoped BigOperators

variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C]

/-- **A multiple of the edge** multiplies the value by the power of the multiple at the number of
edges. -/
theorem gval_smul_edge (G : MultiGraph (Fin 2 ⊕ V) E) (κ : ℂ) (W : Matrix C C ℂ) (wt : V → C → ℂ)
    (x : Fin 2 → C) :
    SymPlGH.Decision.Negative.gval G (κ • W) wt x =
      κ ^ Fintype.card E * SymPlGH.Decision.Negative.gval G W wt x := by
  unfold SymPlGH.Decision.Negative.gval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]
  ring

/-- **Multiples of the weights** multiply the value by their product. -/
theorem gval_smul_wt (G : MultiGraph (Fin 2 ⊕ V) E) (W : Matrix C C ℂ) (β : V → ℂ) (wt : V → C → ℂ)
    (x : Fin 2 → C) :
    SymPlGH.Decision.Negative.gval G W (fun v c => β v * wt v c) x =
      (∏ v, β v) * SymPlGH.Decision.Negative.gval G W wt x := by
  unfold SymPlGH.Decision.Negative.gval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- **A weight that vanishes at every colour** makes the value zero. -/
theorem gval_eq_zero_of_wt (G : MultiGraph (Fin 2 ⊕ V) E) (W : Matrix C C ℂ) (wt : V → C → ℂ) (v : V)
    (hv : ∀ c, wt v c = 0) (x : Fin 2 → C) : SymPlGH.Decision.Negative.gval G W wt x = 0 := by
  unfold SymPlGH.Decision.Negative.gval
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ v) (hv (f v)), zero_mul]

/-- **The change of the edge by a factor at each end** (Lemma 6.3(i)): the factors move to the
vertices, as powers of their degrees, at the terminals and at the inner vertices. -/
theorem gval_gauge (G : MultiGraph (Fin 2 ⊕ V) E) (g : C → ℂ) (H : C → C → ℂ) (wt : V → C → ℂ)
    (x : Fin 2 → C) :
    SymPlGH.Decision.Negative.gval G (Matrix.of fun a b => g a * g b * H a b) wt x =
      (∏ i, g (x i) ^ G.degree (.inl i)) *
        SymPlGH.Decision.Negative.gval G (Matrix.of H) (fun v c => g c ^ G.degree (.inr v) * wt v c) x := by
  classical
  unfold SymPlGH.Decision.Negative.gval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Matrix.of_apply]
  have hdeg := MultiGraph.prod_pow_degree G (fun u => g (Sum.elim x f u))
  rw [Fintype.prod_sum_type] at hdeg
  simp only [Sum.elim_inl, Sum.elim_inr] at hdeg
  have e1 : (∏ e, g (Sum.elim x f (G.src e)) * g (Sum.elim x f (G.dst e)) *
      H (Sum.elim x f (G.src e)) (Sum.elim x f (G.dst e))) =
      (∏ e, g (Sum.elim x f (G.src e)) * g (Sum.elim x f (G.dst e))) *
        ∏ e, H (Sum.elim x f (G.src e)) (Sum.elim x f (G.dst e)) := Finset.prod_mul_distrib
  rw [e1, ← hdeg, Finset.prod_mul_distrib]
  ring

end SymPlGH.Paper.OddMomentCode
