module

public import SymPlGH.Evaluation.Odd.Chains.BalancedTrace

/-!
# The trace of a map padded by two free bimodules (Lemma 15.16)

See Lemma 15.16.

For bimodules `M` free on the right of rank `a` (`Tr r_M(x) = a τ(x)`) and `N` free on the left of rank `b`, the trace
of the padded map `(M ◁ (g ▷ 1)) ▷ N` is `a b Tr g` (`BimCat.trace_padded_free`): the unit pad is removed by the right
unitor, and the two free pads multiply the trace by their ranks (`trace_whiskerLeft`, `trace_whiskerRight`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory Matrix MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The trace of a map beside the unit is its trace. -/
theorem trace_whiskerRight_unit {X : BimCat F} (g : X ⟶ X) : (mat (g ▷ 𝟙_ (BimCat F))).trace = (mat g).trace := by
  have e : g ▷ 𝟙_ (BimCat F) = (ρ_ X).hom ≫ g ≫ (ρ_ X).inv := by
    rw [← Category.assoc, ← MonoidalCategory.rightUnitor_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [e, mat_comp, mat_comp, Matrix.trace_mul_cycle, ← mat_comp, Iso.inv_hom_id, mat_id, Matrix.one_mul]

/-- **The trace of a map padded by two free bimodules** is the product of their ranks times its trace. -/
theorem trace_padded_free (M N : BimCat F) {X : BimCat F} (g : X ⟶ X) {a b : ℂ}
    (hM : ∀ x, (M.bim.right (op x)).trace = a * F.τ x) (hN : ∀ x, (N.bim.left x).trace = b * F.τ x) :
    (mat ((M ◁ (g ▷ 𝟙_ (BimCat F))) ▷ N)).trace = b * (a * (mat g).trace) := by
  have hN' : ∀ x, (N.bim.left x).trace = b * F.τ (1 * x) := fun x => by rw [one_mul]; exact hN x
  rw [trace_whiskerRight _ N hN', op_one, map_one, Matrix.mul_one, trace_whiskerLeft M _ hM,
    trace_whiskerRight_unit]

end SymPlGH.Evaluation.Odd.Chains.BimCat
