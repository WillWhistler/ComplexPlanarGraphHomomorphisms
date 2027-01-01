/-
Adapted from `planar-homomorphisms-lean/PlanarHom/MixedParallelSemantics.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import PlanarHom.MixedParallelCode
public import PlanarHom.MixedEvaluationSemantics

/-! Exact weighted mixed-language semantics and selected-label thickening. -/

@[expose] public section

namespace PlanarHom.Complexity
open scoped BigOperators
noncomputable section
open Classical

theorem prod_repeatSelected {α R : Type} [Monoid R] (test : α→Bool)
    (s : ℕ) (xs : List α) (f : α→R) :
    ((repeatSelected test s xs).map f).prod =
      (xs.map (fun x=>if test x then f x^s else f x)).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h:test x <;> simp [repeatSelected_cons,h,ih]

namespace MixedCode

/-- Selected-label thickening acts only on that interaction matrix. All other
binary labels, every unary occurrence, and the fixed vertex background remain
unchanged. The identity includes loops, repeated occurrences, and `s=0`. -/
theorem evaluate_parallelLabel {C R : Type} [Fintype C] [CommSemiring R]
    {binaryTypes unaryTypes : ℕ} (g : MixedCode) (hg : g.Valid binaryTypes unaryTypes)
    (selected s : ℕ) (M : Fin binaryTypes→Matrix C C R) (U : Fin unaryTypes→C→R) (w : C→R) :
    (g.parallelLabel selected s).evaluate (parallelLabel_valid selected s binaryTypes unaryTypes g hg) M U w =
      g.evaluate hg (fun l i j=>if l.val=selected then M l i j^s else M l i j) U w := by
  unfold evaluate parallelLabel
  apply Finset.sum_congr rfl
  intro σ _
  rw [prod_repeatSelected]
  congr 2
  apply congrArg List.prod
  apply List.map_congr_left
  intro e he
  have hv := hg.1 e he
  by_cases hl : e.2.2=selected <;> simp [binaryValue,hv,hl]

end MixedCode
end
end PlanarHom.Complexity
