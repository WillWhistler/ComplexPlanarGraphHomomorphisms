module

public import SymPlGH.Evaluation.Odd.Chains.PairMidPtRead

/-!
# The closure of a map over a word by a loop, read at a point (Lemma 15.17)

See Lemma 15.17 (the trace of the action of the comparison code in the middle of the pair `Wᵛ W`: the
right trace is the counit times the same normalization).

Through a reading at the points of a reference (`PtRead`): a map `g : N Z → Z` is closed over `Z` by a loop
`Ω : 𝟙 → Z Z` and a coloop `Ω' : Z Z → 𝟙` (`loopClosure`). When `Ω` and `Ω'` read at every point as the same vectors
`F`, `G` of the coordinates of `Z Z` (diagonal and constant in the point) and the points pass `N` unitarily, the
closure reads at a point `s` as `Σ G(v, u₂) g_s(v | n, u₁) F(u₁, u₂)` (`rd_loopClosure`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace PtRead

variable (K : PtRead C)

/-- A composite of actual maps read at one point: the intermediate point is the same. -/
theorem rd_comp_pt {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : K.act f) (hg : K.act g) (s : K.Pt) (a : K.ι Z)
    (b : K.ι X) : K.rd (f ≫ g) (s, a) (s, b) = ∑ c, K.rd g (s, a) (s, c) * K.rd f (s, c) (s, b) := by
  rw [K.rd_comp hf hg, Matrix.mul_apply, K.sum_pair,
    Finset.sum_eq_single s (fun x _ hx => Finset.sum_eq_zero fun c _ => by
      rw [K.rd_diag hg _ _ (Ne.symm hx), zero_mul]) (by simp)]

end PtRead

end SymPlGH.Evaluation.Odd.Chains
