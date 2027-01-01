module

public import SymPlGH.Evaluation.Odd.Chains.ChainCornerSquare
public import SymPlGH.Evaluation.Odd.Chains.PositionCorner

/-!
# The position facts of the corner algebra (Lemma 15.16 and Theorem 15.11)

See Lemma 15.16 and its proof (`A := pNp = p calA`) and Theorem 15.11 (`F(P_0)` is the projection of `N`
onto `calA`, so `calA` is the sum of the `z^R_r N z^R_r`).

For an isometry `k : E → D` onto the left action of a unit projection `p` and an isometry `J : D → N`
with `J^* J l(p) = l(p) r(p)` (Theorem 15.11 in bimodule form, `corner_projection_letter`), the corner
inclusion `i_A = k J`:

* `cornerIA_range`, `cornerIA_left`, `cornerIA_right`: `i_A^* i_A = l(p) r(p)`, `i_A l(p) = i_A`,
  `i_A r(p) = i_A` (the hypotheses `hrange`, `hAl`, `hAr` of `b_restrict_of_keep`);
* `cornerE_unitLeft`: `p` acts as the identity on `E`;
* `supp_whisker_of_commutes`: if `p` commutes with `P` and acts as the identity on `A`, then
  `l(p) ⊗ 1_A = 1` on `P ⊗ A` (the hypothesis `hsupp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

section Corner

variable (p : 𝟙_ C ⟶ 𝟙_ C) {E D N : C} (k : E ⟶ D) (J : D ⟶ N)
  (hk1 : k ≫ d.adjoint k = 𝟙 E) (hkr : d.adjoint k ≫ k = unitLeft p D) (hJ1 : J ≫ d.adjoint J = 𝟙 D)
  (hcorner : d.adjoint J ≫ J ≫ unitLeft p N = unitLeft p N ≫ unitRight p N)

include hk1 hkr in
/-- The corner isometry `k` is supported on the position. -/
theorem corner_k_supp : k ≫ unitLeft p D = k := by
  rw [← hkr, ← Category.assoc, hk1, Category.id_comp]

include hk1 hkr in
/-- **The corner inclusion is fixed by the left action of `p`** (`hAl`). -/
theorem cornerIA_left : (k ≫ J) ≫ unitLeft p N = k ≫ J := by
  rw [Category.assoc, ← unitLeft_natural, ← Category.assoc, corner_k_supp p k hk1 hkr]

include hkr hcorner in
/-- **The range of the corner inclusion is `l(p) r(p)`** (`hrange`, Theorem 15.11). -/
theorem cornerIA_range : d.adjoint (k ≫ J) ≫ (k ≫ J) = unitLeft p N ≫ unitRight p N := by
  rw [d.adjoint_comp, Category.assoc, ← Category.assoc (d.adjoint k), hkr, unitLeft_natural, hcorner]

include hk1 hkr hJ1 hcorner in
/-- **The corner inclusion is fixed by the right action of `p`** (`hAr`). -/
theorem cornerIA_right : (k ≫ J) ≫ unitRight p N = k ≫ J := by
  have hiso : (k ≫ J) ≫ d.adjoint (k ≫ J) = 𝟙 E := by
    rw [d.adjoint_comp, Category.assoc, ← Category.assoc J, hJ1, Category.id_comp, hk1]
  calc (k ≫ J) ≫ unitRight p N = ((k ≫ J) ≫ unitLeft p N) ≫ unitRight p N := by
        rw [cornerIA_left p k J hk1 hkr]
    _ = (k ≫ J) ≫ d.adjoint (k ≫ J) ≫ (k ≫ J) := by
        rw [Category.assoc, cornerIA_range p k J hkr hcorner]
    _ = k ≫ J := by rw [← Category.assoc, hiso, Category.id_comp]

end Corner

/-- **`p` on the left factor of `P ⊗ A`** (`hsupp`): if `p` commutes with `P` and acts as the identity on
`A`, then `l(p) ⊗ 1_A = 1`. -/
theorem supp_whisker_of_commutes {p : 𝟙_ C ⟶ 𝟙_ C} {P A : C} (hpP : UnitCommutes p P)
    (hA : unitLeft p A = 𝟙 A) : unitLeft p P ▷ A = 𝟙 (P ⊗ A) := by
  have hP : unitLeft p P = unitRight p P := hpP
  rw [hP, ← whiskerLeft_unitLeft, hA, MonoidalCategory.whiskerLeft_id]

end SymPlGH.Evaluation.Odd.Chains
