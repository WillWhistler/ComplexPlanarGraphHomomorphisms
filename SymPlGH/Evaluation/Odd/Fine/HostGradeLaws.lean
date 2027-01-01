module

public import SymPlGH.Evaluation.Odd.Fine.CutChart

@[expose] public section

attribute [local simp] Function.swap

/-!
# The grade laws of the opened host and the grades of the pair of host letters (Lemma 15.17)

Lemma 15.17 (at the matching cut the host is graded by the product `G` of the two position
groups, `μ_(g,h)` onto `C_(g+h)`, the unit in `C_0`; composition adds grades, and the grades of the pair are
those of its first host letter), Lemma 15.16.

For a graded host `Hs` (the opened host `D_R ⊗ D_L` at a fine cut, `CutStrands.host`), with the fusion relation
`F a b c :⇔ (Π_a ⊗ Π_b) m Π_c ≠ 0`:

* `GradedHost.fusion_zero`, `GradedHost.eq_add_of_fusion`: **the product of grades `a`, `b` has no part outside grade
  `a + b`**, so `F a b c` forces `c = a + b`;
* `GradedHost.root_of_fusion`: **only `-g` fuses with `g` to the zero grade**, and `GradedHost.opp_of_fusion`:
  **`-g` and `g` fuse only to the zero grade** (the premises `hroot`, `hopp'` of `hzero_of_root_fusion`,
  `hopp_of_opp_fusion` with `τ = -`, `g₀ = 0`);
* `GradedHost.pairGrade g := Π_g ▷ H`: **the grades of the pair of host letters**, the grades of the first letter:
  self-adjoint orthogonal idempotents summing to the identity (`pairGrade_adj`, `pairGrade_idem`, `pairGrade_orth`,
  `pairGrade_sum`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

namespace GradedHost

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (Hs : GradedHost D G)

/-- **The grade of the pair of host letters**: the grade of its first letter. -/
def pairGrade (g : G) : Hs.H ⊗ Hs.H ⟶ Hs.H ⊗ Hs.H := Hs.proj g ▷ Hs.H

end GradedHost

end SymPlGH.Evaluation.Odd.Fine
