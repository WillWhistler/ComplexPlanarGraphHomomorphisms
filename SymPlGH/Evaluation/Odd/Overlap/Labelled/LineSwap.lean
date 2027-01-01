module

public import SymPlGH.Evaluation.Odd.Overlap.Labelled.LineUnitary
public import SymPlGH.Evaluation.Odd.Overlap.SignComplex
public import SymPlGH.Algebra.Super.Basic

/-!
# The controlled left and right multiplications of a line code

Lemma 15.21 (the code projection `Q` onto the span of the `vec P_b` and its
conjugates `Q_a` by the line unitaries, acting by `L_(u_a)` on the first leg of `End(X)` and by its
conjugate on the dual leg, are actual controlled maps, with the sign `(-1)^(|u_a| |T|)` on a
homogeneous `T`; `Q` is the projection to the code with orthonormal vectors
`w_a=vec P_a=b_a⊗b_a^†` in the trace bend).

`lineMul : [t,t,t,t] → [t,t]` moves the second leg past the next two with the graded exchange
and multiplies: on `A ⊗ B ⊗ X ⊗ Y` with `B` homogeneous of parity `e` it gives
`A X^Γ ⊗ Y^Γ B`, `X^Γ = Γ^e X Γ^e` (`lineMul_apply`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace LabelledProd

open Matrix
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure

variable {S : SiteAlphabet} {t : Fin S.types}

/-- The graded twist of a vector of the site: `(-1)^{e |E|}` on the matrix unit `E`. -/
def twist (e : ZMod 2) (x : WordSiteIdx S [t] → ℂ) : WordSiteIdx S [t] → ℂ :=
  fun y => Algebra.Super.sgn (e * siteParity S y.1) * x y

/-- `x` has parity `e`. -/
def IsHomV (e : ZMod 2) (x : WordSiteIdx S [t] → ℂ) : Prop :=
  ∀ y, x y ≠ 0 → siteParity S y.1 = e

/-- Conjugation by the `e`-th power of the grading. -/
def gconj (e : ZMod 2) (X : SiteMat S t) : SiteMat S t :=
  Matrix.of fun i j => Algebra.Super.sgn (e * siteParity S (i, j)) * X i j

/-- The twist acts on vectorised matrices as graded conjugation. -/
theorem twist_vecOf (e : ZMod 2) (X : SiteMat S t) : twist e (vecOf X) = vecOf (gconj e X) := by
  funext y; rfl

/-- Vectorization preserves homogeneity. -/
theorem isHomV_vecOf {e : ZMod 2} {X : SiteMat S t}
    (h : Algebra.Super.IsHom (sitePar S t) e X) : IsHomV e (vecOf X) := fun _ hy => h _ _ hy

/-- The graded swap sends the tensor of a homogeneous vector `p` of parity `e` with `q` to the
    tensor of the twist of `q` by `e` with `p`. -/
theorem swap_vkron {e : ZMod 2} (p q : WordSiteIdx S [t] → ℂ) (hp : IsHomV e p) :
    (siteSwap t t : SiteMatrix ℂ S [t, t] [t, t]) *ᵥ vkron (X := [t]) (X' := [t]) p q =
      vkron (X := [t]) (X' := [t]) (twist e q) p := by
  funext ⟨y₁, y₂, ⟨⟩⟩
  simp only [mulVec, dotProduct]
  change ∑ x : (SiteIdx S t × (SiteIdx S t × Unit)), _ = _
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single y₂]
  · rw [Fintype.sum_prod_type, Fintype.sum_eq_single y₁]
    · simp only [Fintype.univ_unit, Finset.sum_singleton]
      change (if y₁ = y₁ ∧ y₂ = y₂ then sgn ℂ (siteParity S y₂ * siteParity S y₁) else 0) *
        (p (y₂, ()) * q (y₁, ())) = Algebra.Super.sgn (_ * siteParity S y₁) * q (y₁, ()) * p (y₂, ())
      rw [if_true_of' ⟨rfl, rfl⟩, sgn_complex]
      by_cases h0 : p (y₂, ()) = 0
      · rw [h0]; ring
      · rw [hp _ h0]; ring
    · intro x hx
      apply Finset.sum_eq_zero; intro z _
      change (if y₁ = x ∧ y₂ = y₂ then _ else 0) * _ = 0
      rw [if_false_of' (fun h => hx h.1.symm), zero_mul]
  · intro x hx
    apply Finset.sum_eq_zero; intro z _
    change (if y₁ = z.1 ∧ y₂ = x then _ else 0) * _ = 0
    rw [if_false_of' (fun h => hx h.2.symm), zero_mul]

/-- The first exchange: the second leg past the third. -/
def swapA (t : Fin S.types) : SiteMatrix ℂ S [t, t, t, t] [t, t, t, t] :=
  siteKron (siteKron (1 : SiteMatrix ℂ S [t] [t]) (siteSwap t t : SiteMatrix ℂ S [t, t] [t, t]))
    (1 : SiteMatrix ℂ S [t] [t])

/-- The second exchange: the third leg past the fourth. -/
def swapB (t : Fin S.types) : SiteMatrix ℂ S [t, t, t, t] [t, t, t, t] :=
  siteKron (1 : SiteMatrix ℂ S [t, t] [t, t]) (siteSwap t t : SiteMatrix ℂ S [t, t] [t, t])

/-- The controlled left and right multiplication `A ⊗ B ⊗ X ⊗ Y ↦ A X^Γ ⊗ Y^Γ B`. -/
def lineMul (t : Fin S.types) : SiteMatrix ℂ S [t, t, t, t] [t, t] :=
  mulW (B := WordSiteIdx S [t, t, t, t])
    (siteKron (siteMul t : SiteMatrix ℂ S [t, t] [t]) (siteMul t : SiteMatrix ℂ S [t, t] [t]))
    (mulW (B := WordSiteIdx S [t, t, t, t]) (swapB t) (swapA t))

/-- For `B` homogeneous of parity `e`, the line multiplication sends the tensor of vectorised `A`,
    `B`, `X`, `Y` to the tensor of vectorised `A * gconj e X` and `gconj e Y * B`. -/
theorem lineMul_apply {e : ZMod 2} (A B X Y : SiteMat S t)
    (hB : Algebra.Super.IsHom (sitePar S t) e B) :
    lineMul t *ᵥ vkron (X := [t, t]) (X' := [t, t]) (vkron (vecOf A) (vecOf B))
      (vkron (vecOf X) (vecOf Y)) =
      vkron (X := [t]) (X' := [t]) (vecOf (A * gconj e X)) (vecOf (gconj e Y * B)) := by
  rw [lineMul, mulW, mulW, ← mulVec_mulVec, ← mulVec_mulVec, reassoc4, swapA,
    siteKron_mulVec_vkron, siteKron_mulVec_vkron, one_mulVec, one_mulVec,
    swap_vkron _ _ (isHomV_vecOf hB), ← reassoc4, swapB, siteKron_mulVec_vkron, one_mulVec,
    swap_vkron _ _ (isHomV_vecOf hB), siteKron_mulVec_vkron, twist_vecOf, twist_vecOf,
    siteMul_vkron, siteMul_vkron]

/-- Graded conjugation fixes the identity. -/
theorem gconj_one (e : ZMod 2) : gconj e (1 : SiteMat S t) = 1 := by
  ext i j
  simp only [gconj, Matrix.of_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    rw [show siteParity S (i, i) = 0 by
      simp only [siteParity]; rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]]
    simp [Algebra.Super.sgn_zero]
  · simp

end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
