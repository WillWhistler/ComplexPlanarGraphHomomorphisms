module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.DoubledCollection

/-!
# The grading map of a site is actual

See Section 15.

The curl `x ↦ P x P` of a site `H_t` is `E_{ab} ↦ (-1)^{p(a)+p(b)} E_{ab}`. As a plane diagram it
is the graded exchange of the site with one leg of the cup, closed by the cap
(`gradeMap = (1 ⊗ cap) ∘ (swap ⊗ 1) ∘ (1 ⊗ cup)`): the exchange of `E_x` with `E_x` on the
repeated index gives `(-1)^{|x|²} = (-1)^{|x|}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Twist

open Moves Doubling
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-- **The curl of a site** as a composite of a cup, a graded exchange and a cap. -/
def gradeMap (conj : L.K →+* L.K) (t : Fin S.types) : SiteTensor L S [t] [t] :=
  mulM (B := WordSiteIdx S [t, t, t])
    (siteKron (1 : SiteTensor L S [t] [t]) (cap t))
    (mulM (B := WordSiteIdx S [t, t, t])
      (siteKron (siteSwap t t) (1 : SiteTensor L S [t] [t]))
      (siteKron (1 : SiteTensor L S [t] [t]) (cup (conj := conj) t)))

/-- The grading map of a site is actual (Theorem 15.22). -/
theorem gradeMap_mem (P : ActualCollection L S conj) (t : Fin S.types) :
    gradeMap conj t ∈ P.actual [t] [t] :=
  P.comp_mem _ _ (P.comp_mem _ _ (P.tensor_mem _ _ (P.id_mem [t]) (cup_mem P t))
    (P.tensor_mem _ _ (P.swap_mem t t) (P.id_mem [t])))
    (P.tensor_mem _ _ (P.id_mem [t]) (cap_mem P t))

/-- **The curl multiplies a matrix unit by its parity sign.** -/
theorem gradeMap_apply (t : Fin S.types) (y x : WordSiteIdx S [t]) :
    gradeMap conj t y x = if y = x then sgn L.K (siteParity S x.1) else 0 := by
  have hB : ∀ (u : WordSiteIdx S [t, t, t]),
      (mulM (B := WordSiteIdx S [t, t, t]) (siteKron (siteSwap t t) (1 : SiteTensor L S [t] [t]))
        (siteKron (1 : SiteTensor L S [t] [t]) (cup (conj := conj) t)) : SiteTensor L S [t] [t, t, t]) u x =
        sgn L.K (siteParity S u.1 * siteParity S u.2.1) *
          ((if u.2.1 = x.1 then 1 else 0) * cup (conj := conj) t (u.1, u.2.2) ()) := by
    intro u
    unfold mulM
    rw [siteKron_swap_one, Matrix.mul_apply, Finset.sum_eq_single (u.2.1, (u.1, u.2.2))]
    · simp only [signedPerm, Matrix.of_apply, ↓reduceIte, kron_one_left]
      rw [mul_comm (siteParity S u.2.1)]
    · intro v _ hv
      have : u ≠ (v.2.1, (v.1, v.2.2)) := by rintro rfl; exact hv rfl
      simp [signedPerm, this]
    · simp
  unfold gradeMap
  change ∑ u : WordSiteIdx S [t, t, t], siteKron (1 : SiteTensor L S [t] [t]) (cap t) y u *
    (mulM (B := WordSiteIdx S [t, t, t]) (siteKron (siteSwap t t) (1 : SiteTensor L S [t] [t]))
        (siteKron (1 : SiteTensor L S [t] [t]) (cup (conj := conj) t)) : SiteTensor L S [t] [t, t, t]) u x = _
  simp only [hB, kron_one_left, cup_apply]
  change ∑ u : SiteIdx S t × (SiteIdx S t × (SiteIdx S t × Unit)), _ = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single y.1]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single x.1]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single (y.1.2, y.1.1)]
      · simp only [Fintype.sum_unique]
        obtain ⟨⟨a, b⟩, ⟨⟩⟩ := y
        obtain ⟨⟨a', b'⟩, ⟨⟩⟩ := x
        by_cases h : a = a' ∧ b = b'
        · obtain ⟨rfl, rfl⟩ := h
          simp only [and_self, ↓reduceIte, mul_one, one_mul, cap_apply]
          unfold sgn siteParity
          have two : ∀ w : ZMod 2, w * w = w := by decide
          rw [two]
        · have hne : ¬ ((a, b), ()) = ((a', b'), ()) := by
            intro e; apply h; simp only [Prod.mk.injEq] at e; exact ⟨e.1.1, e.1.2⟩
          simp only [hne, ↓reduceIte]
          by_cases h1 : b' = b <;> by_cases h2 : a' = a <;> simp_all [cap_apply]
      · intro u3 _ hu3
        simp only [Fintype.sum_unique]
        by_cases hc : y.1.2 = u3.1 ∧ y.1.1 = u3.2
        · exact absurd (Prod.ext hc.1.symm hc.2.symm) hu3
        · simp [hc]
      · simp
    · intro u2 _ hu2
      refine Finset.sum_eq_zero fun u3 _ => ?_
      have : u2 ≠ x.1 := hu2
      simp [this]
    · simp
  · intro u1 _ hu1
    refine Finset.sum_eq_zero fun u2 _ => ?_
    simp [Ne.symm hu1]
  · simp

end Twist

end SymPlGH.Evaluation.Odd.Overlap
