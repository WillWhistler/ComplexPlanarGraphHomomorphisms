module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.UnitalRange
public import SymPlGH.Algebra.Super.Split

/-!
# The averaging map of an actual graded-simple subalgebra is actual

See Section 15.

For an actual projection `Q` of the site word onto a graded unital `*`-subalgebra `A`:

* `sepC Q = (Q ⊗ 1) m^*(1)` is the separability tensor `∑_v v ⊗ v^*` of `A`;
* `avgDiagram Q = m (m ⊗ 1)(σ ⊗ 1)(1 ⊗ sepC Q)` (`σ` the graded exchange) is actual
  (`avgDiagram_mem`) and equals the explicit operator `avgOp Q`
  (`avgOp Q (E_{pq}, E_{rs}) = (-1)^{|E_{rs}| (p(p) + p(r))} Q(E_{pr}, E_{qs})`, `avgDiagram_eq`);
* on a homogeneous orthonormal basis `v` of `A`, `avgOp Q` acts as the averaging map
  `Algebra.Super.avgL` (`actOn_avgOp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

variable {S : SiteAlphabet}

/-- The separability tensor `(Q ⊗ 1) m^*(1)`. -/
def sepC {t : Fin S.types} (Q : SiteMatrix ℂ S [t] [t]) : SiteMatrix ℂ S [] [t, t] :=
  mulW (B := WordSiteIdx S [t, t]) (siteKron Q (1 : SiteMatrix ℂ S [t] [t])) (cupC t)

/-- The averaging diagram `m (m ⊗ 1)(σ ⊗ 1)(1 ⊗ sepC Q)`. -/
def avgDiagram {t : Fin S.types} (Q : SiteMatrix ℂ S [t] [t]) : SiteMatrix ℂ S [t] [t] :=
  mulW (B := WordSiteIdx S [t, t]) (siteMul t)
    (mulW (B := WordSiteIdx S [t, t, t]) (siteKron (siteMul (𝕜 := ℂ) t) (1 : SiteMatrix ℂ S [t] [t]))
      (mulW (B := WordSiteIdx S [t, t, t])
        (siteKron (siteSwap (𝕜 := ℂ) t t) (1 : SiteMatrix ℂ S [t] [t]))
        (siteKron (1 : SiteMatrix ℂ S [t] [t]) (sepC Q))))

/-- The averaging diagram of an actual projection is actual. -/
theorem avgDiagram_mem {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} {Q : SiteMatrix ℂ S [t] [t]}
    (hQ : Q ∈ CActual C [t] [t]) : avgDiagram Q ∈ CActual C [t] [t] :=
  CActual.mul_mem C (CActual.siteMul_mem C t)
    (CActual.mul_mem C (CActual.kron_mem C (CActual.siteMul_mem C t) (CActual.one_mem C [t]))
      (CActual.mul_mem C (CActual.kron_mem C (CActual.siteSwap_mem C t t) (CActual.one_mem C [t]))
        (CActual.kron_mem C (CActual.one_mem C [t])
          (CActual.mul_mem C (CActual.kron_mem C hQ (CActual.one_mem C [t])) (cupC_mem C t)))))

/-- The explicit averaging operator: `(E_{pq}, E_{rs}) ↦ (-1)^{|E_{rs}| (p(p) + p(r))} Q(E_{pr}, E_{qs})`. -/
def avgOp {t : Fin S.types} (Q : SiteMatrix ℂ S [t] [t]) : SiteMatrix ℂ S [t] [t] :=
  Matrix.of fun y x => Q ((y.1.1, x.1.1), ()) ((y.1.2, x.1.2), ()) *
    sgn ℂ (siteParity S x.1 * (S.parity t y.1.1.val + S.parity t x.1.1.val))

/-- The entry of the separability tensor of `Q` at `(v, w)` is the entry of `Q` at `v` and the
    swapped pair `(w.2, w.1)`. -/
theorem sepC_apply {t : Fin S.types} (Q : SiteMatrix ℂ S [t] [t]) (v w : SiteIdx S t) :
    sepC Q (v, (w, ())) () = Q (v, ()) ((w.2, w.1), ()) := by
  unfold sepC mulW
  rw [Matrix.mul_apply]
  change ∑ j : WordSiteIdx S [t, t], _ = _
  rw [sum_word2, Finset.sum_eq_single (w.2, w.1)]
  · rw [Finset.sum_eq_single w]
    · obtain ⟨a, b⟩ := w
      simp only [siteKron, siteAppendEquiv]
      simp
      have h := cupC_apply t b a a b
      simp only [and_self, ite_true] at h
      erw [h]; rw [mul_one]
    · intro w' _ hw'
      simp [siteKron, siteAppendEquiv, Matrix.kroneckerMap_apply, Ne.symm hw']
    · simp
  · intro u _ hu
    refine Finset.sum_eq_zero fun w' _ => ?_
    by_cases hw : w' = w
    · subst hw
      obtain ⟨a, b⟩ := u
      obtain ⟨c, d⟩ := w'
      have : ¬ (b = c ∧ a = d) := fun h => hu (by rw [h.1, h.2])
      have h := cupC_apply t a b c d
      rw [ite_eq_right_iff.mpr (fun h' => absurd h' this)] at h
      erw [h]; rw [mul_zero]
    · simp [siteKron, siteAppendEquiv, Matrix.kroneckerMap_apply, Ne.symm hw]
  · simp

set_option linter.unusedSimpArgs false in
/-- The averaging diagram is the averaging operator. -/
theorem avgDiagram_eq {t : Fin S.types} (Q : SiteMatrix ℂ S [t] [t]) : avgDiagram Q = avgOp Q := by
  ext ⟨⟨p, q⟩, u⟩ ⟨⟨r, s⟩, v⟩
  cases u; cases v
  simp only [avgDiagram, avgOp, mulW, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Fintype.sum_unique]
  simp [siteKron, siteAppendEquiv, Matrix.kroneckerMap_apply, Matrix.one_apply, siteMul, siteSwap,
    sepC_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Fintype.sum_prod_type,
    Fintype.sum_unique, Prod.mk.injEq]
  have h := sepC_apply Q (p, r) (s, q)
  erw [h]
  simp only [siteParity]
  ring

end Structure

end SymPlGH.Evaluation.Odd.Overlap
