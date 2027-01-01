module

public import SymPlGH.Hardness.Ordinary.CompilerHidden
public import SymPlGH.Hardness.Ordinary.QuadPhase

/-!
# Endpoint phases at a vertex lie in `Q_e` (Section 37)

See Section 37.

With the group `Q_e` of proper quadratic phases (QuadPhase.lean) and the fusion cocycles in `Q_e`
(`SeparatedChart.fusion`), a product of endpoint phases
`Π_t α_{i, c_t}(x)` whose currents multiply to `i` in `(O, *_i)` lies in
`Q_e` (`endpointPhases_isQuadPhase`): this is T96.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators Matrix ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- Every endpoint phase `α` is nonzero. -/
theorem α_ne_zero (i j : Fin C.h) (x : Cube C.e) : C.α i j x ≠ 0 := by
  intro h
  have := C.α_unimodular i j x
  rw [h, mul_zero] at this
  exact zero_ne_one this

/-- **(Corollary 37.7)**: a product of endpoint phases at a vertex of outer label `i`
whose currents multiply to `i` lies in `Q_e`. -/
theorem endpointPhases_isQuadPhase (i : Fin C.h) {ι : Type} [DecidableEq ι] (s : Finset ι)
    (c : ι → Fin C.h) (hc : outerProd C i s c = i) :
    IsQuadPhase fun x => ∏ t ∈ s, C.α i (c t) x := by
  have key : ∀ s : Finset ι,
      IsQuadPhase fun x => (∏ t ∈ s, C.α i (c t) x) * (C.α i (outerProd C i s c) x)⁻¹ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, one_mul]
      have : outerProd C i (∅ : Finset ι) c = i := rfl
      rw [this]
      have h := isQuadPhase_ipowHamming.inv (e := C.e)
      simpa only [C.α_diag] using h
    | insert t s ht ih =>
      have hprod : outerProd C i (insert t s) c = C.mul i (c t) (outerProd C i s c) :=
        @Finset.prod_insert ι (Fin C.h) s t (outerMonoid C i) c _ ht
      have hfus := C.fusion i (c t) (outerProd C i s c)
      have e : (fun x => (∏ u ∈ insert t s, C.α i (c u) x) *
            (C.α i (outerProd C i (insert t s) c) x)⁻¹) =
          fun x => ((∏ u ∈ s, C.α i (c u) x) * (C.α i (outerProd C i s c) x)⁻¹) *
            (C.α i (c t) x * C.α i (outerProd C i s c) x /
              C.α i (C.mul i (c t) (outerProd C i s c)) x) := by
        funext x
        rw [Finset.prod_insert ht, hprod]
        have h1 := α_ne_zero C i (outerProd C i s c) x
        field_simp
      rw [e]
      exact ih.mul hfus
  have k := key s
  rw [hc] at k
  have hii : IsQuadPhase fun x => C.α i i x := by
    simpa only [C.α_diag] using (isQuadPhase_ipowHamming (e := C.e))
  have hfin := k.mul hii
  have e : (fun x => (∏ t ∈ s, C.α i (c t) x) * (C.α i i x)⁻¹ * C.α i i x) =
      fun x => ∏ t ∈ s, C.α i (c t) x := by
    funext x
    rw [mul_assoc, inv_mul_cancel₀ (α_ne_zero C i i x), mul_one]
  rw [e] at hfin
  exact hfin

end SymPlGH.Hardness.Ordinary
