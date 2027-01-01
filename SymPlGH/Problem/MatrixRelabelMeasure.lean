module

public import SymPlGH.Problem.MomentExpansionPresentation
public import SymPlGH.Problem.Twin.TwinMeasure

/-!
# Twin classes under a change of colour names

An entrywise relabelling of a symmetric GH matrix carries proportional
rows to proportional rows. Thus its twin-class count is unchanged. The
canonical finite-fibre expansion is such a relabelling and preserves both
coordinates of the route's induction measure.
-/

@[expose] public section

namespace SymPlGH.GHStatement

variable {K : Type} [Field K] {q r : ℕ}

/-- Entrywise relabelling preserves row proportionality. -/
theorem rowProportional_iff_relabel
    (M : SymmetricInteraction K q)
    (N : SymmetricInteraction K r)
    (e : Fin q ≃ Fin r)
    (hentry : ∀ i j, M.table i j = N.table (e i) (e j))
    (i j : Fin q) :
    RowProportional M i j ↔ RowProportional N (e i) (e j) := by
  constructor
  · rintro ⟨scalar, hscalar, hrow⟩
    refine ⟨scalar, hscalar, ?_⟩
    intro k
    have h := hrow (e.symm k)
    simpa only [hentry, e.apply_symm_apply] using h
  · rintro ⟨scalar, hscalar, hrow⟩
    refine ⟨scalar, hscalar, ?_⟩
    intro k
    have h := hrow (e k)
    simpa only [← hentry] using h

/-- Twin classes of two interactions related by a renaming of colours. -/
noncomputable def twinClassEquivOfRelabel
    (M : SymmetricInteraction K q)
    (N : SymmetricInteraction K r)
    (e : Fin q ≃ Fin r)
    (hentry : ∀ i j, M.table i j = N.table (e i) (e j)) :
    TwinClass M ≃ TwinClass N :=
  Quotient.congr e
    (fun i j => rowProportional_iff_relabel M N e hentry i j)

/-- Entrywise relabelling preserves the number of twin classes. -/
theorem twinClass_card_eq_of_relabel
    (M : SymmetricInteraction K q)
    (N : SymmetricInteraction K r)
    (e : Fin q ≃ Fin r)
    (hentry : ∀ i j, M.table i j = N.table (e i) (e j)) :
    Fintype.card (TwinClass M) = Fintype.card (TwinClass N) :=
  Fintype.card_congr (twinClassEquivOfRelabel M N e hentry)

/-- Relabelling the states of an interaction keeps its twin measure. -/
theorem twinMeasure_eq_of_relabel
    (M : SymmetricInteraction K q)
    (N : SymmetricInteraction K r)
    (e : Fin q ≃ Fin r)
    (hentry : ∀ i j, M.table i j = N.table (e i) (e j)) :
    twinMeasure M = twinMeasure N := by
  have hclasses := twinClass_card_eq_of_relabel M N e hentry
  have hcolours : q = r := by
    simpa using (Fintype.card_congr e)
  simp [twinMeasure, hclasses, hcolours]

end SymPlGH.GHStatement
