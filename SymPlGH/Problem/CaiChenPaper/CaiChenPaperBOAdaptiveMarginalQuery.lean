module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveMarginalTypeQuery
public import SymPlGH.Problem.CaiChen.CaiChenRayBoundRegistryTransition

/-!
# Physical marginal queries under paper Block Orthogonality

The scalar program computes one marginal coordinate. A bound on the
number of nonzero rays of the current marginal suffices to give its
physical registry update a typed name. Paper Block Orthogonality
supplies this bound for every original-language marginal.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured

/-- A ray-bound registration preserves every earlier registry row in
the same order. -/
theorem ActualMarginalRayRegistry.rows_prefix_registerWithRayBound
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hbound : (nonplanarNonzeroRowRaySet P f).card ≤ d)
    (registry : ActualMarginalRayRegistry P f)
    (tuple : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f tuple ≠ 0) :
    registry.rows <+:
      (registry.registerWithRayBound P f hbound
        tuple hnonzero).1.rows := by
  by_cases hhit :
      (firstNonzeroRowRayIndexProgram P).run
        (List.ofFn (nonplanarRowVector f tuple),
          registry.rows.map List.ofFn) <
        registry.rows.length
  · dsimp only [ActualMarginalRayRegistry.registerWithRayBound]
    simp only [dite_eq_left hhit, List.prefix_refl]
  · dsimp only [ActualMarginalRayRegistry.registerWithRayBound]
    simp only [dite_eq_right hhit]
    exact List.prefix_append _ _

/-- At a supported full tuple, the singleton registered name is its
exact weighted type under a ray-capacity bound. -/
theorem adaptiveTerminalType_exact_of_rayBound
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hbound : (nonplanarNonzeroRowRaySet P f).card ≤ d)
    (registry : ActualMarginalRayRegistry P f)
    (tuple : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f tuple ≠ 0) :
    let updated := registry.registerWithRayBound P f hbound
      tuple hnonzero
    IsExactAdaptiveTypeRow P f updated.1
      (List.ofFn tuple) [updated.2] := by
  constructor
  · intro name hname
    have heq : name =
        (registry.registerWithRayBound P f hbound
          tuple hnonzero).2 := by
      simpa using hname
    subst name
    exact ⟨registry.registerWithRayBound_index_lt_rows
      P f hbound tuple hnonzero,
      tuple, hnonzero, by simp,
      registry.registerWithRayBound_selected
        P f hbound tuple hnonzero⟩
  · intro other hother hpre
    have hwhole : List.ofFn other =
        List.ofFn tuple := by
      have htake :
          (List.ofFn other).take n =
            List.ofFn other := by
        simpa only [List.length_ofFn] using
          (List.take_length
            (l := List.ofFn other))
      exact htake.symm.trans (by
        simpa only [List.length_ofFn] using hpre)
    have heq : other = tuple :=
      List.ofFn_injective hwhole
    subst other
    exact ⟨(registry.registerWithRayBound P f hbound
      tuple hnonzero).2,
      by simp,
      registry.registerWithRayBound_index_lt_rows
        P f hbound tuple hnonzero,
      registry.registerWithRayBound_selected
        P f hbound tuple hnonzero⟩

/-- The exact terminal row theorem applies directly to paper BO,
without a finite-frame certificate. -/
theorem adaptiveTerminalType_exact_of_paperBO
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (registry : ActualMarginalRayRegistry P f)
    (tuple : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f tuple ≠ 0) :
    let updated := registry.registerOfPaperBO P L hBO
      f hf tuple hnonzero
    IsExactAdaptiveTypeRow P f updated.1
      (List.ofFn tuple) [updated.2] :=
  adaptiveTerminalType_exact_of_rayBound P f
    (primePurifiedSingletonBO_nonzeroRowRaySet_card_le P f
      ((primeGlobalBO_iff_paperPurifiedBO P L).mpr hBO n f hf))
    registry tuple hnonzero

end SymPlGH.Problem.CaiChen
