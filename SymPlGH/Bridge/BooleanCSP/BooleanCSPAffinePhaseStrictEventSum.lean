module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhaseEventChecked
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

/-!
# Sum over printed strict local affine events

The source-paid strict-pair filter retains exactly one event for each
ordered pair of distinct local ports with `first < second`. This
finite-sum identity keeps repeated source variables as distinct
ports and permits direct comparison with quadratic polarization.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core
open SymPlGH.Complexity.Structured

private theorem sum_flatten_map {A M : Type*} [AddCommMonoid M]
    (rows : List (List A)) (f : A → M) :
    ((rows.flatten).map f).sum =
      (rows.map fun row => (row.map f).sum).sum := by
  induction rows with
  | nil => simp
  | cons row rest _ => simp [List.sum_append, Function.comp_def]

private theorem sum_filter_map {A M : Type*} [AddCommMonoid M]
    (entries : List A) (predicate : A → Bool) (f : A → M) :
    ((entries.filter predicate).map f).sum =
      (entries.map fun entry =>
        if predicate entry then f entry else 0).sum := by
  induction entries with
  | nil => simp
  | cons entry rest ih =>
      cases h : predicate entry <;> simp [h, ih]

/-- The left-major strict-pair traversal has the same sum as the
right-major `q` then `p<q` quadratic expansion. -/
theorem affine_strict_pair_fin_sum {n : ℕ}
    (f : ℕ → ℕ → ZMod 4) :
    (∑ first : Fin n, ∑ second : Fin n,
      if first.val < second.val then
        f first.val second.val else 0) =
      ∑ second ∈ Finset.range n,
        ∑ first ∈ Finset.range second, f first second := by
  calc
    _ = ∑ first ∈ Finset.range n,
        ∑ second ∈ Finset.range n,
          if first < second then f first second else 0 := by
      rw [Finset.sum_range]
      simp_rw [Finset.sum_range]
    _ = ∑ second ∈ Finset.range n,
        ∑ first ∈ Finset.range n,
          if first < second then f first second else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro second hsecond
      rw [← Finset.sum_filter]
      congr 1
      ext first
      simp only [Finset.mem_filter, Finset.mem_range]
      have hbound : second < n := Finset.mem_range.mp hsecond
      omega

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K} (tables : FixedLanguageAffinePhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)

/-- A sum over the source-paid strict event row is exactly the
finite sum over checked constraints and all local port pairs, with
the strict order test carried as an explicit zero term. -/
theorem fixedAffinePrintedStrictPolarSum_checked
    (f : IndexedBooleanPairRow → ZMod 4) :
    (((fixedAffineAllStrictPolarEventsProgram
      P language tables).run code).map f).sum =
      ∑ constraint : Fin code.constraints.length,
        ∑ first : Fin (language.arity
            (code.labelAt hwell constraint)),
          ∑ second : Fin (language.arity
              (code.labelAt hwell constraint)),
            if first < second then
              f (((code.variableAt hwell constraint first).val,
                (code.variableAt hwell constraint second).val),
                boolOfF2
                  (tables.polar (code.labelAt hwell constraint)
                    (affineCanonicalBasis
                      (language.arity
                        (code.labelAt hwell constraint)) first)
                    (affineCanonicalBasis
                      (language.arity
                        (code.labelAt hwell constraint)) second)))
            else 0 := by
  rw [fixedAffineAllStrictPolarEventsProgram_run]
  change ((code.constraints.map
    (fixedAffineConstraintStrictPolarEventsProgram
      P language tables).run).flatten.map f).sum = _
  rw [sum_flatten_map]
  conv_lhs => rw [code.constraints_eq_ofFn_constraintAt]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def]
  apply Finset.sum_congr rfl
  intro constraint _
  rw [fixedAffineConstraintStrictPolarEventsProgram_run,
    code.constraintAt_scope_eq_ofFn_variableAt hwell constraint]
  simp only [List.mapIdx_eq_ofFn, List.length_ofFn,
    List.get_ofFn, List.flatMap_def, List.map_ofFn]
  rw [List.map_map]
  rw [sum_filter_map]
  rw [sum_flatten_map]
  simp only [List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro first _
  simp only [Function.comp_def]
  rw [List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro second _
  by_cases hlt : first < second
  · simp [hlt]
    simpa [fixedAffinePolarLookupProgram_run, RawInstance.labelAt] using
      congrArg (fun bit =>
        f (((code.variableAt hwell constraint first).val,
          (code.variableAt hwell constraint second).val), bit))
        (fixedAffinePolarLookupProgram_valid P language tables
          (code.labelAt hwell constraint) first second)
  · simp [hlt]

end SymPlGH.Bridge
