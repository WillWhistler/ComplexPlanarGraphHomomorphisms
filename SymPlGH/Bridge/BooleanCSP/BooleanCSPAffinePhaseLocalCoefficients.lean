module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhaseCanonicalPacket
public import SymPlGH.Core.Boolean.BooleanModFourSelectedPortExpansion
public import Mathlib.Algebra.Module.Pi

/-!
# Local coefficients of the canonical affine CSP phase

The canonical selectedVariable basis restricts to exactly the ordered local
ports bearing that selectedVariable. This identifies the local terms that a
physical scalar, unary, and polar event printer must accumulate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core
open LinearMap (BilinForm)
open scoped Classical BigOperators

local instance (priority := high) affineLocalCoefficientsAdd (ι : Type*) :
    AddCommMonoid (ι → ZMod 2) :=
  (Pi.addCommGroup : AddCommGroup (ι → ZMod 2)).toAddCommMonoid
local instance (priority := high) affineLocalCoefficientsModule (ι : Type*) :
    Module (ZMod 2) (ι → ZMod 2) :=
  Pi.Function.module ι (ZMod 2) (ZMod 2)

private theorem affineFinset_sum_apply
    {α ι : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ι → ZMod 2) (i : ι) :
    (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      simp only [Pi.zero_apply]
  | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Pi.add_apply, ih]

/-- Sum selected basis vectors in the same function-space instance used by
the local affine phase tables. -/
theorem affineSelectedPortVector_sum {n : ℕ}
    (selected : Fin n → Bool) :
    (∑ p ∈ Finset.range n, selectedPortVector selected p) =
      fun p => if selected p then 1 else 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  funext p
  rw [affineFinset_sum_apply]
  rw [Finset.sum_eq_single p]
  · simp [selectedPortVector, ite_apply]
  · intro q _ hqp
    simp [selectedPortVector, ite_apply, Pi.single_eq_of_ne hqp.symm]
  · intro hp
    exact False.elim (hp (Finset.mem_univ p))

/-- The sum of the selected port vectors is the indicator of the selected ports. -/
theorem affineSelectedPortVector_fin_sum {n : ℕ}
    (selected : Fin n → Bool) :
    (∑ p : Fin n, selectedPortVector selected p.val) =
      fun p => if selected p then 1 else 0 := by
  have h := affineSelectedPortVector_sum selected
  rw [← Fin.sum_univ_eq_sum_range] at h
  exact h

/-- The quadratic form on a selected port vector gives the unary phase coefficient. -/
theorem affineSelectedPortVector_phase
    {n : ℕ} {C : BilinForm (ZMod 2) (Fin n → ZMod 2)}
    (Q : BooleanModFourQuadratic C)
    (selected : Fin n → Bool) (p : Fin n) :
    Q (selectedPortVector selected p.val) =
      if selected p then Q (Pi.single p 1) else 0 := by
  by_cases hp : selected p = true
  · simp [selectedPortVector, hp]
  · simp [selectedPortVector, hp]
    convert Q.map_zero using 1

/-- The bilinear form on two selected port vectors gives the polar coefficient. -/
theorem affineSelectedPortVector_polar
    {n : ℕ} (C : BilinForm (ZMod 2) (Fin n → ZMod 2))
    (left right : Fin n → Bool) (p q : Fin n) :
    C (selectedPortVector left p.val)
      (selectedPortVector right q.val) =
        if left p && right q then
          C (Pi.single p 1) (Pi.single q 1) else 0 := by
  by_cases hp : left p = true
  · by_cases hq : right q = true
    · simp [selectedPortVector, hp, hq]
    · simp [selectedPortVector, hp, hq]
  · by_cases hq : right q = true
    · simp [selectedPortVector, hp, hq]
    · simp [selectedPortVector, hp, hq]

/-- The selected-port quadratic expansion with the local affine-table
function-space instances. -/
theorem affine_selected_port_expansion
    {n : ℕ} {C : BilinForm (ZMod 2) (Fin n → ZMod 2)}
    (Q : BooleanModFourQuadratic C) (selected : Fin n → Bool) :
    Q (fun p => if selected p then 1 else 0) =
      (∑ p ∈ Finset.range n, Q (selectedPortVector selected p)) +
        ∑ q ∈ Finset.range n,
          ∑ p ∈ Finset.range q,
            evenLift (C (selectedPortVector selected p)
              (selectedPortVector selected q)) := by
  rw [← affineSelectedPortVector_sum selected]
  exact Q.rangeSum_expansion (selectedPortVector selected) n

/-- The finite polar expansion for the local affine-table instance. -/
theorem affineSelectedPortPolarExpansion_fin
    {n : ℕ} (C : BilinForm (ZMod 2) (Fin n → ZMod 2))
    (left right : Fin n → Bool) :
    C (fun p => if left p then 1 else 0)
      (fun p => if right p then 1 else 0) =
        ∑ p : Fin n,
          ∑ q : Fin n,
            if left p && right q then
              C (Pi.single p 1) (Pi.single q 1) else 0 := by
  rw [← affineSelectedPortVector_fin_sum left,
    ← affineSelectedPortVector_fin_sum right]
  simp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  by_cases hp : left p = true
  · by_cases hq : right q = true
    · simp [selectedPortVector, hp, hq]
    · simp [selectedPortVector, hp, hq]
  · by_cases hq : right q = true
    · simp [selectedPortVector, hp, hq]
    · simp [selectedPortVector, hp, hq]

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- The ordered ports of an occurrence bearing one declared variable. -/
def affineScopeSelect
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (c : Fin code.constraints.length)
    (selectedVariable : Fin code.variableCount) :
    Fin (language.arity (code.labelAt hwell c)) → Bool :=
  fun port => decide (code.variableAt hwell c port = selectedVariable)

/-- Pulling a variable basis vector back along the occurrence scope
marks precisely its ports, including all repeated occurrences. -/
theorem affineLocalBitLinearMap_basis
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (c : Fin code.constraints.length)
    (selectedVariable : Fin code.variableCount) :
    ((code.denoteWeighted language hwell).localBitLinearMap c)
        (affineCanonicalBasis code.variableCount selectedVariable) =
      fun port => if affineScopeSelect P language code hwell c selectedVariable port
        then 1 else 0 := by
  funext port
  change (Pi.single selectedVariable (1 : ZMod 2) :
      Fin code.variableCount → ZMod 2)
        (code.variableAt hwell c port) =
      if decide (code.variableAt hwell c port = selectedVariable)
        then 1 else 0
  simp [Pi.single_apply]

/-- A global unary phase tag is the sum of local phases on every
selected occurrence-port vector. -/
theorem FixedLanguageAffinePhaseTables.globalPhase_basis
    {ι : P.K} (tables : FixedLanguageAffinePhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (selectedVariable : Fin code.variableCount) :
    tables.globalPhase P language code hwell
        (affineCanonicalBasis code.variableCount selectedVariable) =
      ∑ c : Fin code.constraints.length,
        tables.phase (code.labelAt hwell c)
          (fun port =>
            if affineScopeSelect P language code hwell c selectedVariable port
              then 1 else 0) := by
  change (∑ c : Fin code.constraints.length,
    tables.phase (code.labelAt hwell c)
      (((code.denoteWeighted language hwell).localBitLinearMap c)
        (affineCanonicalBasis code.variableCount selectedVariable))) = _
  apply Finset.sum_congr rfl
  intro c _
  rw [← affineLocalBitLinearMap_basis P language code hwell c selectedVariable]

/-- A global polar matrix entry is the sum of local ordered-pair
contributions selected by its two declared variables. -/
theorem FixedLanguageAffinePhaseTables.globalPolar_basis
    {ι : P.K} (tables : FixedLanguageAffinePhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (left right : Fin code.variableCount) :
    (∑ c : Fin code.constraints.length,
      BooleanModFourQuadratic.pullbackPolar
        (tables.polar (code.labelAt hwell c))
        ((code.denoteWeighted language hwell).localBitLinearMap c))
        (affineCanonicalBasis code.variableCount left)
        (affineCanonicalBasis code.variableCount right) =
      ∑ c : Fin code.constraints.length,
        tables.polar (code.labelAt hwell c)
          (fun port => if affineScopeSelect P language code hwell c left port
            then 1 else 0)
          (fun port => if affineScopeSelect P language code hwell c right port
            then 1 else 0) := by
  let B : Fin code.constraints.length →
      BilinForm (ZMod 2) (Fin code.variableCount → ZMod 2) :=
    fun c => BooleanModFourQuadratic.pullbackPolar
      (tables.polar (code.labelAt hwell c))
      ((code.denoteWeighted language hwell).localBitLinearMap c)
  change ((∑ c : Fin code.constraints.length, B c)
      (affineCanonicalBasis code.variableCount left))
      (affineCanonicalBasis code.variableCount right) = _
  rw [LinearMap.BilinForm.sum_apply Finset.univ B]
  apply Finset.sum_congr rfl
  intro c _
  change tables.polar (code.labelAt hwell c)
      (((code.denoteWeighted language hwell).localBitLinearMap c)
        (affineCanonicalBasis code.variableCount left))
      (((code.denoteWeighted language hwell).localBitLinearMap c)
        (affineCanonicalBasis code.variableCount right)) = _
  rw [← affineLocalBitLinearMap_basis P language code hwell c left,
    ← affineLocalBitLinearMap_basis P language code hwell c right]

end SymPlGH.Bridge
