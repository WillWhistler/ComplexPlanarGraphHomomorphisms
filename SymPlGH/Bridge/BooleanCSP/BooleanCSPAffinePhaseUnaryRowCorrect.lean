module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhaseUnaryEventCast
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhaseStrictEventSum
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhaseLocalCoefficients
public import Mathlib.Algebra.Module.Pi

/-!
# Correctness of the printed affine unary phase row

For a checked numeric CSP, each printed variable tag is the value of
the global quadratic phase on that variable's coordinate basis
vector. The proof uses the ordered-port quadratic expansion, so a
source variable occupying several ports receives every resulting
cross term exactly once.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core
open SymPlGH.Complexity.Structured
open LinearMap (BilinForm)

local instance (priority := high) affineUnaryRowAdd (ι : Type*) :
    AddCommMonoid (ι → ZMod 2) :=
  (Pi.addCommGroup : AddCommGroup (ι → ZMod 2)).toAddCommMonoid
local instance (priority := high) affineUnaryRowModule (ι : Type*) :
    Module (ZMod 2) (ι → ZMod 2) :=
  Pi.Function.module ι (ZMod 2) (ZMod 2)

private theorem evenLift_selected_bool
    (first second : Bool) (bit : ZMod 2) :
    (if first && second && boolOfF2 bit then (2 : ZMod 4) else 0) =
      evenLift (if first && second then bit else 0) := by
  cases first <;> cases second <;> fin_cases bit <;> decide

private theorem selectedPortPair_evenLift
    {n : ℕ} (C : BilinForm (ZMod 2) (Fin n → ZMod 2))
    (selected : Fin n → Bool) (first second : Fin n) :
    (if selected first && selected second &&
        boolOfF2
          (C (affineCanonicalBasis n first)
            (affineCanonicalBasis n second)) then
      (2 : ZMod 4) else 0) =
    evenLift
      (C (selectedPortVector selected first.val)
        (selectedPortVector selected second.val)) := by
  rw [affineSelectedPortVector_polar]
  exact evenLift_selected_bool (selected first) (selected second)
    (C (affineCanonicalBasis n first)
      (affineCanonicalBasis n second))

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K} (tables : FixedLanguageAffinePhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)

private theorem affineScopeSelect_val
    (constraint : Fin code.constraints.length)
    (vertex : Fin code.variableCount)
    (port : Fin (language.arity
      (code.labelAt hwell constraint))) :
    decide ((code.variableAt hwell constraint port).val = vertex.val) =
      affineScopeSelect P language code hwell constraint vertex port := by
  simp [affineScopeSelect, Fin.ext_iff]

private theorem range_map_eq_ofFn {A : Type*} {n : ℕ}
    (f : ℕ → A) (g : Fin n → A)
    (h : ∀ index : Fin n, f index.val = g index) :
    (List.range n).map f = List.ofFn g := by
  rw [← List.map_coe_finRange_eq_range,
    List.map_map, List.ofFn_eq_map]
  apply List.map_congr_left
  intro index _
  exact h index

private theorem phaseFin4_natCast (tag : Fin 4) :
    phaseFin4 (tag.val : ZMod 4) = tag := by
  fin_cases tag <;> decide

/-- One printed variable phase tag, interpreted modulo four, is the
global quadratic phase on its canonical variable basis vector. -/
theorem fixedAffineVariablePhaseProgram_checked_cast
    (vertex : Fin code.variableCount) :
    ((fixedAffineVariablePhaseProgram.run
      (((fixedAffineAllUnaryEventsProgram
          P language tables).run code,
        (fixedAffineAllStrictPolarEventsProgram
          P language tables).run code), vertex.val)).val : ZMod 4) =
      tables.globalPhase P language code hwell
        (affineCanonicalBasis code.variableCount vertex) := by
  rw [fixedAffineVariablePhaseProgram_cast,
    fixedAffinePrintedUnarySum_checked
      P language tables code hwell vertex,
    fixedAffinePrintedStrictPolarSum_checked
      P language tables code hwell]
  rw [tables.globalPhase_basis P language code hwell vertex]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro constraint _
  let label := code.labelAt hwell constraint
  let selected := affineScopeSelect P language code hwell constraint vertex
  change
    (∑ port : Fin (language.arity label),
      if code.variableAt hwell constraint port = vertex then
        tables.phase label
          (affineCanonicalBasis (language.arity label) port) else 0) +
      (∑ first : Fin (language.arity label),
        ∑ second : Fin (language.arity label),
          if first < second then
            (if decide ((code.variableAt hwell constraint first).val =
                  vertex.val) &&
                decide ((code.variableAt hwell constraint second).val =
                  vertex.val) &&
                boolOfF2 (tables.polar label
                  (affineCanonicalBasis (language.arity label) first)
                  (affineCanonicalBasis (language.arity label) second))
              then (2 : ZMod 4) else 0)
          else 0) =
      tables.phase label
        (fun port => if selected port then 1 else 0)
  rw [affine_selected_port_expansion
    (tables.phase label) selected]
  congr 1
  · rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro port _
    rw [affineSelectedPortVector_phase]
    simp [selected, affineScopeSelect, affineCanonicalBasis]
  · have hstrict := affine_strict_pair_fin_sum
      (n := language.arity label)
      (fun first second =>
        evenLift
          (tables.polar label
            (selectedPortVector selected first)
            (selectedPortVector selected second)))
    rw [← hstrict]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    by_cases hlt : first < second
    · have hltVal : first.val < second.val := hlt
      simp only [hlt, hltVal, ite_true]
      rw [affineScopeSelect_val P language code hwell constraint
        vertex first,
        affineScopeSelect_val P language code hwell constraint
          vertex second]
      simpa only [selected] using selectedPortPair_evenLift
        (tables.polar label) selected first second
    · simp [hlt]

/-- The complete printed phase row is the canonical global
quadratic phase on each declared variable's basis vector. -/
theorem fixedAffineGlobalUnaryPhaseRowProgram_checked :
    (fixedAffineGlobalUnaryPhaseRowProgram
      P language tables).run code =
      List.ofFn fun vertex : Fin code.variableCount =>
        phaseFin4
          (tables.globalPhase P language code hwell
            (affineCanonicalBasis code.variableCount vertex)) := by
  rw [fixedAffineGlobalUnaryPhaseRowProgram_run]
  apply range_map_eq_ofFn
  intro vertex
  let printed := fixedAffineVariablePhaseProgram.run
    (((fixedAffineAllUnaryEventsProgram
        P language tables).run code,
      (fixedAffineAllStrictPolarEventsProgram
        P language tables).run code), vertex.val)
  have hcast := fixedAffineVariablePhaseProgram_checked_cast
    P language tables code hwell vertex
  change (printed.val : ZMod 4) = _ at hcast
  change printed = _
  calc
    printed = phaseFin4 (printed.val : ZMod 4) :=
      (phaseFin4_natCast printed).symm
    _ = _ := congrArg phaseFin4 hcast

end SymPlGH.Bridge
