module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhaseEventChecked
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhaseLocalCoefficients
public import SymPlGH.Core.Boolean.BooleanModFourSelectedPortExpansion
public import Mathlib.Algebra.Module.Pi

/-!
# Correctness of the printed affine polar matrix

The source-paid matrix cell XORs every physical ordered port-pair
event tagged by its two declared variables. The resulting Boolean
entry is the global pulled-back polar coefficient in the canonical
variable basis, including repeated scope variables and diagonal
entries.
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

local instance (priority := high) affinePolarMatrixAdd (ι : Type*) :
    AddCommMonoid (ι → ZMod 2) :=
  (Pi.addCommGroup : AddCommGroup (ι → ZMod 2)).toAddCommMonoid
local instance (priority := high) affinePolarMatrixModule (ι : Type*) :
    Module (ZMod 2) (ι → ZMod 2) :=
  Pi.Function.module ι (ZMod 2) (ZMod 2)

private theorem boolToF2_foldl_xor
    (bits : List Bool) (initial : Bool) :
    boolToF2 (bits.foldl Bool.xor initial) =
      boolToF2 initial + (bits.map boolToF2).sum := by
  induction bits generalizing initial with
  | nil => simp
  | cons bit rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, boolToF2_xor]
      ring

private theorem boolToF2_eventParity
    (events : List IndexedBooleanPairRow) (position : ℕ × ℕ) :
    boolToF2 (booleanCurveEventParity events position) =
      (events.map fun event =>
        boolToF2 (booleanCurveEventHit position event)).sum := by
  simp [booleanCurveEventParity, boolToF2_foldl_xor,
    List.map_map, Function.comp_def]

private theorem sum_flatten_map {A M : Type*} [AddCommMonoid M]
    (rows : List (List A)) (f : A → M) :
    ((rows.flatten).map f).sum =
      (rows.map fun row => (row.map f).sum).sum := by
  induction rows with
  | nil => simp
  | cons row rest _ => simp [List.sum_append, Function.comp_def]

private theorem range_map_eq_ofFn {A : Type*} {n : ℕ}
    (f : ℕ → A) (g : Fin n → A)
    (h : ∀ index : Fin n, f index.val = g index) :
    (List.range n).map f = List.ofFn g := by
  rw [← List.map_coe_finRange_eq_range,
    List.map_map, List.ofFn_eq_map]
  apply List.map_congr_left
  intro index _
  exact h index

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K} (tables : FixedLanguageAffinePhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)

/-- One checked local polar event contributes its coefficient exactly
when both stored variable IDs match the requested ordered pair. -/
theorem polarEventHit_checked
    (constraint : Fin code.constraints.length)
    (first second : Fin (language.arity
      (code.labelAt hwell constraint)))
    (left right : Fin code.variableCount) :
    boolToF2 (booleanCurveEventHit (left.val, right.val)
      (((code.variableAt hwell constraint first).val,
        (code.variableAt hwell constraint second).val),
        boolOfF2
          (tables.polar (code.labelAt hwell constraint)
            (affineCanonicalBasis
              (language.arity (code.labelAt hwell constraint)) first)
            (affineCanonicalBasis
              (language.arity (code.labelAt hwell constraint)) second)))) =
      if affineScopeSelect P language code hwell constraint left first &&
          affineScopeSelect P language code hwell constraint right second then
        tables.polar (code.labelAt hwell constraint)
          (affineCanonicalBasis
            (language.arity (code.labelAt hwell constraint)) first)
          (affineCanonicalBasis
            (language.arity (code.labelAt hwell constraint)) second)
      else 0 := by
  simp only [affineScopeSelect, Fin.ext_iff]
  by_cases hfirst : (code.variableAt hwell constraint first).val = left.val <;>
    by_cases hsecond :
      (code.variableAt hwell constraint second).val = right.val <;>
    simp [booleanCurveEventHit, hfirst, hsecond]

/-- Summing an arbitrary coordinate function over all physically
printed polar events is the canonical finite triple sum over checked
constraints and ordered local ports. -/
theorem fixedAffinePrintedPolarSum_checked
    (f : IndexedBooleanPairRow → ZMod 2) :
    (((fixedAffineAllPolarEventsProgram P language tables).run code).map
      f).sum =
      ∑ constraint : Fin code.constraints.length,
        ∑ first : Fin (language.arity
            (code.labelAt hwell constraint)),
          ∑ second : Fin (language.arity
              (code.labelAt hwell constraint)),
            f (((code.variableAt hwell constraint first).val,
              (code.variableAt hwell constraint second).val),
              boolOfF2
                (tables.polar (code.labelAt hwell constraint)
                  (affineCanonicalBasis
                    (language.arity
                      (code.labelAt hwell constraint)) first)
                  (affineCanonicalBasis
                    (language.arity
                      (code.labelAt hwell constraint)) second))) := by
  rw [fixedAffineAllPolarEventsProgram_checked
    P language tables code hwell, sum_flatten_map]
  simp only [List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro constraint _
  simp only [Function.comp_def]
  rw [sum_flatten_map]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def]

/-- At each ordered pair of declared variables, the XOR of printed
events is exactly the global pulled-back polar coefficient in F₂. -/
theorem fixedAffineGlobalPolarCell_checked
    (left right : Fin code.variableCount) :
    boolToF2
      ((fixedAffineGlobalPolarCellProgram).run
        (((fixedAffineAllPolarEventsProgram
            P language tables).run code, left.val), right.val)) =
      (∑ constraint : Fin code.constraints.length,
        BooleanModFourQuadratic.pullbackPolar
          (tables.polar (code.labelAt hwell constraint))
          ((code.denoteWeighted language hwell).localBitLinearMap
            constraint))
        (affineCanonicalBasis code.variableCount left)
        (affineCanonicalBasis code.variableCount right) := by
  rw [fixedAffineGlobalPolarCellProgram_run,
    boolToF2_eventParity,
    fixedAffinePrintedPolarSum_checked P language tables code hwell]
  rw [tables.globalPolar_basis P language code hwell left right]
  apply Finset.sum_congr rfl
  intro constraint _
  rw [affineSelectedPortPolarExpansion_fin
    (tables.polar (code.labelAt hwell constraint))
    (affineScopeSelect P language code hwell constraint left)
    (affineScopeSelect P language code hwell constraint right)]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  exact polarEventHit_checked P language tables code hwell
    constraint first second left right

/-- The complete printed square table is the canonical pulled-back
polar matrix, including all diagonal entries. -/
theorem fixedAffineGlobalPolarMatrixProgram_checked :
    (fixedAffineGlobalPolarMatrixProgram
      P language tables).run code =
      booleanMatrixOfFn fun left right : Fin code.variableCount =>
        boolOfF2
          ((∑ constraint : Fin code.constraints.length,
            BooleanModFourQuadratic.pullbackPolar
              (tables.polar (code.labelAt hwell constraint))
              ((code.denoteWeighted language hwell).localBitLinearMap
                constraint))
            (affineCanonicalBasis code.variableCount left)
            (affineCanonicalBasis code.variableCount right)) := by
  rw [fixedAffineGlobalPolarMatrixProgram_run]
  change (List.range code.variableCount).map
      (fun left => (List.range code.variableCount).map
        (fun right => booleanCurveEventParity
          ((fixedAffineAllPolarEventsProgram
            P language tables).run code) (left, right))) =
    List.ofFn (fun left : Fin code.variableCount =>
      List.ofFn (fun right : Fin code.variableCount =>
        boolOfF2
          ((∑ constraint : Fin code.constraints.length,
            BooleanModFourQuadratic.pullbackPolar
              (tables.polar (code.labelAt hwell constraint))
              ((code.denoteWeighted language hwell).localBitLinearMap
                constraint))
            (affineCanonicalBasis code.variableCount left)
            (affineCanonicalBasis code.variableCount right))))
  apply range_map_eq_ofFn
  intro left
  apply range_map_eq_ofFn
  intro right
  let events := (fixedAffineAllPolarEventsProgram
    P language tables).run code
  have hcell := fixedAffineGlobalPolarCell_checked
    P language tables code hwell left right
  change boolToF2 (booleanCurveEventParity events
    (left.val, right.val)) = _ at hcell
  calc
    booleanCurveEventParity events (left.val, right.val) =
        boolOfF2 (boolToF2
          (booleanCurveEventParity events (left.val, right.val))) := by
            cases booleanCurveEventParity events
              (left.val, right.val) <;> decide
    _ = _ := congrArg boolOfF2 hcell

end SymPlGH.Bridge
