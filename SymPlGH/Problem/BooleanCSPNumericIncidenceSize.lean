module

public import SymPlGH.Problem.BooleanCSPIncidenceHolant
public import SymPlGH.Problem.CSPEncoding
public import Mathlib

/-!
# Structural size of a numeric Boolean CSP incidence graph

The public numeric CSP code pays for every variable marker and every
literal occurrence edge.  In particular, repeated variable names in
one scope still contribute distinct incidence edges.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped BigOperators Classical

variable {R : Type} [CommSemiring R]

/-- The scope length of a constraint is at most its encoding size. -/
theorem RawConstraint.scope_length_le_bitEncoding_size
    (item : RawConstraint) :
    item.scope.length ≤ RawConstraint.bitEncoding.size item := by
  have hscope :=
    length_le_listBitEncodingSize natBitEncoding item.scope
  rw [RawConstraint.bitEncoding_size]
  omega

/-- Every literal occurrence port is paid for by the complete numeric
source word, including when many ports repeat one variable name. -/
theorem RawInstance.scopeEntryCount_le_complexityBitEncoding_size
    (code : RawInstance) :
    code.scopeEntryCount ≤
      RawInstance.complexityBitEncoding.size code := by
  have htoken (items : List RawConstraint) :
      (items.map fun item => item.scope.length).sum ≤
        listEncodingTokenCount RawConstraint.bitEncoding items := by
    induction items with
    | nil => simp [listEncodingTokenCount]
    | cons item rest ih =>
        simp only [List.map_cons, List.sum_cons,
          listEncodingTokenCount]
        have hitem := item.scope_length_le_bitEncoding_size
        omega
  have h := htoken code.constraints
  rw [RawInstance.scopeEntryCount,
    RawInstance.complexityBitEncoding_size]
  have hlist := listBitEncoding_size RawConstraint.bitEncoding
    code.constraints
  omega

omit [CommSemiring R] in
/-- The numeric Boolean incidence code of a well-formed instance has one wire per variable and one
    per scope entry. -/
theorem RawInstance.numericBooleanIncidenceWire_card
    (language : WeightedLanguage R 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    Fintype.card (BooleanIncidenceWire
      (code.denoteWeighted language hwell)) =
      code.variableCount + code.scopeEntryCount := by
  rw [CSP.booleanIncidenceWire_card]
  change Fintype.card (Fin code.variableCount) +
      (∑ index : Fin code.constraints.length,
        language.arity (code.labelAt hwell index)) = _
  simp only [Fintype.card_fin]
  congr 1
  unfold RawInstance.scopeEntryCount
  conv_rhs => rw [code.constraints_eq_ofFn_constraintAt]
  rw [List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro index _
  exact (code.constraint_at_well_formed hwell index).scopeLength.symm

end SymPlGH.Problem.CSP
