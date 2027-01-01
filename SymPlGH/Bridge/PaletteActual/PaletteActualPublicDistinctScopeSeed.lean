module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicFixedInversePlacement
public import SymPlGH.Problem.CSPFirstScopeProgram

/-!
# Bare public constraint placement when the scope has distinct variables

For a distinct-variable scope, the first-occurrence row is literally
the original scope. A fixed language seed is therefore already the
narrow diagonal needed by the public placement writer. Repeated
variables require the separate shrinking identification compiler.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- The machine's first-occurrence deduplication is the identity on a
public scope with no repeated variable IDs. -/
theorem publicFirstScope_eq_scope_of_nodup
    (item : RawConstraint) (hnodup : item.scope.Nodup) :
    item.firstScope = item.scope := by
  unfold RawConstraint.firstScope
  rw [dedupFramedList_run, List.mapIdx_eq_ofFn]
  have hget : ∀ index : Fin item.scope.length,
      index.val = item.scope.idxOf (item.scope.get index) := by
    intro index
    exact (hnodup.idxOf_getElem index.val index.isLt).symm
  simp_rw [hget]
  rw [List.ofFn_eq_map]
  simp only [ite_true]
  have hflatten (indices : List (Fin item.scope.length)) :
      (indices.map fun i => [item.scope.get i]).flatten =
        indices.map item.scope.get := by
    induction indices with
    | nil => rfl
    | cons index rest ih =>
        change item.scope.get index ::
            (rest.map fun i => [item.scope.get i]).flatten =
          item.scope.get index :: rest.map item.scope.get
        rw [ih]
  rw [hflatten, List.map_get_finRange]

/-- The bare public constraint and unary cable width are the only
runtime input. Language validity and distinctness are proof-erased. -/
abbrev PublicDistinctScopeInput (L : WeightedLanguage F d) :=
  { route : PublicScopeRouteInput //
    route.val.1.WellFormed L.toIndexedArityFamily
      (route.val.2 + 1) ∧ route.val.1.scope.Nodup }

/-- The bit encoding of `PublicDistinctScopeInput L`. -/
noncomputable def publicDistinctScopeInputBitEncoding
    (L : WeightedLanguage F d) :
    BitEncoding (PublicDistinctScopeInput L) :=
  BitEncoding.restrict publicScopeRouteInputBitEncoding _

/-- A source-paid physical placement from one public constraint with
distinct variable IDs. The finite seed table and both local crossings
are fixed compiler resources; no gadget bytes occur in the input. -/
noncomputable def publicDistinctScopePlacementWriter
    (palette : Palette F d) (L : WeightedLanguage F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (seeds : FixedActualCSPSeedResources palette L)
    (crossing inverseCrossing :
      ActualPaletteFixedWidthOperator palette 2)
    (crossingBudget inverseBudget : ℕ) :
    Program (PublicDistinctScopeInput L)
      (ActualPaletteAnyWidthOperator palette)
      (publicDistinctScopeInputBitEncoding L)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let R := publicScopeRouteInputBitEncoding
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let Item := RawConstraint.bitEncoding
  let U := unaryNatBitEncoding
  let route : Program _ _ (publicDistinctScopeInputBitEncoding L) R :=
    Program.eraseSubtype R (fun route : PublicScopeRouteInput =>
      route.val.1.WellFormed L.toIndexedArityFamily
        (route.val.2 + 1) ∧ route.val.1.scope.Nodup)
  let item : Program _ _ R Item :=
    (projectFirst Item U).restrictInput
      (predicate := fun pair : RawConstraint × ℕ =>
        ∀ value ∈ pair.1.scope, value < pair.2 + 1)
  let seed := (seeds.publicSeedProgram signatureEncoding).comp
    (item.comp route)
  exact (publicFixedInversePlacementWriter palette
    signatureEncoding crossing inverseCrossing
    crossingBudget inverseBudget).comp (route.fanout seed)

/-- The placement writer writes the placed boundary of a distinct scope. -/
@[simp] theorem publicDistinctScopePlacementWriter_run
    (palette : Palette F d) (L : WeightedLanguage F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (seeds : FixedActualCSPSeedResources palette L)
    (crossing inverseCrossing :
      ActualPaletteFixedWidthOperator palette 2)
    (crossingBudget inverseBudget : ℕ)
    (input : PublicDistinctScopeInput L) :
    (publicDistinctScopePlacementWriter palette L
      signatureEncoding seeds crossing inverseCrossing
      crossingBudget inverseBudget).run input =
      (publicFixedInversePlacementWriter palette
        signatureEncoding crossing inverseCrossing
        crossingBudget inverseBudget).run
          (input.val,
            (seeds.publicSeedProgram signatureEncoding).run
              input.val.val.1) := rfl

/-- The fixed language table reindexed along the well-formed
arity/first-scope width equality. -/
noncomputable def PublicDistinctScopeInput.seedTable
    {L : WeightedLanguage F d}
    (input : PublicDistinctScopeInput L) :
    (Fin input.val.val.1.firstScope.length → Domain d) → F :=
  fun assignment =>
    L.signature
      ⟨input.val.val.1.label, input.property.1.label_lt⟩
      (assignment ∘ Fin.cast
        (show L.arity
          ⟨input.val.val.1.label,
            input.property.1.label_lt⟩ =
          input.val.val.1.firstScope.length from by
            rw [publicFirstScope_eq_scope_of_nodup
              input.val.val.1 input.property.2]
            exact input.property.1.scopeLength.symm))

end SymPlGH.Bridge
