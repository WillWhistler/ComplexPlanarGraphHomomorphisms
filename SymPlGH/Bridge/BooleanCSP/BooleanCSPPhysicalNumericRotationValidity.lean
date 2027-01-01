module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalVariableRotationNumbering

/-!
# Numeric validity of physical Boolean CSP variable rotations

The physical rows contain natural occurrence IDs. Duplicate-freeness,
index bounds, and exact membership in each variable's incidence fiber
imply the typed-row certificate used to reconstruct local-index
equivalences. These are incidence checks; planarity remains separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {R : Type}
    (problem : WeightedInstance R 2)
    (variableIndex : problem.Variable ≃ Fin (Fintype.card problem.Variable))
    (occurrenceIndex : BooleanOccurrencePort problem ≃
      Fin (Fintype.card (BooleanOccurrencePort problem)))
    (rows : List (List ℕ))

/-- Every numeric row lists exactly the bounded occurrence IDs incident
to its semantic variable, with no repeated ID. All conditions refer to
the physically encoded natural-number rows. -/
structure BooleanCSPPhysicalNumericRotationsValid : Prop where
  rowCount : rows.length = Fintype.card problem.Variable
  nodup : ∀ v : problem.Variable,
    (rows.get (Fin.cast rowCount.symm (variableIndex v))).Nodup
  bounded : ∀ (v : problem.Variable) (id : ℕ),
    id ∈ rows.get (Fin.cast rowCount.symm (variableIndex v)) →
      id < Fintype.card (BooleanOccurrencePort problem)
  atVariable : ∀ (v : problem.Variable) (id : ℕ)
      (hmem : id ∈ rows.get
        (Fin.cast rowCount.symm (variableIndex v))),
    (occurrenceIndex.symm ⟨id, bounded v id hmem⟩).variable problem = v
  complete : ∀ (v : problem.Variable)
      (port : {port : BooleanOccurrencePort problem //
        port.variable problem = v}),
    (occurrenceIndex port.1).val ∈
      rows.get (Fin.cast rowCount.symm (variableIndex v))

namespace BooleanCSPPhysicalNumericRotationsValid

variable (valid : BooleanCSPPhysicalNumericRotationsValid problem
    variableIndex occurrenceIndex rows)

private noncomputable def liftRowItem
    (v : problem.Variable)
    (item : {id : ℕ // id ∈ rows.get
      (Fin.cast valid.rowCount.symm (variableIndex v))}) :
    {port : BooleanOccurrencePort problem //
      port.variable problem = v} :=
  ⟨occurrenceIndex.symm
      ⟨item.val, valid.bounded v item.val item.property⟩,
    valid.atVariable v item.val item.property⟩

private theorem liftRowItem_injective (v : problem.Variable) :
    Function.Injective
      (valid.liftRowItem problem variableIndex occurrenceIndex rows v) := by
  intro first second heq
  apply Subtype.ext
  have h := congrArg
    (fun port : {port : BooleanOccurrencePort problem //
      port.variable problem = v} =>
        (occurrenceIndex port.1).val) heq
  simpa [liftRowItem] using h

private theorem liftRowItem_numeric (v : problem.Variable)
    (item : {id : ℕ // id ∈ rows.get
      (Fin.cast valid.rowCount.symm (variableIndex v))}) :
    (occurrenceIndex
      (valid.liftRowItem problem variableIndex occurrenceIndex rows v item).1).val =
      item.val := by
  simp [liftRowItem]

/-- The numeric validity conditions canonically supply the typed row
required by the local-index reconstruction. -/
theorem to_typed
    (valid : BooleanCSPPhysicalNumericRotationsValid problem
      variableIndex occurrenceIndex rows) :
    BooleanCSPPhysicalVariableRotationsValid problem
      variableIndex occurrenceIndex rows := by
  refine {
    rowCount := valid.rowCount
    rowWitness := ?_ }
  intro v
  let row := rows.get (Fin.cast valid.rowCount.symm (variableIndex v))
  let lift := valid.liftRowItem problem variableIndex occurrenceIndex rows v
  refine ⟨row.attach.map lift, ?_, ?_, ?_⟩
  · exact (valid.nodup v).attach.map
      (valid.liftRowItem_injective problem variableIndex occurrenceIndex rows v)
  · intro port
    have hmem := valid.complete v port
    have hitem : (⟨(occurrenceIndex port.1).val, hmem⟩ :
        {id : ℕ // id ∈ row}) ∈ row.attach := List.mem_attach _ _
    apply List.mem_map.mpr
    refine ⟨⟨(occurrenceIndex port.1).val, hmem⟩, hitem, ?_⟩
    apply Subtype.ext
    simp [lift, liftRowItem]
  · rw [List.map_map]
    change List.map (fun item : {id : ℕ // id ∈ row} =>
      (occurrenceIndex (lift item).1).val) row.attach = row
    calc
      _ = row.attach.map Subtype.val := by
        congr 1
        funext item
        exact valid.liftRowItem_numeric problem variableIndex
          occurrenceIndex rows v item
      _ = row := by simp

end BooleanCSPPhysicalNumericRotationsValid

/-- The typed-row formulation entails exactly the same numeric checks.
Consequently the purely numeric and typed validity interfaces are
equivalent, without using a planarity theorem. -/
theorem BooleanCSPPhysicalVariableRotationsValid.toNumeric
    (valid : BooleanCSPPhysicalVariableRotationsValid problem
      variableIndex occurrenceIndex rows) :
    BooleanCSPPhysicalNumericRotationsValid problem
      variableIndex occurrenceIndex rows := by
  let typed (v : problem.Variable) := Classical.choose (valid.rowWitness v)
  have hspec (v : problem.Variable) := Classical.choose_spec (valid.rowWitness v)
  have hrow (v : problem.Variable) :
      (typed v).map (fun port => (occurrenceIndex port.1).val) =
        rows.get (Fin.cast valid.rowCount.symm (variableIndex v)) :=
    (hspec v).2.2
  have hinj (v : problem.Variable) :
      Function.Injective (fun port : {port : BooleanOccurrencePort problem //
        port.variable problem = v} => (occurrenceIndex port.1).val) := by
    intro first second heq
    apply Subtype.ext
    exact occurrenceIndex.injective (Fin.ext heq)
  have hnodup (v : problem.Variable) :
      (rows.get (Fin.cast valid.rowCount.symm (variableIndex v))).Nodup := by
    rw [← hrow v]
    exact (hspec v).1.map (hinj v)
  have hbounded (v : problem.Variable) (id : ℕ)
      (hmem : id ∈ rows.get
        (Fin.cast valid.rowCount.symm (variableIndex v))) :
      id < Fintype.card (BooleanOccurrencePort problem) := by
    rw [← hrow v] at hmem
    obtain ⟨port, _, hid⟩ := List.mem_map.mp hmem
    rw [← hid]
    exact (occurrenceIndex port.1).isLt
  have hatVariable (v : problem.Variable) (id : ℕ)
      (hmem : id ∈ rows.get
        (Fin.cast valid.rowCount.symm (variableIndex v))) :
      (occurrenceIndex.symm ⟨id, hbounded v id hmem⟩).variable problem = v := by
    have hmem' := hmem
    rw [← hrow v] at hmem'
    obtain ⟨port, _, hid⟩ := List.mem_map.mp hmem'
    have hfin : (⟨id, hbounded v id hmem⟩ :
        Fin (Fintype.card (BooleanOccurrencePort problem))) =
        occurrenceIndex port.1 := Fin.ext hid.symm
    rw [hfin, Equiv.symm_apply_apply]
    exact port.property
  have hcomplete (v : problem.Variable)
      (port : {port : BooleanOccurrencePort problem //
        port.variable problem = v}) :
      (occurrenceIndex port.1).val ∈
        rows.get (Fin.cast valid.rowCount.symm (variableIndex v)) := by
    rw [← hrow v]
    exact List.mem_map.mpr ⟨port, (hspec v).2.1 port, rfl⟩
  exact {
    rowCount := valid.rowCount
    nodup := hnodup
    bounded := hbounded
    atVariable := hatVariable
    complete := hcomplete }

/-- Canonical physical numbering of variables in a checked numeric CSP. -/
noncomputable def rawInstanceCanonicalVariableIndex
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    (code.denoteWeighted language hwell).Variable ≃
      Fin (Fintype.card (code.denoteWeighted language hwell).Variable) :=
  finCongr (by
    change code.variableCount = Fintype.card (Fin code.variableCount)
    exact (Fintype.card_fin _).symm)

/-- Canonical physical numbering of constraint occurrences. -/
noncomputable def rawInstanceCanonicalConstraintIndex
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    (code.denoteWeighted language hwell).Constraint ≃
      Fin (Fintype.card (code.denoteWeighted language hwell).Constraint) :=
  finCongr (by
    change code.constraints.length = Fintype.card (Fin code.constraints.length)
    exact (Fintype.card_fin _).symm)

/-- Scope entries receive their flattened row-major occurrence IDs. -/
noncomputable def rawInstanceCanonicalOccurrenceIndex
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    BooleanOccurrencePort (code.denoteWeighted language hwell) ≃
      Fin (Fintype.card
        (BooleanOccurrencePort (code.denoteWeighted language hwell))) :=
  finSigmaFinEquiv |>.trans (finCongr (by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rfl))

/-- Purely numeric variable-row checks for a checked CSP, using its
canonical row-major occurrence numbering. -/
abbrev PhysicalRawVariableRotationsValid
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (rows : List (List ℕ)) : Prop :=
  BooleanCSPPhysicalNumericRotationsValid
    (code.denoteWeighted language hwell)
    (rawInstanceCanonicalVariableIndex language code hwell)
    (rawInstanceCanonicalOccurrenceIndex language code hwell)
    rows

/-- The numeric checks produce a complete semantic incidence numbering
without a preexisting seed numbering. -/
noncomputable def physicalRawVariableRotationNumbering
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (rows : List (List ℕ))
    (valid : PhysicalRawVariableRotationsValid language code hwell rows) :
    BooleanCSPIncidenceCodeOrder (code.denoteWeighted language hwell) :=
  (valid.to_typed _ _ _ _).numbering _
    (rawInstanceCanonicalVariableIndex language code hwell)
    (rawInstanceCanonicalOccurrenceIndex language code hwell)
    rows
    (rawInstanceCanonicalConstraintIndex language code hwell)

/-- A checked numeric CSP and its valid physical cyclic variable rows
determine the exact base incidence word. The standard TM2 printer pays for
the word from the numeric source and rows; no seed numbering is supplied. -/
theorem physicalRawVariableRotationBaseWord_exact
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (rows : List (List ℕ))
    (valid : PhysicalRawVariableRotationsValid language code hwell rows) :
    physicalBooleanCSPBaseWordProgram.run (code, rows) =
      encodeRawCode
        ((physicalRawVariableRotationNumbering language code hwell rows valid).rawCode
          (code.denoteWeighted language hwell)) := by
  let numbering := physicalRawVariableRotationNumbering
    language code hwell rows valid
  let typed := valid.to_typed _ _ _ _
  apply typed.physicalBaseWordProgram_exact
    (code.denoteWeighted language hwell)
    (rawInstanceCanonicalVariableIndex language code hwell)
    (rawInstanceCanonicalOccurrenceIndex language code hwell)
    rows (rawInstanceCanonicalConstraintIndex language code hwell) code
  · exact rawInstance_scopeEntryCount_eq_baseEdgeCount
      language code hwell numbering
  · have hright := rawInstanceRowMajorNumbering_constraintRows
      language code hwell numbering
    have heq :
        ((rawInstanceRowMajorNumbering language code hwell numbering).rawCode
          (code.denoteWeighted language hwell)).right =
        (numbering.rawCode
          (code.denoteWeighted language hwell)).right := rfl
    rw [heq] at hright
    exact hright

end SymPlGH.Bridge
