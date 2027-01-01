module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalNumericRotationChecker
public import SymPlGH.Core.GaussianFiniteSigmaWord

/-!
# Correctness of the physical numeric rotation checker

The checked source scope table is the row-major word of denoted CSP
occurrences. This identifies the source-paid scan with the semantic
incidence certificate. Planarity is a separate input condition.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core.Gaussian
open SymPlGH.Complexity.Structured

set_option backward.isDefEq.respectTransparency false in
private theorem physicalRawScopeRow_eq_ofFn
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    code.scopeOccurrenceRow =
      List.ofFn (fun i : Fin (Fintype.card
          (BooleanOccurrencePort (code.denoteWeighted language hwell))) =>
        (((rawInstanceCanonicalOccurrenceIndex language code hwell).symm i).variable
          (code.denoteWeighted language hwell)).val) := by
  let problem := code.denoteWeighted language hwell
  have hsource : code.scopeOccurrenceRow =
      (List.ofFn fun c : Fin code.constraints.length =>
        List.ofFn fun p : Fin (problem.arity c) =>
          (problem.variableAt c p).val).flatten := by
    rw [RawInstance.scopeOccurrenceRow, List.flatMap_def]
    conv_lhs => rw [code.constraints_eq_ofFn_constraintAt]
    rw [List.map_ofFn]
    congr 1
    apply List.ofFn_inj.mpr
    funext c
    simp only [Function.comp_apply]
    exact code.constraintAt_scope_eq_ofFn_variableAt hwell c
  rw [hsource]
  let hcard :
      (∑ c : problem.Constraint, problem.arity c) =
        Fintype.card (BooleanOccurrencePort problem) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
  have hflatten :=
    ofFn_finSigmaFinEquiv_symm_eq_flatten
      (fun c : problem.Constraint => problem.arity c)
      (fun p : BooleanOccurrencePort problem =>
        (p.variable problem).val)
  calc
    (List.ofFn fun c : Fin code.constraints.length =>
      List.ofFn fun p : Fin (problem.arity c) =>
        (problem.variableAt c p).val).flatten =
        List.ofFn (fun i : Fin (∑ c : problem.Constraint, problem.arity c) =>
          (BooleanOccurrencePort.variable problem
            (finSigmaFinEquiv.symm i)).val) := by
          change (List.ofFn fun port : problem.Constraint =>
              List.ofFn fun mode : Fin (problem.arity port) =>
                (BooleanOccurrencePort.variable problem ⟨port, mode⟩).val).flatten = _
          exact hflatten.symm
    _ = _ := by
      apply List.ext_getElem
      · simp only [List.length_ofFn]
        exact hcard
      · intro i hi hj
        simp only [List.getElem_ofFn]
        simp only [rawInstanceCanonicalOccurrenceIndex, Equiv.symm_trans_apply]
        congr 1

private theorem physicalRawScopeRow_get_canonical
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (port : BooleanOccurrencePort (code.denoteWeighted language hwell)) :
    code.scopeOccurrenceRow[
        (rawInstanceCanonicalOccurrenceIndex language code hwell port).val]? =
      some (port.variable (code.denoteWeighted language hwell)).val := by
  rw [physicalRawScopeRow_eq_ofFn language code hwell]
  simp
  have hcard :
      (∑ c : (code.denoteWeighted language hwell).Constraint,
        (code.denoteWeighted language hwell).arity c) =
      Fintype.card (BooleanOccurrencePort
        (code.denoteWeighted language hwell)) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
  simpa only [hcard] using
    (rawInstanceCanonicalOccurrenceIndex language code hwell port).isLt

private theorem physicalRawScopeRow_length
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    code.scopeOccurrenceRow.length =
      Fintype.card (BooleanOccurrencePort
        (code.denoteWeighted language hwell)) := by
  rw [physicalRawScopeRow_eq_ofFn language code hwell]
  simp

private theorem physicalRotationIds_eq_flatten
    (rows : List (List ℕ)) :
    (nestedFramedPositions rows).map (fun triple => triple.2.2) =
      rows.flatten := by
  rw [nestedFramedPositions, List.map_flatten]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_mapIdx]
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp

private theorem physicalRotationScan_iff_rows
    (source : List ℕ) (rows : List (List ℕ)) :
    (∀ triple ∈ nestedFramedPositions rows,
        source[triple.2.2]? = some triple.1) ↔
      ∀ (i : ℕ) (hi : i < rows.length) (id : ℕ),
        id ∈ rows[i] → source[id]? = some i := by
  constructor
  · intro hscan i hi id hmem
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
    have hinner : (i, (j.val, id)) ∈
        (rows[i].mapIdx fun entryIndex entry =>
          (i, (entryIndex, entry))) := by
      apply List.mem_mapIdx.mpr
      refine ⟨j.val, j.isLt, ?_⟩
      simpa only [List.get_eq_getElem] using
        congrArg (fun value => (i, (j.val, value))) hj
    have houter :
        (rows[i].mapIdx fun entryIndex entry =>
          (i, (entryIndex, entry))) ∈
        (rows.mapIdx fun rowIndex row =>
          row.mapIdx fun entryIndex entry =>
            (rowIndex, (entryIndex, entry))) := by
      apply List.mem_mapIdx.mpr
      exact ⟨i, hi, rfl⟩
    exact hscan (i, (j.val, id))
      (List.mem_flatten.mpr ⟨_, houter, hinner⟩)
  · intro hrows triple hmem
    obtain ⟨inner, houter, hinner⟩ := List.mem_flatten.mp hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp houter
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hinner
    exact hrows i hi rows[i][j] (List.getElem_mem hj)

private theorem physicalRotationFilterLength_eq_count
    (ids : List ℕ) (id : ℕ) :
    (ids.filter fun value => id = value).length = ids.count id := by
  rw [List.count_eq_length_filter]
  congr 1
  congr 1
  funext value
  simp [beq_eq_decide, eq_comm]

private theorem physicalScanCoverage_iff_numericRows
    (source : List ℕ) (rows : List (List ℕ)) :
    ((∀ triple ∈ nestedFramedPositions rows,
        source[triple.2.2]? = some triple.1) ∧
      (∀ id ∈ List.range source.length,
        (((nestedFramedPositions rows).map
          (fun triple => triple.2.2)).filter
            fun value => id = value).length = 1)) ↔
      rows.flatten.Nodup ∧
      (∀ (i : ℕ) (hi : i < rows.length) (id : ℕ),
        id ∈ rows[i] → source[id]? = some i) ∧
      (∀ id < source.length, id ∈ rows.flatten) := by
  rw [physicalRotationIds_eq_flatten,
    physicalRotationScan_iff_rows]
  simp only [List.mem_range]
  constructor
  · rintro ⟨hscan, hcover⟩
    have hbounded (id : ℕ) (hmem : id ∈ rows.flatten) :
        id < source.length := by
      obtain ⟨row, hrow, hid⟩ := List.mem_flatten.mp hmem
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_get.mp hrow
      exact (List.getElem?_eq_some_iff.mp
        (hscan i i.isLt id hid)).1
    have hnodup : rows.flatten.Nodup := by
      apply List.nodup_iff_count_eq_one.mpr
      intro id hmem
      have h := hcover id (hbounded id hmem)
      rw [physicalRotationFilterLength_eq_count] at h
      exact h
    have hcomplete (id : ℕ) (hid : id < source.length) :
        id ∈ rows.flatten := by
      have h := hcover id hid
      rw [physicalRotationFilterLength_eq_count] at h
      exact List.one_le_count_iff.mp (by omega)
    exact ⟨hnodup, hscan, hcomplete⟩
  · rintro ⟨hnodup, hscan, hcomplete⟩
    refine ⟨hscan, ?_⟩
    intro id hid
    rw [physicalRotationFilterLength_eq_count]
    exact List.count_eq_one_of_mem hnodup (hcomplete id hid)

private theorem physicalScan_flatten_nodup_of_rows_nodup
    (source : List ℕ) (rows : List (List ℕ))
    (hscan : ∀ (i : ℕ) (hi : i < rows.length) (id : ℕ),
      id ∈ rows[i] → source[id]? = some i)
    (hnodup : ∀ (i : ℕ) (hi : i < rows.length), rows[i].Nodup) :
    rows.flatten.Nodup := by
  apply List.nodup_flatten.mpr
  constructor
  · intro row hrow
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hrow
    simpa [← hi] using hnodup i.val i.isLt
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    rw [List.disjoint_left]
    intro id hidi hidj
    have hleft := hscan i hi id hidi
    have hright := hscan j hj id hidj
    have heq : i = j := Option.some.inj (hleft.symm.trans hright)
    omega

private theorem physicalRawVariableRow_get
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (rows : List (List ℕ))
    (hrows : rows.length =
      Fintype.card (code.denoteWeighted language hwell).Variable)
    (v : (code.denoteWeighted language hwell).Variable) :
    rows.get (Fin.cast hrows.symm
      (rawInstanceCanonicalVariableIndex language code hwell v)) =
      rows[v.val]'(by
        rw [hrows]
        change v.val < Fintype.card (Fin code.variableCount)
        rw [Fintype.card_fin]
        exact v.isLt) := by
  apply congrArg rows.get
  apply Fin.ext
  rfl

private theorem physicalRawNumericRows_toValid
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (rows : List (List ℕ))
    (hrowcount : rows.length = code.variableCount)
    (hflat : rows.flatten.Nodup)
    (hscan : ∀ (i : ℕ) (hi : i < rows.length) (id : ℕ),
      id ∈ rows[i] → code.scopeOccurrenceRow[id]? = some i)
    (hcover : ∀ id < code.scopeOccurrenceRow.length,
      id ∈ rows.flatten) :
    PhysicalRawVariableRotationsValid language code hwell rows := by
  let problem := code.denoteWeighted language hwell
  let variableIndex := rawInstanceCanonicalVariableIndex language code hwell
  let occurrenceIndex := rawInstanceCanonicalOccurrenceIndex language code hwell
  have hrowCount : rows.length = Fintype.card problem.Variable := by
    rw [hrowcount]
    change code.variableCount = Fintype.card (Fin code.variableCount)
    exact (Fintype.card_fin _).symm
  have hrowBound (v : problem.Variable) : v.val < rows.length := by
    rw [hrowcount]
    exact v.isLt
  have hrowNodup (i : ℕ) (hi : i < rows.length) :
      rows[i].Nodup :=
    (List.nodup_flatten.mp hflat).1 rows[i] (List.getElem_mem hi)
  have hbounded (v : problem.Variable) (id : ℕ)
      (hmem : id ∈ rows.get
        (Fin.cast hrowCount.symm (variableIndex v))) :
      id < Fintype.card (BooleanOccurrencePort problem) := by
    rw [physicalRawVariableRow_get language code hwell rows hrowCount v] at hmem
    have hlookup := hscan v.val (hrowBound v) id hmem
    have hlt := (List.getElem?_eq_some_iff.mp hlookup).1
    simpa only [physicalRawScopeRow_length language code hwell] using hlt
  refine {
    rowCount := hrowCount
    nodup := ?_
    bounded := hbounded
    atVariable := ?_
    complete := ?_ }
  · intro v
    rw [physicalRawVariableRow_get language code hwell rows hrowCount v]
    exact hrowNodup v.val (hrowBound v)
  · intro v id hmem
    have hmem' := hmem
    rw [physicalRawVariableRow_get language code hwell rows hrowCount v] at hmem'
    have hscan' := hscan v.val (hrowBound v) id hmem'
    let port : BooleanOccurrencePort problem :=
      occurrenceIndex.symm ⟨id, hbounded v id hmem⟩
    have hsource := physicalRawScopeRow_get_canonical
      language code hwell port
    have hindex : (occurrenceIndex port).val = id := by
      simp [port, occurrenceIndex]
    rw [hindex] at hsource
    have hval : (port.variable problem).val = v.val :=
      Option.some.inj (hsource.symm.trans hscan')
    exact Fin.ext hval
  · intro v port
    let id := (occurrenceIndex port.1).val
    have hsource := physicalRawScopeRow_get_canonical
      language code hwell port.1
    have hidBound : id < code.scopeOccurrenceRow.length := by
      rw [physicalRawScopeRow_length language code hwell]
      exact (occurrenceIndex port.1).isLt
    obtain ⟨row, hrow, hidrow⟩ :=
      List.mem_flatten.mp (hcover id hidBound)
    obtain ⟨i, hirow⟩ := List.mem_iff_get.mp hrow
    have hidrow' : id ∈ rows[i.val] := by
      simpa [← hirow] using hidrow
    have hscan' := hscan i.val i.isLt id hidrow'
    have hval : i.val = v.val := by
      have hsource' : code.scopeOccurrenceRow[id]? = some v.val := by
        simpa [id, port.property] using hsource
      exact Option.some.inj (hscan'.symm.trans hsource')
    rw [physicalRawVariableRow_get language code hwell rows hrowCount v]
    simpa [hval] using hidrow'

private theorem physicalRawValid_toNumericRows
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (rows : List (List ℕ))
    (valid : PhysicalRawVariableRotationsValid language code hwell rows) :
    rows.length = code.variableCount ∧
      rows.flatten.Nodup ∧
      (∀ (i : ℕ) (hi : i < rows.length) (id : ℕ),
        id ∈ rows[i] → code.scopeOccurrenceRow[id]? = some i) ∧
      (∀ id < code.scopeOccurrenceRow.length,
        id ∈ rows.flatten) := by
  let problem := code.denoteWeighted language hwell
  let variableIndex := rawInstanceCanonicalVariableIndex language code hwell
  let occurrenceIndex := rawInstanceCanonicalOccurrenceIndex language code hwell
  have hrowCount := valid.rowCount
  have hrowcount : rows.length = code.variableCount := by
    rw [hrowCount]
    change Fintype.card (Fin code.variableCount) = code.variableCount
    exact Fintype.card_fin _
  have hscan : ∀ (i : ℕ) (hi : i < rows.length) (id : ℕ),
      id ∈ rows[i] → code.scopeOccurrenceRow[id]? = some i := by
    intro i hi id hmem
    let v : problem.Variable := ⟨i, by
      rw [hrowcount] at hi
      exact hi⟩
    have hmem' : id ∈ rows.get
        (Fin.cast hrowCount.symm (variableIndex v)) := by
      rw [physicalRawVariableRow_get language code hwell rows hrowCount v]
      exact hmem
    have hbounded := valid.bounded v id hmem'
    let port : BooleanOccurrencePort problem :=
      occurrenceIndex.symm ⟨id, hbounded⟩
    have hsource := physicalRawScopeRow_get_canonical
      language code hwell port
    have hindex : (occurrenceIndex port).val = id := by
      simp [port, occurrenceIndex]
    rw [hindex] at hsource
    have hvariable := valid.atVariable v id hmem'
    change code.scopeOccurrenceRow[id]? = some v.val
    rw [← hvariable]
    exact hsource
  have hnodupRows : ∀ (i : ℕ) (hi : i < rows.length),
      rows[i].Nodup := by
    intro i hi
    let v : problem.Variable := ⟨i, by
      rw [hrowcount] at hi
      exact hi⟩
    have h := valid.nodup v
    rw [physicalRawVariableRow_get language code hwell rows hrowCount v] at h
    exact h
  have hflat := physicalScan_flatten_nodup_of_rows_nodup
    code.scopeOccurrenceRow rows hscan hnodupRows
  have hcover : ∀ id < code.scopeOccurrenceRow.length,
      id ∈ rows.flatten := by
    intro id hid
    have hid' : id < Fintype.card
        (BooleanOccurrencePort problem) := by
      simpa only [physicalRawScopeRow_length language code hwell] using hid
    let port : BooleanOccurrencePort problem :=
      occurrenceIndex.symm ⟨id, hid'⟩
    let v : problem.Variable := port.variable problem
    have hmem := valid.complete v
      (⟨port, rfl⟩ : {port : BooleanOccurrencePort problem //
        port.variable problem = v})
    have hindex : (occurrenceIndex port).val = id := by
      simp [port, occurrenceIndex]
    rw [hindex] at hmem
    apply List.mem_flatten.mpr
    refine ⟨rows.get (Fin.cast hrowCount.symm (variableIndex v)), ?_, hmem⟩
    exact List.get_mem _ _
  exact ⟨hrowcount, hflat, hscan, hcover⟩

/-- For a checked numeric CSP, the source-paid Boolean test accepts
exactly the physical cyclic variable rows that reconstruct the semantic
incidence numbering. The test does not certify planarity. -/
theorem physicalRawRotationValidityProgram_eq_true_iff_valid
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (rows : List (List ℕ)) :
    physicalRawRotationValidityProgram.run (code, rows) = true ↔
      PhysicalRawVariableRotationsValid language code hwell rows := by
  rw [physicalRawRotationValidityProgram_eq_true_iff]
  constructor
  · rintro ⟨hrowcount, hscan, hcover⟩
    obtain ⟨hflat, hscan', hcover'⟩ :=
      (physicalScanCoverage_iff_numericRows
        code.scopeOccurrenceRow rows).mp ⟨hscan, hcover⟩
    exact physicalRawNumericRows_toValid language code hwell rows
      hrowcount hflat hscan' hcover'
  · intro valid
    obtain ⟨hrowcount, hflat, hscan, hcover⟩ :=
      physicalRawValid_toNumericRows language code hwell rows valid
    obtain ⟨hscan', hcover'⟩ :=
      (physicalScanCoverage_iff_numericRows
        code.scopeOccurrenceRow rows).mpr ⟨hflat, hscan, hcover⟩
    exact ⟨hrowcount, hscan', hcover'⟩

/-- Passing the physical Boolean checker supplies the canonical local
index equivalences and the exact base incidence word printed by the
source-paid standard TM2. -/
theorem physicalRawRotationValidityProgram_baseWord_exact
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (rows : List (List ℕ))
    (haccepted : physicalRawRotationValidityProgram.run
      (code, rows) = true) :
    physicalBooleanCSPBaseWordProgram.run (code, rows) =
      encodeRawCode
        ((physicalRawVariableRotationNumbering language code hwell rows
          ((physicalRawRotationValidityProgram_eq_true_iff_valid
            language code hwell rows).mp haccepted)).rawCode
          (code.denoteWeighted language hwell)) :=
  physicalRawVariableRotationBaseWord_exact language code hwell rows
    ((physicalRawRotationValidityProgram_eq_true_iff_valid
      language code hwell rows).mp haccepted)

end SymPlGH.Bridge
