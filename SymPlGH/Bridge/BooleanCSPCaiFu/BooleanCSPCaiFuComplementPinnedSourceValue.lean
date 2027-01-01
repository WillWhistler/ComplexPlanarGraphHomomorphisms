module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementPinnedExtract

/-!
# Semantic value of the paid two-pin source projection

The source language has the original labels followed by unit zero and
one pins.  The extractor keeps the original ordered rows and records
each pin site, including repeated pin occurrences.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.CSP

private theorem pinned_heq_fin_function_of_cast
    {K : Type} {m n : ℕ} (h : m = n)
    (first : Fin m → K) (second : Fin n → K)
    (hpoint : ∀ index, first index = second (Fin.cast h index)) :
    HEq first second := by
  cases h
  exact heq_of_eq (funext fun index => by simpa using hpoint index)

private theorem pinned_heq_apply
    {K : Type} {A B : Type} {f : A → K} {g : B → K}
    {x : A} {y : B} (hf : HEq f g) (hxy : HEq x y) :
    f x = g y := by
  cases hxy
  exact congrFun (eq_of_heq hf) x

private theorem pinned_oldFactor
    {K : Type} [Field K] (L : WeightedLanguage K 2)
    (n : ℕ) (row : RawConstraint)
    (hsource : row.WellFormed
      (((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).toIndexedArityFamily) n)
    (hold : row.WellFormed L.toIndexedArityFamily n)
    (assignment : Fin n → Fin 2) :
    row.weightAt ((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)) n assignment =
      row.weightAt L n assignment := by
  rw [RawConstraint.weightAt_checked _ _ _ hsource,
    RawConstraint.weightAt_checked _ _ _ hold]
  have hlabel :
      (⟨row.label, hsource.label_lt⟩ :
        Fin ((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).signatureCount) =
      ((⟨row.label, hold.label_lt⟩ : Fin L.signatureCount).castSucc).castSucc :=
    Fin.ext rfl
  cases hlabel
  have hsig : HEq
      (((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).signature
        ⟨row.label, hsource.label_lt⟩)
      (L.signature ⟨row.label, hold.label_lt⟩) := by
    exact HEq.trans
      ((L.withPin (0 : Fin 2)).withPin_signature_old
        (1 : Fin 2) (⟨row.label, hold.label_lt⟩ : Fin L.signatureCount).castSucc)
      (L.withPin_signature_old (0 : Fin 2)
        ⟨row.label, hold.label_lt⟩)
  have hary :
      ((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).arity
        ⟨row.label, hsource.label_lt⟩ =
      L.arity ⟨row.label, hold.label_lt⟩ :=
    hsource.scopeLength.symm.trans hold.scopeLength
  have harg : HEq
      (fun port : Fin (((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).arity
        ⟨row.label, hsource.label_lt⟩) =>
        assignment (SymPlGH.Encoding.Table.boundedEntry row.scope
          hsource.scopeLength hsource.variables_lt port))
      (fun port : Fin (L.arity ⟨row.label, hold.label_lt⟩) =>
        assignment (SymPlGH.Encoding.Table.boundedEntry row.scope
          hold.scopeLength hold.variables_lt port)) := by
    apply pinned_heq_fin_function_of_cast hary
    intro port
    congr 1
  exact pinned_heq_apply hsig harg

private theorem pinned_zeroFactor
    {K : Type} [Field K] (L : WeightedLanguage K 2)
    (n : ℕ) (row : RawConstraint)
    (hsource : row.WellFormed
      (((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).toIndexedArityFamily) n)
    (hlabel : row.label = L.signatureCount)
    (hsite : row.scope[0]?.getD 0 < n)
    (assignment : Fin n → Fin 2) :
    row.weightAt ((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)) n assignment =
      if assignment ⟨row.scope[0]?.getD 0, hsite⟩ = 0 then 1 else 0 := by
  rw [RawConstraint.weightAt_checked _ _ _ hsource]
  have hlength : row.scope.length = 1 := by
    have h := hsource.scopeLength
    change row.scope.length =
      ((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).arity
        ⟨row.label, hsource.label_lt⟩ at h
    simpa [WeightedLanguage.withPin, Fin.snoc, hlabel] using h
  have hary :
      ((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).arity
        ⟨row.label, hsource.label_lt⟩ = 1 :=
    hsource.scopeLength.symm.trans hlength
  have hlabelFin :
      (⟨row.label, hsource.label_lt⟩ :
        Fin ((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).signatureCount) =
      (Fin.last L.signatureCount).castSucc := Fin.ext hlabel
  have hsig : HEq
      (((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).signature
        ⟨row.label, hsource.label_lt⟩)
      (pinSignature (F := K) (0 : Fin 2)) := by
    have hsig0 := HEq.trans
        ((L.withPin (0 : Fin 2)).withPin_signature_old
          (1 : Fin 2) (Fin.last L.signatureCount))
        (L.withPin_signature_last (0 : Fin 2))
    exact hlabelFin.symm ▸ hsig0
  have hentry (port : Fin (((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).arity
      ⟨row.label, hsource.label_lt⟩)) :
      SymPlGH.Encoding.Table.boundedEntry row.scope
        hsource.scopeLength hsource.variables_lt port =
        ⟨row.scope[0]?.getD 0, hsite⟩ := by
    have hport : port.val = 0 := by
      have hp := port.isLt
      omega
    apply Fin.ext
    simp [SymPlGH.Encoding.Table.boundedEntry,
      SymPlGH.Encoding.Table.entry, hport,
      List.getElem?_eq_getElem (by omega : 0 < row.scope.length)]
  have harg : HEq
      (fun port : Fin (((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).arity
        ⟨row.label, hsource.label_lt⟩) =>
        assignment (SymPlGH.Encoding.Table.boundedEntry row.scope
          hsource.scopeLength hsource.variables_lt port))
      (fun _ : Fin 1 => assignment ⟨row.scope[0]?.getD 0, hsite⟩) := by
    apply pinned_heq_fin_function_of_cast hary
    intro port
    rw [hentry]
  simpa [pinSignature] using pinned_heq_apply hsig harg

private theorem pinned_oneFactor
    {K : Type} [Field K] (L : WeightedLanguage K 2)
    (n : ℕ) (row : RawConstraint)
    (hsource : row.WellFormed
      (((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).toIndexedArityFamily) n)
    (hlabel : row.label = L.signatureCount + 1)
    (hsite : row.scope[0]?.getD 0 < n)
    (assignment : Fin n → Fin 2) :
    row.weightAt ((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)) n assignment =
      if assignment ⟨row.scope[0]?.getD 0, hsite⟩ = 1 then 1 else 0 := by
  rw [RawConstraint.weightAt_checked _ _ _ hsource]
  have hlength : row.scope.length = 1 := by
    have h := hsource.scopeLength
    change row.scope.length =
      ((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).arity
        ⟨row.label, hsource.label_lt⟩ at h
    simpa [WeightedLanguage.withPin, Fin.snoc, hlabel] using h
  have hary :
      ((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).arity
        ⟨row.label, hsource.label_lt⟩ = 1 :=
    hsource.scopeLength.symm.trans hlength
  have hlabelFin :
      (⟨row.label, hsource.label_lt⟩ :
        Fin ((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).signatureCount) =
      Fin.last (L.signatureCount + 1) := Fin.ext hlabel
  have hsig : HEq
      (((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).signature
        ⟨row.label, hsource.label_lt⟩)
      (pinSignature (F := K) (1 : Fin 2)) := by
    have hsig0 := (L.withPin (0 : Fin 2)).withPin_signature_last (1 : Fin 2)
    exact hlabelFin.symm ▸ hsig0
  have hentry (port : Fin (((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).arity
      ⟨row.label, hsource.label_lt⟩)) :
      SymPlGH.Encoding.Table.boundedEntry row.scope
        hsource.scopeLength hsource.variables_lt port =
        ⟨row.scope[0]?.getD 0, hsite⟩ := by
    have hport : port.val = 0 := by
      have hp := port.isLt
      omega
    apply Fin.ext
    simp [SymPlGH.Encoding.Table.boundedEntry,
      SymPlGH.Encoding.Table.entry, hport,
      List.getElem?_eq_getElem (by omega : 0 < row.scope.length)]
  have harg : HEq
      (fun port : Fin (((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).arity
        ⟨row.label, hsource.label_lt⟩) =>
        assignment (SymPlGH.Encoding.Table.boundedEntry row.scope
          hsource.scopeLength hsource.variables_lt port))
      (fun _ : Fin 1 => assignment ⟨row.scope[0]?.getD 0, hsite⟩) := by
    apply pinned_heq_fin_function_of_cast hary
    intro port
    rw [hentry]
  simpa [pinSignature] using pinned_heq_apply hsig harg

private theorem pinned_rows_product_partition
    {K : Type} [CommMonoid K]
    (base : ℕ) (rows : List RawConstraint)
    (f : RawConstraint → K)
    (hbound : ∀ row ∈ rows, row.label < base + 2) :
    (rows.map f).prod =
      ((rows.filter (fun row => row.label < base)).map f).prod *
      ((rows.filter (fun row => row.label = base)).map f).prod *
      ((rows.filter (fun row => row.label = base + 1)).map f).prod := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
      have hrow : row.label < base + 2 := hbound row (by simp)
      have hrest : ∀ item ∈ rest, item.label < base + 2 := by
        intro item hmem
        exact hbound item (by simp [hmem])
      have htail := ih hrest
      by_cases hfirst : row.label < base
      · simp [hfirst, show row.label ≠ base by omega,
          show row.label ≠ base + 1 by omega,
          htail, mul_comm, mul_left_comm]
      · by_cases hzero : row.label = base
        · simp [hzero, htail,
            mul_assoc, mul_comm, mul_left_comm]
        · have hone : row.label = base + 1 := by omega
          simp [hone, htail,
            mul_assoc, mul_comm, mul_left_comm]

/-- The native value of a checked two-pin source is exactly the
ordinary-row value with the two extracted ordered pin-site lists. -/
theorem caiFuPinnedSource_assignmentWeight
    {K : Type} [Field K] (L : WeightedLanguage K 2)
    (source : RawInstance)
    (hsource : source.WellFormed
      (((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).toIndexedArityFamily))
    (assignment : Fin source.variableCount → Fin 2) :
    (source.denoteWeighted
      ((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)) hsource).assignmentWeight
        assignment =
      caiFuPinnedWeight
        (fun a => ((caiFuPinnedOldCode L.signatureCount source).denoteWeighted
          L (caiFuPinnedOldCode_wellFormed L source hsource)).assignmentWeight a)
        (caiFuRelativePinTypedSites
          (caiFuPinnedSites L.signatureCount source)
          (caiFuPinnedSites_bound L source hsource 0))
        (caiFuRelativePinTypedSites
          (caiFuPinnedSites (L.signatureCount + 1) source)
          (caiFuPinnedSites_bound L source hsource 1))
        assignment := by
  classical
  let old := caiFuPinnedOldCode L.signatureCount source
  let zeroRows := source.constraints.filter
    (fun row => row.label = L.signatureCount)
  let oneRows := source.constraints.filter
    (fun row => row.label = L.signatureCount + 1)
  let zeroPins := caiFuPinnedSites L.signatureCount source
  let onePins := caiFuPinnedSites (L.signatureCount + 1) source
  let hzero := caiFuPinnedSites_bound L source hsource 0
  let hone := caiFuPinnedSites_bound L source hsource 1
  let sourceFactor := fun row : RawConstraint =>
    row.weightAt ((L.withPin (0 : Fin 2)).withPin (1 : Fin 2))
      source.variableCount assignment
  let zeroFactor : ℕ → K := fun site =>
    if h : site < source.variableCount then
      if assignment ⟨site, h⟩ = 0 then 1 else 0
    else 0
  let oneFactor : ℕ → K := fun site =>
    if h : site < source.variableCount then
      if assignment ⟨site, h⟩ = 1 then 1 else 0
    else 0
  have hbound : ∀ row ∈ source.constraints,
      row.label < L.signatureCount + 2 := by
    intro row hmem
    exact (hsource.constraintWellFormed row hmem).label_lt
  have hold :
      ((source.constraints.filter
        (fun row => row.label < L.signatureCount)).map sourceFactor).prod =
      (old.constraints.map (fun row => row.weightAt L source.variableCount
        assignment)).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro row hmem
    exact pinned_oldFactor L source.variableCount row
      (hsource.constraintWellFormed row (List.mem_filter.mp hmem).1)
      ((caiFuPinnedOldCode_wellFormed L source hsource).constraintWellFormed
        row hmem) assignment
  have hzeroFactor :
      (zeroRows.map sourceFactor).prod =
        (zeroPins.map zeroFactor).prod := by
    change (zeroRows.map sourceFactor).prod =
      ((zeroRows.map (fun row => row.scope[0]?.getD 0)).map zeroFactor).prod
    rw [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro row hmem
    have hsite : row.scope[0]?.getD 0 < source.variableCount :=
      hzero _ (by
        change row.scope[0]?.getD 0 ∈ zeroPins
        unfold zeroPins caiFuPinnedSites
        exact List.mem_map.mpr ⟨row, hmem, rfl⟩)
    have hlabel : row.label = L.signatureCount :=
      of_decide_eq_true (List.mem_filter.mp hmem).2
    simpa [sourceFactor, zeroFactor, hsite] using
      pinned_zeroFactor L source.variableCount row
        (hsource.constraintWellFormed row (List.mem_filter.mp hmem).1)
        hlabel hsite assignment
  have honeFactor :
      (oneRows.map sourceFactor).prod =
        (onePins.map oneFactor).prod := by
    change (oneRows.map sourceFactor).prod =
      ((oneRows.map (fun row => row.scope[0]?.getD 0)).map oneFactor).prod
    rw [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro row hmem
    have hsite : row.scope[0]?.getD 0 < source.variableCount :=
      hone _ (by
        change row.scope[0]?.getD 0 ∈ onePins
        unfold onePins caiFuPinnedSites
        exact List.mem_map.mpr ⟨row, hmem, rfl⟩)
    have hlabel : row.label = L.signatureCount + 1 :=
      of_decide_eq_true (List.mem_filter.mp hmem).2
    simpa [sourceFactor, oneFactor, hsite] using
      pinned_oneFactor L source.variableCount row
        (hsource.constraintWellFormed row (List.mem_filter.mp hmem).1)
        hlabel hsite assignment
  have hzeroTyped :
      ((caiFuRelativePinTypedSites zeroPins hzero).map
        (fun site => if assignment site = 0 then (1 : K) else 0)).prod =
      (zeroPins.map zeroFactor).prod := by
    unfold caiFuRelativePinTypedSites
    rw [List.map_map]
    rw [← List.attach_map_val (l := zeroPins) (f := zeroFactor)]
    apply congrArg List.prod
    apply List.map_congr_left
    intro site _
    simp [zeroFactor, hzero site.val site.property]
  have honeTyped :
      ((caiFuRelativePinTypedSites onePins hone).map
        (fun site => if assignment site = 1 then (1 : K) else 0)).prod =
      (onePins.map oneFactor).prod := by
    unfold caiFuRelativePinTypedSites
    rw [List.map_map]
    rw [← List.attach_map_val (l := onePins) (f := oneFactor)]
    apply congrArg List.prod
    apply List.map_congr_left
    intro site _
    simp [oneFactor, hone site.val site.property]
  rw [RawInstance.assignmentWeight_eq_rawProduct]
  rw [pinned_rows_product_partition L.signatureCount
    source.constraints sourceFactor hbound]
  rw [hold, hzeroFactor, honeFactor]
  simp only [caiFuPinnedWeight]
  rw [RawInstance.assignmentWeight_eq_rawProduct L
    (caiFuPinnedOldCode L.signatureCount source)
    (caiFuPinnedOldCode_wellFormed L source hsource) assignment]
  change _ = _ *
    ((caiFuRelativePinTypedSites zeroPins hzero).map
      (fun site => if assignment site = 0 then (1 : K) else 0)).prod *
    ((caiFuRelativePinTypedSites onePins hone).map
      (fun site => if assignment site = 1 then (1 : K) else 0)).prod
  rw [hzeroTyped, honeTyped]
  rfl

/-- The complete source sum, including unused variables and repeated
pin occurrences, equals the extracted pinned sum. -/
theorem caiFuPinnedSource_partitionFunction
    {K : Type} [Field K] (L : WeightedLanguage K 2)
    (source : RawInstance)
    (hsource : source.WellFormed
      (((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).toIndexedArityFamily)) :
    (source.denoteWeighted
      ((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)) hsource).partitionFunction =
      ∑ assignment : Fin source.variableCount → Fin 2,
        caiFuPinnedWeight
          (fun a => ((caiFuPinnedOldCode L.signatureCount source).denoteWeighted
            L (caiFuPinnedOldCode_wellFormed L source hsource)).assignmentWeight a)
          (caiFuRelativePinTypedSites
            (caiFuPinnedSites L.signatureCount source)
            (caiFuPinnedSites_bound L source hsource 0))
          (caiFuRelativePinTypedSites
            (caiFuPinnedSites (L.signatureCount + 1) source)
            (caiFuPinnedSites_bound L source hsource 1))
          assignment := by
  classical
  unfold CSP.WeightedInstance.partitionFunction
  apply Finset.sum_congr rfl
  intro assignment _
  exact caiFuPinnedSource_assignmentWeight L source hsource assignment

/-- A checked target whose raw code is printed by the composed
standard-TM2 program. -/
noncomputable def caiFuPinnedRelativeCheckedCode
    {K : Type} [Field K] (L : WeightedLanguage K 2)
    (source : RawInstance)
    (hsource : source.WellFormed
      (((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).toIndexedArityFamily)) :
    RawInstance.CheckedInstance
      (caiFuRelativePinLanguage L).toIndexedArityFamily :=
  caiFuRelativePinCheckedCode L
    (caiFuPinnedOldCode L.signatureCount source)
    (caiFuPinnedOldCode_wellFormed L source hsource)
    (caiFuPinnedSites L.signatureCount source)
    (caiFuPinnedSites (L.signatureCount + 1) source)
    (caiFuPinnedSites_bound L source hsource 0)
    (caiFuPinnedSites_bound L source hsource 1)

/-- For a source well formed over the language with both pins, the checked relative pin code has as
    value the output of the raw relative pin program on the source. -/
@[simp] theorem caiFuPinnedRelativeCheckedCode_val
    {K : Type} [Field K] (L : WeightedLanguage K 2)
    (source : RawInstance)
    (hsource : source.WellFormed
      (((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).toIndexedArityFamily)) :
    (caiFuPinnedRelativeCheckedCode L source hsource).val =
      (caiFuPinnedRelativeRawProgram L.signatureCount).run source := by
  simp [caiFuPinnedRelativeCheckedCode,
    caiFuRelativePinCheckedCode,
    caiFuPinnedRelativeRawProgram_run,
    caiFuRelativePinRawProgram_run]

/-- The paid reference target has exactly twice the original
two-pin source value. No parity assumption on the pin occurrences is
needed; only the old tables are complement invariant. -/
theorem caiFuPinnedRelativeCheckedCode_value
    {K : Type} [Field K] (L : WeightedLanguage K 2)
    (source : RawInstance)
    (hsource : source.WellFormed
      (((L.withPin (0 : Fin 2)).withPin (1 : Fin 2)).toIndexedArityFamily))
    (hcomplement : ∀ (label : Fin L.signatureCount)
      (word : Fin (L.arity label) → Fin 2),
      L.signature label (fun port => word port + 1) =
        L.signature label word) :
    (((caiFuPinnedRelativeCheckedCode L source hsource).val).denoteWeighted
      (caiFuRelativePinLanguage L)
      (caiFuPinnedRelativeCheckedCode L source hsource).property).partitionFunction =
      (2 : K) *
        (source.denoteWeighted
          ((L.withPin (0 : Fin 2)).withPin (1 : Fin 2))
          hsource).partitionFunction := by
  unfold caiFuPinnedRelativeCheckedCode
  rw [caiFuRelativePinRawCode_partitionFunction L
    (caiFuPinnedOldCode L.signatureCount source)
    (caiFuPinnedOldCode_wellFormed L source hsource)
    (caiFuPinnedSites L.signatureCount source)
    (caiFuPinnedSites (L.signatureCount + 1) source)
    (caiFuPinnedSites_bound L source hsource 0)
    (caiFuPinnedSites_bound L source hsource 1)
    hcomplement]
  rw [caiFuPinnedSource_partitionFunction L source hsource]
  rfl

end SymPlGH.Bridge
