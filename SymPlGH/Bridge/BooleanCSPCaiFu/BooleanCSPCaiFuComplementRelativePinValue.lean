module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementRelativePinChecked
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerEncoding

/-!
# Exact value of the relative-pin numeric code

The semantic value proof reads each original row and each generated
binary row from the actual checked numeric output. The original
factor is invariant under simultaneous complement. The two reference
fibres therefore contribute the same pinned value.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {K : Type} [Field K]

private def caiFuRelativePinZeroRow
    (L : WeightedLanguage K 2) (n site : ℕ) : RawConstraint :=
  { label := L.signatureCount, scope := [site, n] }

private def caiFuRelativePinOneRow
    (L : WeightedLanguage K 2) (n site : ℕ) : RawConstraint :=
  { label := L.signatureCount + 1, scope := [site, n] }

omit [Field K] in
private theorem heq_fin_function_of_cast
    {m n : ℕ} (h : m = n)
    (first : Fin m → K) (second : Fin n → K)
    (hpoint : ∀ index, first index = second (Fin.cast h index)) :
    HEq first second := by
  cases h
  exact heq_of_eq (funext fun index => by simpa using hpoint index)

omit [Field K] in
private theorem heq_apply
    {A B : Type} {f : A → K} {g : B → K}
    {x : A} {y : B} (hf : HEq f g) (hxy : HEq x y) :
    f x = g y := by
  cases hxy
  exact congrFun (eq_of_heq hf) x

private theorem caiFuRelativePin_oldFactor
    (L : WeightedLanguage K 2)
    (item : RawConstraint) (n : ℕ)
    (hsource : item.WellFormed L.toIndexedArityFamily n)
    (htarget : item.WellFormed
      (caiFuRelativePinLanguage L).toIndexedArityFamily (n + 1))
    (assignment : Fin n → Fin 2) (reference : Fin 2) :
    item.weightAt (caiFuRelativePinLanguage L) (n + 1)
        (Fin.snoc assignment reference) =
      item.weightAt L n assignment := by
  rw [RawConstraint.weightAt_checked _ _ _ htarget,
    RawConstraint.weightAt_checked _ _ _ hsource]
  have hlabel :
      (⟨item.label, htarget.label_lt⟩ :
        Fin (caiFuRelativePinLanguage L).signatureCount) =
      ((⟨item.label, hsource.label_lt⟩ :
        Fin L.signatureCount).castSucc).castSucc := by
    apply Fin.ext
    rfl
  cases hlabel
  have hsig : HEq
      ((caiFuRelativePinLanguage L).signature
        ⟨item.label, htarget.label_lt⟩)
      (L.signature ⟨item.label, hsource.label_lt⟩) := by
    exact caiFuRelativePinLanguage_signature_old L
      ⟨item.label, hsource.label_lt⟩
  have hary :
      (caiFuRelativePinLanguage L).arity
          ⟨item.label, htarget.label_lt⟩ =
        L.arity ⟨item.label, hsource.label_lt⟩ :=
    htarget.scopeLength.symm.trans hsource.scopeLength
  have harg : HEq
      (fun port : Fin ((caiFuRelativePinLanguage L).arity
        ⟨item.label, htarget.label_lt⟩) =>
        Fin.snoc (α := fun _ : Fin (n + 1) => Fin 2)
          assignment reference
          (SymPlGH.Encoding.Table.boundedEntry item.scope
            htarget.scopeLength htarget.variables_lt port))
      (fun port : Fin (L.arity ⟨item.label, hsource.label_lt⟩) =>
        assignment
          (SymPlGH.Encoding.Table.boundedEntry item.scope
            hsource.scopeLength hsource.variables_lt port)) := by
    apply heq_fin_function_of_cast hary
    intro port
    have htargetOld :
        (SymPlGH.Encoding.Table.boundedEntry
          item.scope htarget.scopeLength htarget.variables_lt port) =
        (SymPlGH.Encoding.Table.boundedEntry
          item.scope hsource.scopeLength hsource.variables_lt
            (Fin.cast hary port)).castSucc := by
      apply Fin.ext
      simp [SymPlGH.Encoding.Table.boundedEntry,
        SymPlGH.Encoding.Table.entry]
    rw [htargetOld, Fin.snoc_castSucc]
  exact heq_apply hsig harg

private theorem caiFuRelativePin_zeroFactor
    (L : WeightedLanguage K 2) (n : ℕ) (site : Fin n)
    (hrow : (caiFuRelativePinZeroRow L n site.val).WellFormed
        (caiFuRelativePinLanguage L).toIndexedArityFamily (n + 1))
    (assignment : Fin n → Fin 2) (reference : Fin 2) :
    (caiFuRelativePinZeroRow L n site.val).weightAt
        (caiFuRelativePinLanguage L) (n + 1)
        (Fin.snoc assignment reference) =
      if assignment site = reference then 1 else 0 := by
  rw [RawConstraint.weightAt_checked _ _ _ hrow]
  have hlabel :
      (⟨L.signatureCount, hrow.label_lt⟩ :
        Fin (caiFuRelativePinLanguage L).signatureCount) =
      (Fin.last L.signatureCount).castSucc := Fin.ext rfl
  cases hlabel
  have hsig : HEq
      ((caiFuRelativePinLanguage L).signature
        (Fin.last L.signatureCount).castSucc)
      (equalitySignature (F := K) (d := 2)) := by
    exact HEq.trans
      (caiFuAppendBinaryTable_signature_old
        L.withEquality caiFuBooleanDisequalityTable
        (Fin.last L.signatureCount))
      L.withEquality_signature_last
  have hary :
      (caiFuRelativePinLanguage L).arity
        (Fin.last L.signatureCount).castSucc = 2 := by
    change
      (Fin.snoc
        (α := fun _ : Fin (L.signatureCount + 2) => ℕ)
        (Fin.snoc
          (α := fun _ : Fin (L.signatureCount + 1) => ℕ)
          L.arity 2) 2)
        (Fin.last L.signatureCount).castSucc = 2
    rw [Fin.snoc_castSucc, Fin.snoc_last]
  have harg : HEq
      (fun port : Fin ((caiFuRelativePinLanguage L).arity
        (Fin.last L.signatureCount).castSucc) =>
        Fin.snoc (α := fun _ : Fin (n + 1) => Fin 2)
          assignment reference
          (SymPlGH.Encoding.Table.boundedEntry
            [site.val, n] hrow.scopeLength hrow.variables_lt port))
      (![assignment site, reference] : Fin 2 → Fin 2) := by
    apply heq_fin_function_of_cast hary
    intro port
    have hportLt : port.val < 2 := by
      simpa only [hary] using port.isLt
    interval_cases hval : port.val
    · have hentry :
          SymPlGH.Encoding.Table.boundedEntry
            [site.val, n] hrow.scopeLength hrow.variables_lt port =
          site.castSucc := by
        apply Fin.ext
        simp [SymPlGH.Encoding.Table.boundedEntry,
          SymPlGH.Encoding.Table.entry, hval]
      rw [hentry, Fin.snoc_castSucc]
      have hcast : Fin.cast hary port = (0 : Fin 2) := Fin.ext hval
      simp [hcast]
    · have hentry :
          SymPlGH.Encoding.Table.boundedEntry
            [site.val, n] hrow.scopeLength hrow.variables_lt port =
          Fin.last n := by
        apply Fin.ext
        simp [SymPlGH.Encoding.Table.boundedEntry,
          SymPlGH.Encoding.Table.entry, hval]
      rw [hentry, Fin.snoc_last]
      have hcast : Fin.cast hary port = (1 : Fin 2) := Fin.ext hval
      simp [hcast]
  change (caiFuRelativePinLanguage L).signature
      (Fin.last L.signatureCount).castSucc
        (fun port => Fin.snoc
          (α := fun _ : Fin (n + 1) => Fin 2)
          assignment reference
          (SymPlGH.Encoding.Table.boundedEntry
            [site.val, n] hrow.scopeLength hrow.variables_lt port)) = _
  simpa [equalitySignature] using heq_apply hsig harg

private theorem caiFuRelativePin_oneFactor
    (L : WeightedLanguage K 2) (n : ℕ) (site : Fin n)
    (hrow : (caiFuRelativePinOneRow L n site.val).WellFormed
        (caiFuRelativePinLanguage L).toIndexedArityFamily (n + 1))
    (assignment : Fin n → Fin 2) (reference : Fin 2) :
    (caiFuRelativePinOneRow L n site.val).weightAt
        (caiFuRelativePinLanguage L) (n + 1)
        (Fin.snoc assignment reference) =
      if assignment site ≠ reference then 1 else 0 := by
  rw [RawConstraint.weightAt_checked _ _ _ hrow]
  have hlabel :
      (⟨L.signatureCount + 1, hrow.label_lt⟩ :
        Fin (caiFuRelativePinLanguage L).signatureCount) =
      Fin.last (L.signatureCount + 1) := Fin.ext rfl
  cases hlabel
  have hsig : HEq
      ((caiFuRelativePinLanguage L).signature
        (Fin.last (L.signatureCount + 1)))
      (caiFuBooleanDisequalityTable (K := K)) := by
    exact caiFuAppendBinaryTable_signature_last
      L.withEquality caiFuBooleanDisequalityTable
  have hary :
      (caiFuRelativePinLanguage L).arity
        (Fin.last (L.signatureCount + 1)) = 2 := by
    change
      (Fin.snoc
        (α := fun _ : Fin (L.signatureCount + 2) => ℕ)
        (Fin.snoc
          (α := fun _ : Fin (L.signatureCount + 1) => ℕ)
          L.arity 2) 2)
        (Fin.last (L.signatureCount + 1)) = 2
    rw [Fin.snoc_last]
  have harg : HEq
      (fun port : Fin ((caiFuRelativePinLanguage L).arity
        (Fin.last (L.signatureCount + 1))) =>
        Fin.snoc (α := fun _ : Fin (n + 1) => Fin 2)
          assignment reference
          (SymPlGH.Encoding.Table.boundedEntry
            [site.val, n] hrow.scopeLength hrow.variables_lt port))
      (![assignment site, reference] : Fin 2 → Fin 2) := by
    apply heq_fin_function_of_cast hary
    intro port
    have hportLt : port.val < 2 := by
      simpa only [hary] using port.isLt
    interval_cases hval : port.val
    · have hentry :
          SymPlGH.Encoding.Table.boundedEntry
            [site.val, n] hrow.scopeLength hrow.variables_lt port =
          site.castSucc := by
        apply Fin.ext
        simp [SymPlGH.Encoding.Table.boundedEntry,
          SymPlGH.Encoding.Table.entry, hval]
      rw [hentry, Fin.snoc_castSucc]
      have hcast : Fin.cast hary port = (0 : Fin 2) := Fin.ext hval
      simp [hcast]
    · have hentry :
          SymPlGH.Encoding.Table.boundedEntry
            [site.val, n] hrow.scopeLength hrow.variables_lt port =
          Fin.last n := by
        apply Fin.ext
        simp [SymPlGH.Encoding.Table.boundedEntry,
          SymPlGH.Encoding.Table.entry, hval]
      rw [hentry, Fin.snoc_last]
      have hcast : Fin.cast hary port = (1 : Fin 2) := Fin.ext hval
      simp [hcast]
  change (caiFuRelativePinLanguage L).signature
      (Fin.last (L.signatureCount + 1))
        (fun port => Fin.snoc
          (α := fun _ : Fin (n + 1) => Fin 2)
          assignment reference
          (SymPlGH.Encoding.Table.boundedEntry
            [site.val, n] hrow.scopeLength hrow.variables_lt port)) = _
  simpa [caiFuBooleanDisequalityTable] using heq_apply hsig harg

/-- The semantic pin list carries the checked numeric site bounds. -/
def caiFuRelativePinTypedSites {n : ℕ} (pins : List ℕ)
    (hbound : ∀ site ∈ pins, site < n) : List (Fin n) :=
  pins.attach.map (fun site => ⟨site.val, hbound site.val site.property⟩)

/-- The native assignment weight of the paid numeric output is exactly
the one-reference relative pin weight. This equality preserves every
source constraint and each ordered pin occurrence. -/
theorem caiFuRelativePinRawCode_assignmentWeight
    (L : WeightedLanguage K 2) (code : RawInstance)
    (hcode : code.WellFormed L.toIndexedArityFamily)
    (zeroPins onePins : List ℕ)
    (hzero : ∀ site ∈ zeroPins, site < code.variableCount)
    (hone : ∀ site ∈ onePins, site < code.variableCount)
    (htarget : (caiFuRelativePinRawCode L.signatureCount
      (code, (zeroPins, onePins))).WellFormed
        (caiFuRelativePinLanguage L).toIndexedArityFamily)
    (assignment : Fin code.variableCount → Fin 2)
    (reference : Fin 2) :
    ((caiFuRelativePinRawCode L.signatureCount
        (code, (zeroPins, onePins))).denoteWeighted
        (caiFuRelativePinLanguage L) htarget).assignmentWeight
        (Fin.snoc assignment reference) =
      caiFuRelativePinWeight
        (fun a => (code.denoteWeighted L hcode).assignmentWeight a)
        (caiFuRelativePinTypedSites zeroPins hzero)
        (caiFuRelativePinTypedSites onePins hone)
        assignment reference := by
  have htargetRaw := RawInstance.assignmentWeight_eq_rawProduct
    (caiFuRelativePinLanguage L)
      (caiFuRelativePinRawCode L.signatureCount
        (code, (zeroPins, onePins))) htarget
      (Fin.snoc assignment reference)
  refine htargetRaw.trans ?_
  simp only [caiFuRelativePinWeight, caiFuRelativePinRawCode,
    List.map_append, List.prod_append, List.map_map]
  rw [RawInstance.assignmentWeight_eq_rawProduct L code hcode]
  have hold :
      (code.constraints.map (fun item =>
        item.weightAt (caiFuRelativePinLanguage L)
          (code.variableCount + 1) (Fin.snoc assignment reference))).prod =
      (code.constraints.map (fun item =>
        item.weightAt L code.variableCount assignment)).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro item hitem
    exact caiFuRelativePin_oldFactor L item code.variableCount
      (hcode.constraintWellFormed item hitem)
      (htarget.constraintWellFormed item (by
        simp only [caiFuRelativePinRawCode, List.mem_append]
        exact Or.inl (Or.inl hitem))) assignment reference
  rw [hold]
  have hzeroProd :
      (zeroPins.map (fun site =>
        (caiFuRelativePinZeroRow L code.variableCount site).weightAt
          (caiFuRelativePinLanguage L) (code.variableCount + 1)
          (Fin.snoc assignment reference))).prod =
      ((caiFuRelativePinTypedSites zeroPins hzero).map
        (fun site => if assignment site = reference then (1 : K) else 0)).prod := by
    rw [← List.attach_map_val (l := zeroPins)
      (f := fun site =>
        (caiFuRelativePinZeroRow L code.variableCount site).weightAt
          (caiFuRelativePinLanguage L) (code.variableCount + 1)
          (Fin.snoc assignment reference))]
    unfold caiFuRelativePinTypedSites
    rw [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro site _
    exact caiFuRelativePin_zeroFactor L code.variableCount
      ⟨site.val, hzero site.val site.property⟩
      (htarget.constraintWellFormed _ (by
        simp only [caiFuRelativePinRawCode, List.mem_append,
          List.mem_map]
        exact Or.inl (Or.inr ⟨site.val, site.property, rfl⟩)))
      assignment reference
  have honeProd :
      (onePins.map (fun site =>
        (caiFuRelativePinOneRow L code.variableCount site).weightAt
          (caiFuRelativePinLanguage L) (code.variableCount + 1)
          (Fin.snoc assignment reference))).prod =
      ((caiFuRelativePinTypedSites onePins hone).map
        (fun site => if assignment site ≠ reference then (1 : K) else 0)).prod := by
    rw [← List.attach_map_val (l := onePins)
      (f := fun site =>
        (caiFuRelativePinOneRow L code.variableCount site).weightAt
          (caiFuRelativePinLanguage L) (code.variableCount + 1)
          (Fin.snoc assignment reference))]
    unfold caiFuRelativePinTypedSites
    rw [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro site _
    exact caiFuRelativePin_oneFactor L code.variableCount
      ⟨site.val, hone site.val site.property⟩
      (htarget.constraintWellFormed _ (by
        simp only [caiFuRelativePinRawCode, List.mem_append,
          List.mem_map]
        exact Or.inr ⟨site.val, site.property, rfl⟩))
      assignment reference
  simpa only [Function.comp_def, caiFuRelativePinZeroRow,
    caiFuRelativePinOneRow] using
    congrArg₂ (fun a b : K =>
      (code.constraints.map (fun item =>
        item.weightAt L code.variableCount assignment)).prod * a * b)
      hzeroProd honeProd

/-- Complement covariance of every source table gives complement
covariance of the complete source assignment product. Repeated scope
entries are read at their actual numeric positions. -/
theorem caiFuRelativePin_sourceWeight_complement
    (L : WeightedLanguage K 2) (code : RawInstance)
    (hcode : code.WellFormed L.toIndexedArityFamily)
    (hcomplement : ∀ (label : Fin L.signatureCount)
      (word : Fin (L.arity label) → Fin 2),
      L.signature label (fun port => word port + 1) =
        L.signature label word)
    (assignment : Fin code.variableCount → Fin 2) :
    (code.denoteWeighted L hcode).assignmentWeight
      (caiFuComplementAssignment assignment) =
    (code.denoteWeighted L hcode).assignmentWeight assignment := by
  rw [RawInstance.assignmentWeight_eq_rawProduct L code hcode,
    RawInstance.assignmentWeight_eq_rawProduct L code hcode]
  apply congrArg List.prod
  apply List.map_congr_left
  intro item hitem
  have hrow := hcode.constraintWellFormed item hitem
  rw [RawConstraint.weightAt_checked L code.variableCount item hrow,
    RawConstraint.weightAt_checked L code.variableCount item hrow]
  exact hcomplement _ _

/-- The paid relative-pin writer has partition value exactly twice
the old pinned sum. The fresh reference is summed once, even when
there are no pin rows or some old variables are unused. -/
theorem caiFuRelativePinRawCode_partitionFunction
    (L : WeightedLanguage K 2) (code : RawInstance)
    (hcode : code.WellFormed L.toIndexedArityFamily)
    (zeroPins onePins : List ℕ)
    (hzero : ∀ site ∈ zeroPins, site < code.variableCount)
    (hone : ∀ site ∈ onePins, site < code.variableCount)
    (hcomplement : ∀ (label : Fin L.signatureCount)
      (word : Fin (L.arity label) → Fin 2),
      L.signature label (fun port => word port + 1) =
        L.signature label word) :
    ((caiFuRelativePinCheckedCode L code hcode zeroPins onePins
      hzero hone).val.denoteWeighted
        (caiFuRelativePinLanguage L)
        (caiFuRelativePinCheckedCode L code hcode zeroPins onePins
          hzero hone).property).partitionFunction =
      (2 : K) *
        ∑ assignment : Fin code.variableCount → Fin 2,
          caiFuPinnedWeight
            (fun a => (code.denoteWeighted L hcode).assignmentWeight a)
            (caiFuRelativePinTypedSites zeroPins hzero)
            (caiFuRelativePinTypedSites onePins hone)
            assignment := by
  classical
  let target := caiFuRelativePinCheckedCode L code hcode
    zeroPins onePins hzero hone
  let targetWeight := (target.val.denoteWeighted
    (caiFuRelativePinLanguage L) target.property).assignmentWeight
  have hsum :
      (∑ full : Fin (code.variableCount + 1) → Fin 2,
          targetWeight full) =
        ∑ pair : Fin 2 × (Fin code.variableCount → Fin 2),
          targetWeight (Fin.snoc pair.2 pair.1) := by
    symm
    exact Fintype.sum_equiv
      (Fin.snocEquiv (fun _ : Fin (code.variableCount + 1) => Fin 2))
      (fun pair => targetWeight (Fin.snoc pair.2 pair.1))
      targetWeight (by intro pair; rfl)
  change (∑ full, targetWeight full) = _
  have hpoint (reference : Fin 2)
      (assignment : Fin code.variableCount → Fin 2) :
      targetWeight (Fin.snoc assignment reference) =
        caiFuRelativePinWeight
          (fun a => (code.denoteWeighted L hcode).assignmentWeight a)
          (caiFuRelativePinTypedSites zeroPins hzero)
          (caiFuRelativePinTypedSites onePins hone)
          assignment reference := by
    exact caiFuRelativePinRawCode_assignmentWeight L code hcode
      zeroPins onePins hzero hone
      (caiFuRelativePinRawCode_wellFormed L code hcode
        zeroPins onePins hzero hone)
      assignment reference
  refine hsum.trans ?_
  calc
    (∑ pair : Fin 2 × (Fin code.variableCount → Fin 2),
      targetWeight (Fin.snoc pair.2 pair.1)) =
        ∑ reference : Fin 2,
          ∑ assignment : Fin code.variableCount → Fin 2,
            targetWeight (Fin.snoc assignment reference) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ reference : Fin 2,
          ∑ assignment : Fin code.variableCount → Fin 2,
            caiFuRelativePinWeight
              (fun a => (code.denoteWeighted L hcode).assignmentWeight a)
              (caiFuRelativePinTypedSites zeroPins hzero)
              (caiFuRelativePinTypedSites onePins hone)
              assignment reference := by
      apply Finset.sum_congr rfl
      intro reference _
      apply Finset.sum_congr rfl
      intro assignment _
      exact hpoint reference assignment
    _ = _ := caiFuRelativePinSum_eq_two_pinned
      (fun a => (code.denoteWeighted L hcode).assignmentWeight a)
      (caiFuRelativePin_sourceWeight_complement L code hcode hcomplement)
      (caiFuRelativePinTypedSites zeroPins hzero)
      (caiFuRelativePinTypedSites onePins hone)

end SymPlGH.Bridge
