module

public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSPSubstitution
public import SymPlGH.Problem.CSPEncoding

/-!
# Numbered CSP code for one fixed open-witness substitution

Source variables keep their numeric indices. Each source constraint
receives a disjoint block of internal variables and one occurrence of
each witness constraint. The construction prints a checked code over
the original language.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical BigOperators
open CSP

/-- The arity family of a one-table CSP source. -/
def fixedTableFamily (arity : ℕ) : IndexedArityFamily where
  signatureCount := 1
  arity := fun _ => arity

/-- The one-table source language. -/
def fixedTableLanguage {F : Type*} {d arity : ℕ}
    (f : (Fin arity → Fin d) → F) : WeightedLanguage F d where
  signatureCount := 1
  arity := fun _ => arity
  signature := fun _ => f

/-- The indexed arity family of the fixed table language of a function of arity `arity` is the
    fixed table family of that arity. -/
@[simp] theorem fixedTableLanguage_family
    {F : Type*} {d arity : ℕ}
    (f : (Fin arity → Fin d) → F) :
    (fixedTableLanguage f).toIndexedArityFamily =
      fixedTableFamily arity := rfl

/-- The native fixed-table CSP denoted by a checked numeric source. -/
def RawInstance.fixedTableCSP
    {d arity : ℕ}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity)) : FixedTableCSP d arity where
  Variable := Fin source.val.variableCount
  Constraint := Fin source.val.constraints.length
  variableAt c port := source.val.variableAt source.property c port

/-- The partition function of a fixed table instance equals the value of its fixed table CSP at
    `f`. -/
@[simp] theorem RawInstance.fixedTableCSP_value
    {F : Type*} [Field F] {d arity : ℕ}
    (f : (Fin arity → Fin d) → F)
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity)) :
    (source.val.denoteWeighted (fixedTableLanguage f)
      source.property).partitionFunction =
        (RawInstance.fixedTableCSP (d := d) source).value f := by
  rfl

/-- The numbered output variable count. -/
def openCSPSubstitutionVariableCount
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance) (W : OpenCSPWitness L arity) : ℕ :=
  source.variableCount +
    source.constraints.length * Fintype.card W.Internal

/-- The numbered output constraint count. -/
def openCSPSubstitutionConstraintCount
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance) (W : OpenCSPWitness L arity) : ℕ :=
  source.constraints.length * Fintype.card W.Constraint

/-- Numeric index of one substituted witness variable. -/
noncomputable def openCSPSubstitutionVariable
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity)
    (occ : Fin source.val.constraints.length)
    (position : Fin arity ⊕ W.Internal) :
    Fin (openCSPSubstitutionVariableCount source.val W) :=
  match position with
  | .inl boundary =>
      Fin.castAdd _ (source.val.variableAt source.property occ boundary)
  | .inr internal =>
      Fin.natAdd source.val.variableCount
        (finProdFinEquiv
          (occ, (Fintype.equivFin W.Internal) internal))

/-- Ordered numeric scope of one copied witness constraint. -/
noncomputable def openCSPSubstitutionScope
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity)
    (occ : Fin source.val.constraints.length)
    (wc : W.Constraint) : List ℕ :=
  List.ofFn fun port =>
    (openCSPSubstitutionVariable source W occ
      (W.variableAt wc port)).val

/-- One printed original-language constraint occurrence. -/
noncomputable def openCSPSubstitutionConstraint
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity)
    (occ : Fin source.val.constraints.length)
    (wc : W.Constraint) : RawConstraint where
  label := (W.label wc).val
  scope := openCSPSubstitutionScope source W occ wc

/-- Canonical edge-major raw code for the substituted CSP. -/
noncomputable def openCSPSubstitutionRawCode
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity) : RawInstance where
  variableCount := openCSPSubstitutionVariableCount source.val W
  constraints := List.ofFn fun slot :
      Fin (openCSPSubstitutionConstraintCount source.val W) =>
    let pair := finProdFinEquiv.symm slot
    openCSPSubstitutionConstraint source W pair.1
      ((Fintype.equivFin W.Constraint).symm pair.2)

/-- Each constraint of the substituted code is well formed for the substituted variable count. -/
theorem openCSPSubstitutionConstraint_wellFormed
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity)
    (occ : Fin source.val.constraints.length)
    (wc : W.Constraint) :
    (openCSPSubstitutionConstraint source W occ wc).WellFormed
      L.toIndexedArityFamily
      (openCSPSubstitutionVariableCount source.val W) := by
  refine { label_lt := ?_, scopeLength := ?_, variables_lt := ?_ }
  · exact (W.label wc).isLt
  · simp [openCSPSubstitutionConstraint,
      openCSPSubstitutionScope]
  · intro value hvalue
    obtain ⟨port, rfl⟩ := List.mem_ofFn.mp hvalue
    exact (openCSPSubstitutionVariable source W occ
      (W.variableAt wc port)).isLt

/-- Substituting an open witness into a checked source gives a well-formed CSP code. -/
theorem openCSPSubstitutionRawCode_wellFormed
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity) :
    (openCSPSubstitutionRawCode source W).WellFormed
      L.toIndexedArityFamily := by
  constructor
  intro item hitem
  obtain ⟨slot, rfl⟩ := List.mem_ofFn.mp hitem
  exact openCSPSubstitutionConstraint_wellFormed source W
    (finProdFinEquiv.symm slot).1
    ((Fintype.equivFin W.Constraint).symm
      (finProdFinEquiv.symm slot).2)

/-- Checked original-language output code. -/
noncomputable def openCSPSubstitutionCheckedCode
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity) :
    RawInstance.CheckedInstance L.toIndexedArityFamily :=
  ⟨openCSPSubstitutionRawCode source W,
    openCSPSubstitutionRawCode_wellFormed source W⟩

/-- Match semantic substituted variables to the numbered output
variables. -/
noncomputable def openCSPSubstitutionVariableEquiv
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance)
    (W : OpenCSPWitness L arity) :
    (Fin source.variableCount ⊕
      (Fin source.constraints.length × W.Internal)) ≃
      Fin (openCSPSubstitutionVariableCount source W) :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _)
      (Fintype.equivFin W.Internal)).trans finProdFinEquiv)).trans
    finSumFinEquiv

/-- Source variables come first among the variables of the substituted code. -/
@[simp] theorem openCSPSubstitutionVariableEquiv_inl
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance) (W : OpenCSPWitness L arity)
    (v : Fin source.variableCount) :
    openCSPSubstitutionVariableEquiv source W (Sum.inl v) =
      Fin.castAdd _ v := by
  change finSumFinEquiv (Sum.inl v) = _
  rfl

/-- The internal variables of each witness occurrence follow the source variables, indexed by
    occurrence and internal variable. -/
@[simp] theorem openCSPSubstitutionVariableEquiv_inr
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance) (W : OpenCSPWitness L arity)
    (occ : Fin source.constraints.length) (internal : W.Internal) :
    openCSPSubstitutionVariableEquiv source W
        (Sum.inr (occ, internal)) =
      Fin.natAdd source.variableCount
        (finProdFinEquiv
          (occ, (Fintype.equivFin W.Internal) internal)) := by
  change finSumFinEquiv
    (Sum.inr (finProdFinEquiv
      (occ, (Fintype.equivFin W.Internal) internal))) = _
  rfl

/-- Match numbered output constraints to pairs of source occurrences
and witness constraints. -/
noncomputable def openCSPSubstitutionConstraintEquiv
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance)
    (W : OpenCSPWitness L arity) :
    Fin (openCSPSubstitutionConstraintCount source W) ≃
      Fin source.constraints.length × W.Constraint :=
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr (Equiv.refl _)
      (Fintype.equivFin W.Constraint).symm)

/-- The substituted instance has as many constraints as the substitution constraint count. -/
@[simp] theorem openCSPSubstitutionRawCode_constraints_length
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity) :
    (openCSPSubstitutionRawCode source W).constraints.length =
      openCSPSubstitutionConstraintCount source.val W := by
  simp [openCSPSubstitutionRawCode]

/-- The constraint of the substituted raw code at a slot is the substitution constraint for the
    source occurrence and witness constraint that the slot corresponds to. -/
@[simp] theorem openCSPSubstitutionRawCode_constraintAt
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity)
    (slot : Fin (openCSPSubstitutionConstraintCount source.val W)) :
    (openCSPSubstitutionRawCode source W).constraintAt
        ⟨slot.val, by simp⟩ =
      openCSPSubstitutionConstraint source W
        (openCSPSubstitutionConstraintEquiv source.val W slot).1
        (openCSPSubstitutionConstraintEquiv source.val W slot).2 := by
  simp [RawInstance.constraintAt, openCSPSubstitutionRawCode,
    Encoding.Table.entry,
    openCSPSubstitutionConstraintEquiv]
  rfl

/-- A substituted variable is the variable equivalence applied to the source variable at a boundary
    position, or to the pair of occurrence and internal variable at an internal position. -/
@[simp] theorem openCSPSubstitutionVariable_eq_equiv
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity)
    (occ : Fin source.val.constraints.length)
    (position : Fin arity ⊕ W.Internal) :
    openCSPSubstitutionVariable source W occ position =
      openCSPSubstitutionVariableEquiv source.val W
        (Sum.elim
          (fun boundary =>
            Sum.inl (source.val.variableAt
              source.property occ boundary))
          (fun internal => Sum.inr (occ, internal))
          position) := by
  cases position with
  | inl boundary =>
      change Fin.castAdd _
        (source.val.variableAt source.property occ boundary) =
        openCSPSubstitutionVariableEquiv source.val W
          (Sum.inl (source.val.variableAt
            source.property occ boundary))
      rw [openCSPSubstitutionVariableEquiv_inl]
  | inr internal =>
      change Fin.natAdd source.val.variableCount
        (finProdFinEquiv
          (occ, (Fintype.equivFin W.Internal) internal)) =
        openCSPSubstitutionVariableEquiv source.val W
          (Sum.inr (occ, internal))
      rw [openCSPSubstitutionVariableEquiv_inr]

/-- Each constraint slot of the substituted code carries the label of the corresponding witness
    constraint. -/
@[simp] theorem openCSPSubstitutionRawCode_labelAt
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity)
    (slot : Fin (openCSPSubstitutionConstraintCount source.val W)) :
    (openCSPSubstitutionRawCode source W).labelAt
        (openCSPSubstitutionRawCode_wellFormed source W)
        ⟨slot.val, by simp⟩ =
      W.label
        (openCSPSubstitutionConstraintEquiv source.val W slot).2 := by
  apply Fin.ext
  simp [RawInstance.labelAt,
    openCSPSubstitutionRawCode_constraintAt,
    openCSPSubstitutionConstraint]

/-- A decoded numeric scope entry is the index assigned to the
corresponding semantic substituted variable. -/
theorem openCSPSubstitutionRawCode_variableAt
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity)
    (slot : Fin (openCSPSubstitutionConstraintCount source.val W))
    (port : Fin (L.arity
      (W.label (openCSPSubstitutionConstraintEquiv
        source.val W slot).2))) :
    (openCSPSubstitutionRawCode source W).variableAt
        (openCSPSubstitutionRawCode_wellFormed source W)
        ⟨slot.val, by simp⟩
        (Fin.cast (by
          rw [openCSPSubstitutionRawCode_labelAt]) port) =
      openCSPSubstitutionVariable source W
        (openCSPSubstitutionConstraintEquiv source.val W slot).1
        (W.variableAt
          (openCSPSubstitutionConstraintEquiv source.val W slot).2
          port) := by
  apply Fin.ext
  unfold RawInstance.variableAt
  simp only [Encoding.Table.boundedEntry]
  simp only [openCSPSubstitutionRawCode_constraintAt]
  change Encoding.Table.entry
      (List.ofFn fun p =>
        (openCSPSubstitutionVariable source W
          (openCSPSubstitutionConstraintEquiv source.val W slot).1
          (W.variableAt
            (openCSPSubstitutionConstraintEquiv source.val W slot).2
            p)).val) _ _ = _
  simp only [Encoding.Table.entry, List.getElem_ofFn]
  congr 1

/-- Reindex a numbered output assignment by the semantic substituted
variable equivalence. -/
noncomputable def openCSPSubstitutionAssignmentEquiv
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity) :
    (Fin (openCSPSubstitutionVariableCount source.val W) → Fin d) ≃
      (Fin source.val.variableCount ⊕
        (Fin source.val.constraints.length × W.Internal) → Fin d) :=
  Equiv.arrowCongr
    (openCSPSubstitutionVariableEquiv source.val W).symm
    (Equiv.refl _)

/-- The assignment equivalence of the substituted code reads each variable through the variable
    equivalence. -/
@[simp] theorem openCSPSubstitutionAssignmentEquiv_apply
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity)
    (assignment : Fin
      (openCSPSubstitutionVariableCount source.val W) → Fin d)
    (position : Fin source.val.variableCount ⊕
      (Fin source.val.constraints.length × W.Internal)) :
    (openCSPSubstitutionAssignmentEquiv source W assignment)
        position =
      assignment
        (openCSPSubstitutionVariableEquiv source.val W
          position) := by
  rfl

/-- The local assignment at a slot of the substituted code is the local assignment of the
    corresponding witness constraint. -/
theorem openCSPSubstitution_localAt
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity)
    (assignment : Fin
      (openCSPSubstitutionVariableCount source.val W) → Fin d)
    (slot : Fin (openCSPSubstitutionConstraintCount source.val W))
    (port : Fin (L.arity
      (W.label (openCSPSubstitutionConstraintEquiv
        source.val W slot).2))) :
    assignment
        ((openCSPSubstitutionRawCode source W).variableAt
          (openCSPSubstitutionRawCode_wellFormed source W)
          ⟨slot.val, by simp⟩
          (Fin.cast (by
            rw [openCSPSubstitutionRawCode_labelAt]) port)) =
      (openCSPSubstitutionAssignmentEquiv source W assignment)
        (Sum.elim
          (fun boundary =>
            Sum.inl (source.val.variableAt source.property
              (openCSPSubstitutionConstraintEquiv
                source.val W slot).1 boundary))
          (fun internal =>
            Sum.inr
              ((openCSPSubstitutionConstraintEquiv
                source.val W slot).1, internal))
          (W.variableAt
            (openCSPSubstitutionConstraintEquiv
              source.val W slot).2 port)) := by
  rw [openCSPSubstitutionRawCode_variableAt]
  rw [openCSPSubstitutionVariable_eq_equiv]
  rfl

private theorem signature_eq_of_label_eq
    {F : Type*} [Field F] {d : ℕ}
    (L : WeightedLanguage F d)
    {first second : Fin L.signatureCount}
    (hlabel : first = second)
    (left : (Fin (L.arity first) → Fin d))
    (right : (Fin (L.arity second) → Fin d))
    (hvalues : ∀ port : Fin (L.arity second),
      left (Fin.cast (congrArg L.arity hlabel.symm) port) =
        right port) :
    L.signature first left = L.signature second right := by
  cases hlabel
  have htable : left = right := by
    funext port
    simpa using hvalues port
  rw [htable]

/-- The local weight of the substituted instance at a slot is the weight of the corresponding
    witness constraint, evaluated at the assignment read through the source variables and internal
    witness variables. -/
theorem openCSPSubstitution_localWeight
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity)
    (assignment : Fin
      (openCSPSubstitutionVariableCount source.val W) → Fin d)
    (slot : Fin (openCSPSubstitutionConstraintCount source.val W)) :
    let pair := openCSPSubstitutionConstraintEquiv source.val W slot
    L.signature
        ((openCSPSubstitutionRawCode source W).labelAt
          (openCSPSubstitutionRawCode_wellFormed source W)
          ⟨slot.val, by simp⟩)
        (fun port =>
          assignment
            ((openCSPSubstitutionRawCode source W).variableAt
              (openCSPSubstitutionRawCode_wellFormed source W)
              ⟨slot.val, by simp⟩ port)) =
      L.signature (W.label pair.2)
        (fun port =>
          (openCSPSubstitutionAssignmentEquiv source W assignment)
            (Sum.elim
              (fun boundary =>
                Sum.inl
                  (source.val.variableAt source.property
                    pair.1 boundary))
              (fun internal => Sum.inr (pair.1, internal))
              (W.variableAt pair.2 port))) := by
  dsimp only
  apply signature_eq_of_label_eq L
    (openCSPSubstitutionRawCode_labelAt source W slot)
  intro port
  exact openCSPSubstitution_localAt source W assignment slot port

/-- The checked numeric code has the explicit constraint-product
formula of the semantic substitution. -/
theorem openCSPSubstitutionCheckedCode_value_formula
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity) :
    ((openCSPSubstitutionCheckedCode source W).val.denoteWeighted
      L (openCSPSubstitutionCheckedCode source W).property).partitionFunction =
      ∑ assignment : Fin
          (openCSPSubstitutionVariableCount source.val W) → Fin d,
        ∏ pair : Fin source.val.constraints.length × W.Constraint,
          L.signature (W.label pair.2)
            (fun port => assignment
              (openCSPSubstitutionVariable source W pair.1
                (W.variableAt pair.2 port))) := by
  classical
  let raw := openCSPSubstitutionRawCode source W
  let hwell : raw.WellFormed L.toIndexedArityFamily :=
    openCSPSubstitutionRawCode_wellFormed source W
  have hformula :
      ((openCSPSubstitutionCheckedCode source W).val.denoteWeighted
        L (openCSPSubstitutionCheckedCode source W).property).partitionFunction =
        ∑ assignment : Fin raw.variableCount → Fin d,
          ∏ slot : Fin raw.constraints.length,
            L.signature (raw.labelAt hwell slot)
              (fun port => assignment
                (raw.variableAt hwell slot port)) := by
    rfl
  rw [hformula]
  let hvar : raw.variableCount =
      openCSPSubstitutionVariableCount source.val W := rfl
  let evar : (Fin raw.variableCount → Fin d) ≃
      (Fin (openCSPSubstitutionVariableCount source.val W) → Fin d) :=
    Equiv.arrowCongr (finCongr hvar) (Equiv.refl _)
  refine Finset.sum_equiv evar (by intro; simp) ?_
  intro assignment _
  let hcons : raw.constraints.length =
      openCSPSubstitutionConstraintCount source.val W := by
        simp [raw]
  let econ : Fin raw.constraints.length ≃
      Fin source.val.constraints.length × W.Constraint :=
    (finCongr hcons).trans
      (openCSPSubstitutionConstraintEquiv source.val W)
  refine Finset.prod_equiv econ (by intro; simp) ?_
  intro slot _
  let numbered : Fin
      (openCSPSubstitutionConstraintCount source.val W) :=
    finCongr hcons slot
  have hslot : slot = ⟨numbered.val, by simp [raw, hcons]⟩ := by
    apply Fin.ext
    rfl
  conv_lhs => rw [hslot]
  have hlocal := openCSPSubstitution_localWeight source W
    (evar assignment) numbered
  have hevar : evar assignment = assignment := by rfl
  let pair := openCSPSubstitutionConstraintEquiv source.val W numbered
  have hright :
      (fun port =>
        (openCSPSubstitutionAssignmentEquiv source W
          (evar assignment))
          (Sum.elim
            (fun boundary => Sum.inl
              (source.val.variableAt source.property
                pair.1 boundary))
            (fun internal => Sum.inr (pair.1, internal))
            (W.variableAt pair.2 port))) =
        (fun port =>
          (evar assignment)
            (openCSPSubstitutionVariable source W pair.1
              (W.variableAt pair.2 port))) := by
    funext port
    rw [openCSPSubstitutionVariable_eq_equiv]
    rfl
  dsimp only at hlocal
  rw [hright, hevar] at hlocal
  have hecon : econ slot = pair := rfl
  rw [hecon]
  exact hlocal

/-- The checked numbered output has exactly the source fixed-table
partition function for the witness table. -/
theorem openCSPSubstitutionCheckedCode_value
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance
      (fixedTableFamily arity))
    (W : OpenCSPWitness L arity) :
    ((openCSPSubstitutionCheckedCode source W).val.denoteWeighted
      L (openCSPSubstitutionCheckedCode source W).property).partitionFunction =
        (RawInstance.fixedTableCSP (d := d) source).value W.value := by
  classical
  let I : FixedTableCSP d arity := RawInstance.fixedTableCSP source
  let e :
      (Fin (openCSPSubstitutionVariableCount source.val W) → Fin d) ≃
        (I.Variable ⊕ (I.Constraint × W.Internal) → Fin d) :=
    openCSPSubstitutionAssignmentEquiv source W
  rw [openCSPSubstitutionCheckedCode_value_formula]
  rw [← I.partitionFunction_substitute W]
  rw [I.substitute_partitionFunction_formula W]
  dsimp only [I, RawInstance.fixedTableCSP]
  refine Finset.sum_equiv
    (s := (Finset.univ : Finset
      (Fin (openCSPSubstitutionVariableCount source.val W) → Fin d)))
    (t := (Finset.univ : Finset
      (I.Variable ⊕ (I.Constraint × W.Internal) → Fin d))) e
    (by intro i; constructor <;> intro _ <;> exact Finset.mem_univ _) ?_
  intro assignment _
  refine Finset.prod_equiv (Equiv.refl _)
    (by intro i; constructor <;> intro _ <;> exact Finset.mem_univ _) ?_
  intro pair _
  congr 1
  funext port
  cases h : W.variableAt pair.2 port with
  | inl boundary =>
      simp only [Equiv.refl_apply, h]
      change assignment (Fin.castAdd _
          (source.val.variableAt source.property pair.1 boundary)) =
        (openCSPSubstitutionAssignmentEquiv source W assignment)
          (Sum.inl
            (source.val.variableAt source.property pair.1 boundary))
      rw [openCSPSubstitutionAssignmentEquiv_apply,
        openCSPSubstitutionVariableEquiv_inl]
  | inr internal =>
      simp only [Equiv.refl_apply, h]
      change assignment (Fin.natAdd source.val.variableCount
          (finProdFinEquiv
            (pair.1, (Fintype.equivFin W.Internal) internal))) =
        (openCSPSubstitutionAssignmentEquiv source W assignment)
          (Sum.inr (pair.1, internal))
      rw [openCSPSubstitutionAssignmentEquiv_apply,
        openCSPSubstitutionVariableEquiv_inr]

end SymPlGH.Problem
