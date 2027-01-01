module

public import SymPlGH.Problem.Nonplanar.NonplanarFrame
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Open finite CSP witnesses for generated tables

An open witness has ordered boundary variables and a finite set of
internal variables. Every constraint is labelled by an original
language signature and has an ordered scope. Its table sums over the
internal variables while keeping boundary colours fixed.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical BigOperators

/-- A finite CSP witness for a table with `arity` boundary variables. -/
structure OpenCSPWitness {F : Type*} [Field F] {d : ℕ}
    (L : WeightedLanguage F d) (arity : ℕ) where
  Internal : Type
  Constraint : Type
  [internalFintype : Fintype Internal]
  [constraintFintype : Fintype Constraint]
  label : Constraint → Fin L.signatureCount
  variableAt : (c : Constraint) →
    Fin (L.arity (label c)) → Fin arity ⊕ Internal

attribute [instance] OpenCSPWitness.internalFintype
  OpenCSPWitness.constraintFintype

/-- Product of constraint weights at one complete colouring. -/
noncomputable def OpenCSPWitness.weight
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity)
    (boundary : Fin arity → Fin d)
    (internal : W.Internal → Fin d) : F :=
  ∏ c : W.Constraint,
    L.signature (W.label c)
      (fun port =>
        Sum.elim boundary internal (W.variableAt c port))

/-- Weight of one open witness at a fixed boundary colouring. -/
noncomputable def OpenCSPWitness.value
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity)
    (boundary : Fin arity → Fin d) : F :=
  ∑ internal : W.Internal → Fin d, W.weight boundary internal

/-- An original language signature is an open witness with no
internal variables and one constraint occurrence. -/
def OpenCSPWitness.generator
    {F : Type*} [Field F] {d : ℕ}
    (L : WeightedLanguage F d)
    (label : Fin L.signatureCount) :
    OpenCSPWitness L (L.arity label) where
  Internal := Empty
  Constraint := Unit
  label _ := label
  variableAt _ port := Sum.inl port

/-- The open witness of a single label has the signature of that label as its value. -/
@[simp] theorem OpenCSPWitness.value_generator
    {F : Type*} [Field F] {d : ℕ}
    (L : WeightedLanguage F d)
    (label : Fin L.signatureCount)
    (boundary : Fin (L.arity label) → Fin d) :
    (OpenCSPWitness.generator L label).value boundary =
      L.signature label boundary := by
  classical
  change (∑ _internal : Empty → Fin d,
    ∏ _c : Unit, L.signature label boundary) = _
  simp

/-- The constant-one table has an empty-constraint witness. -/
def OpenCSPWitness.one
    {F : Type*} [Field F] {d arity : ℕ}
    (L : WeightedLanguage F d) : OpenCSPWitness L arity where
  Internal := Empty
  Constraint := Empty
  label := Empty.elim
  variableAt c := Empty.elim c

/-- The unit open witness has constant value one. -/
@[simp] theorem OpenCSPWitness.value_one
    {F : Type*} [Field F] {d arity : ℕ}
    (L : WeightedLanguage F d)
    (boundary : Fin arity → Fin d) :
    (OpenCSPWitness.one L).value boundary = 1 := by
  classical
  change (∑ _internal : Empty → Fin d, ∏ _c : Empty, (1 : F)) = 1
  simp

/-- Multiplication places two witnesses in parallel, sharing exactly
their boundary variables. Their internal variables remain disjoint. -/
def OpenCSPWitness.mul
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (A B : OpenCSPWitness L arity) : OpenCSPWitness L arity where
  Internal := A.Internal ⊕ B.Internal
  Constraint := A.Constraint ⊕ B.Constraint
  label := Sum.elim A.label B.label
  variableAt
    | .inl c => fun port => (A.variableAt c port).map id Sum.inl
    | .inr c => fun port => (B.variableAt c port).map id Sum.inr

/-- The weight of a product witness is the product of the weights of its factors. -/
@[simp] theorem OpenCSPWitness.weight_mul
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (A B : OpenCSPWitness L arity)
    (boundary : Fin arity → Fin d)
    (ai : A.Internal → Fin d) (bi : B.Internal → Fin d) :
    (A.mul B).weight boundary (Sum.elim ai bi) =
      A.weight boundary ai * B.weight boundary bi := by
  classical
  change (∏ c : A.Constraint ⊕ B.Constraint,
    L.signature ((A.mul B).label c)
      (fun port => Sum.elim boundary (Sum.elim ai bi)
        ((A.mul B).variableAt c port))) = _
  rw [Fintype.prod_sum_type]
  change
    (∏ c : A.Constraint,
      L.signature (A.label c)
        (fun port => Sum.elim boundary (Sum.elim ai bi)
          ((A.variableAt c port).map id Sum.inl))) *
    (∏ c : B.Constraint,
      L.signature (B.label c)
        (fun port => Sum.elim boundary (Sum.elim ai bi)
          ((B.variableAt c port).map id Sum.inr))) = _
  unfold OpenCSPWitness.weight
  congr 1
  · apply Finset.prod_congr rfl
    intro c _
    congr 1
    funext port
    cases A.variableAt c port <;> simp [Sum.map]
  · apply Finset.prod_congr rfl
    intro c _
    congr 1
    funext port
    cases B.variableAt c port <;> simp [Sum.map]

/-- The value of the product of two open witnesses is the product of the values. -/
@[simp] theorem OpenCSPWitness.value_mul
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (A B : OpenCSPWitness L arity)
    (boundary : Fin arity → Fin d) :
    (A.mul B).value boundary =
      A.value boundary * B.value boundary := by
  classical
  calc
    (A.mul B).value boundary =
        ∑ pair : (A.Internal → Fin d) × (B.Internal → Fin d),
          A.weight boundary pair.1 * B.weight boundary pair.2 := by
      unfold OpenCSPWitness.value
      refine Finset.sum_equiv
        (Equiv.sumArrowEquivProdArrow A.Internal B.Internal (Fin d))
        (by intro; simp) ?_
      intro internal _
      have hsplit : internal =
          Sum.elim (internal ∘ Sum.inl) (internal ∘ Sum.inr) := by
        funext i
        cases i <;> rfl
      rw [hsplit, OpenCSPWitness.weight_mul]
      rfl
    _ = A.value boundary * B.value boundary := by
      rw [Fintype.sum_prod_type]
      simpa [OpenCSPWitness.value] using
        (Fintype.sum_mul_sum
          (fun ai : A.Internal → Fin d => A.weight boundary ai)
          (fun bi : B.Internal → Fin d => B.weight boundary bi)).symm

/-- Reindex the boundary variables; internal variables and constraint
occurrences are unchanged. Repeated boundary indices are allowed. -/
def OpenCSPWitness.reindex
    {F : Type*} [Field F] {d arity newArity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity)
    (index : Fin arity → Fin newArity) :
    OpenCSPWitness L newArity where
  Internal := W.Internal
  Constraint := W.Constraint
  label := W.label
  variableAt c port :=
    (W.variableAt c port).map index id

/-- Reindexing the boundary of an open witness precomposes its value with the reindexing. -/
@[simp] theorem OpenCSPWitness.value_reindex
    {F : Type*} [Field F] {d arity newArity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity)
    (index : Fin arity → Fin newArity)
    (boundary : Fin newArity → Fin d) :
    (W.reindex index).value boundary =
      W.value (boundary ∘ index) := by
  classical
  unfold OpenCSPWitness.value OpenCSPWitness.weight OpenCSPWitness.reindex
  apply Finset.sum_congr rfl
  intro internal _
  apply Finset.prod_congr rfl
  intro c _
  congr 1
  funext port
  cases h : W.variableAt c port <;>
    simp [h, Sum.map, Function.comp_def]

/-- Sum out the last boundary variable by making it a new internal
variable. -/
def OpenCSPWitness.sumLast
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L (arity + 1)) :
    OpenCSPWitness L arity where
  Internal := Unit ⊕ W.Internal
  Constraint := W.Constraint
  label := W.label
  variableAt c port :=
    match W.variableAt c port with
    | .inl index =>
        Fin.lastCases (Sum.inr (Sum.inl ()))
          (fun old => Sum.inl old) index
    | .inr internal => Sum.inr (Sum.inr internal)

/-- The weight of the witness that sums out its last boundary variable, at an internal assignment
    with that variable fixed, is the original weight with the variable restored. -/
@[simp] theorem OpenCSPWitness.weight_sumLast
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L (arity + 1))
    (boundary : Fin arity → Fin d)
    (last : Fin d) (internal : W.Internal → Fin d) :
    W.sumLast.weight boundary
        (Sum.elim (fun _ : Unit => last) internal) =
      W.weight (Fin.snoc boundary last) internal := by
  classical
  unfold OpenCSPWitness.weight
  apply Finset.prod_congr rfl
  intro c _
  congr 1
  funext port
  cases h : W.variableAt c port with
  | inl index =>
      cases index using Fin.lastCases with
      | last => simp [OpenCSPWitness.sumLast, h]
      | cast old => simp [OpenCSPWitness.sumLast, h]
  | inr internal =>
      simp [OpenCSPWitness.sumLast, h]

/-- Split the newly internalized variable from the old internal
assignment. -/
def OpenCSPWitness.lastInternalEquiv
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L (arity + 1)) :
    ((W.sumLast).Internal → Fin d) ≃
      Fin d × (W.Internal → Fin d) where
  toFun assignment := (assignment (Sum.inl ()), assignment ∘ Sum.inr)
  invFun pair := Sum.elim (fun _ : Unit => pair.1) pair.2
  left_inv assignment := by
    funext i
    cases i with
    | inl u => cases u; rfl
    | inr internal => rfl
  right_inv pair := by
    cases pair
    rfl

/-- Summing out the last boundary variable of an open witness sums its value over that variable. -/
@[simp] theorem OpenCSPWitness.value_sumLast
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L (arity + 1))
    (boundary : Fin arity → Fin d) :
    W.sumLast.value boundary =
      ∑ last : Fin d, W.value (Fin.snoc boundary last) := by
  classical
  calc
    W.sumLast.value boundary =
        ∑ pair : Fin d × (W.Internal → Fin d),
          W.weight (Fin.snoc boundary pair.1) pair.2 := by
      unfold OpenCSPWitness.value
      refine Finset.sum_equiv (W.lastInternalEquiv)
        (by intro; simp) ?_
      intro assignment _
      have hsplit :
          Sum.elim (fun _ : Unit =>
            (W.lastInternalEquiv assignment).1)
            (W.lastInternalEquiv assignment).2 = assignment :=
        (W.lastInternalEquiv).left_inv assignment
      rw [← hsplit]
      exact W.weight_sumLast boundary _ _
    _ = ∑ last : Fin d, ∑ internal : W.Internal → Fin d,
          W.weight (Fin.snoc boundary last) internal := by
      rw [Fintype.sum_prod_type]
    _ = ∑ last : Fin d, W.value (Fin.snoc boundary last) := by
      rfl

/-- Every member of the semantic nonplanar frame has a finite open CSP
witness using only constraints from the original language. -/
theorem NonplanarRealizable.exists_openCSPWitness
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    {f : (Fin arity → Fin d) → F}
    (hf : NonplanarRealizable L arity f) :
    ∃ W : OpenCSPWitness L arity, W.value = f := by
  induction hf with
  | generator label =>
      exact ⟨OpenCSPWitness.generator L label, by funext boundary; simp⟩
  | one arity =>
      exact ⟨OpenCSPWitness.one L, by funext boundary; simp⟩
  | mul hfirst hsecond ihfirst ihsecond =>
      obtain ⟨A, rfl⟩ := ihfirst
      obtain ⟨B, rfl⟩ := ihsecond
      exact ⟨A.mul B, by funext boundary; simp⟩
  | reindex h index ih =>
      obtain ⟨W, rfl⟩ := ih
      exact ⟨W.reindex index, by funext boundary; simp⟩
  | sumLast h ih =>
      obtain ⟨W, rfl⟩ := ih
      exact ⟨W.sumLast, by funext boundary; simp⟩

end SymPlGH.Problem
