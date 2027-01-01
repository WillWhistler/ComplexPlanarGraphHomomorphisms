module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductTables
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Encoding.FiniteType

/-!
# Costed compression of a graded mark word

The finite product-table family is a fixed state space for each fixed
palette. A framed-list fold reads an arbitrarily long legal word and
returns its residue and pointwise product table. Every intermediate
state is a member of the same finite space, so the fold has a constant
state-size bound.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The finite carrier of a grade together with a product table of
that grade. -/
abbrev GradedProductState {α K : Type} [Finite α] [Field K]
    (fields : List (α → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1) :=
  (residue : Fin order) ×
    {table : α → K // table ∈ gradedProductTableFinset fields order
      horder grade rootOrder hrootOrder hfields residue}

instance gradedProductStateFintype
    {α K : Type} [Finite α] [Field K]
    (fields : List (α → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1) :
    Fintype (GradedProductState fields order horder grade rootOrder
      hrootOrder hfields) := inferInstance

/-- The empty word has grade zero and the unit table. -/
def gradedProductInitial
    {α K : Type} [Finite α] [Field K]
    (fields : List (α → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1) :
    GradedProductState fields order horder grade rootOrder
      hrootOrder hfields :=
  ⟨⟨0, horder⟩, ⟨1, one_mem_gradedProductTableFinset
    fields order horder grade rootOrder hrootOrder hfields⟩⟩

/-- Multiplying by one actual mark updates the grade and the table. -/
def gradedProductStep
    {α K : Type} [Finite α] [Field K]
    (fields : List (α → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1)
    (current : GradedProductState fields order horder grade rootOrder
      hrootOrder hfields) (mark : Fin fields.length) :
    GradedProductState fields order horder grade rootOrder
      hrootOrder hfields :=
  ⟨⟨(current.1.val + (grade mark).val) % order,
      Nat.mod_lt _ horder⟩,
    ⟨current.2.val * fields.get mark,
      gradedProductTableFinset_mul_closed fields order horder grade
        rootOrder hrootOrder hfields current.1 (grade mark)
        current.2.val (fields.get mark) current.2.property
        (base_mem_gradedProductTableFinset fields order horder grade
          rootOrder hrootOrder hfields mark)⟩⟩

/-- Fold a variable-length mark word in its finite graded table state. -/
def gradedProductWordState
    {α K : Type} [Finite α] [Field K]
    (fields : List (α → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1)
    (word : List (Fin fields.length)) :
    GradedProductState fields order horder grade rootOrder
      hrootOrder hfields :=
  word.foldl (gradedProductStep fields order horder grade rootOrder
    hrootOrder hfields)
    (gradedProductInitial fields order horder grade rootOrder
      hrootOrder hfields)

/-- The finite-state fold accumulates the sum of grades and the
coordinatewise product for every prefix. -/
theorem gradedProductFold_spec
    {α K : Type} [Finite α] [Field K]
    (fields : List (α → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1)
    (initial : GradedProductState fields order horder grade rootOrder
      hrootOrder hfields) (word : List (Fin fields.length)) :
    (word.foldl (gradedProductStep fields order horder grade
      rootOrder hrootOrder hfields) initial).1.val =
        (initial.1.val +
          (word.map fun mark => (grade mark).val).sum) % order ∧
    (word.foldl (gradedProductStep fields order horder grade
      rootOrder hrootOrder hfields) initial).2.val =
        initial.2.val * gradedProductTable fields word := by
  induction word generalizing initial with
  | nil =>
      simp [gradedProductTable, Nat.mod_eq_of_lt initial.1.isLt]
  | cons mark rest ih =>
      obtain ⟨hgrade, htable⟩ := ih
        (gradedProductStep fields order horder grade rootOrder
          hrootOrder hfields initial mark)
      constructor
      · rw [List.foldl_cons, hgrade]
        simp only [gradedProductStep, List.map_cons, List.sum_cons]
        simp only [Nat.mod_add_mod, Nat.add_assoc]
      · simpa [gradedProductStep, gradedProductTable,
          List.foldl_cons, mul_assoc] using htable

/-- The costed fold returns exactly the intended residue and product
table, including for the empty word. -/
theorem gradedProductWordState_spec
    {α K : Type} [Finite α] [Field K]
    (fields : List (α → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1)
    (word : List (Fin fields.length)) :
    (gradedProductWordState fields order horder grade rootOrder
      hrootOrder hfields word).1 =
        gradedProductResidue fields order horder grade word ∧
    (gradedProductWordState fields order horder grade rootOrder
      hrootOrder hfields word).2.val =
        gradedProductTable fields word := by
  obtain ⟨hgrade, htable⟩ := gradedProductFold_spec fields order
    horder grade rootOrder hrootOrder hfields
    (gradedProductInitial fields order horder grade rootOrder
      hrootOrder hfields) word
  constructor
  · apply Fin.ext
    simpa [gradedProductWordState, gradedProductInitial,
      gradedProductResidue] using hgrade
  · simpa [gradedProductWordState, gradedProductInitial] using htable

abbrev TwoSortedGradedProductWordProgram.StateBits
    {α K : Type} [Finite α] [Field K]
    (fields : List (α → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1) :
    BitEncoding (GradedProductState fields order horder grade rootOrder
      hrootOrder hfields) :=
  finiteTypeBitEncoding
    (GradedProductState fields order horder grade rootOrder
      hrootOrder hfields)
open TwoSortedGradedProductWordProgram

/-- The fixed transition table is a standard-TM2 program. -/
def gradedProductStepProgram
    {α K : Type} [Finite α] [Field K]
    (fields : List (α → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1) :
    Program
      (GradedProductState fields order horder grade rootOrder
        hrootOrder hfields × Fin fields.length)
      (GradedProductState fields order horder grade rootOrder
        hrootOrder hfields)
      (prodBitEncoding (StateBits fields order horder grade rootOrder
        hrootOrder hfields) (finBitEncoding fields.length))
      (StateBits fields order horder grade rootOrder hrootOrder hfields) :=
  ofFiniteDomain _ _ (fun pair => gradedProductStep fields order horder
    grade rootOrder hrootOrder hfields pair.1 pair.2)

/-- Every prefix accumulator occupies only a fixed number of bits. -/
theorem gradedProductStep_prefixBound
    {α K : Type} [Finite α] [Field K]
    (fields : List (α → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1) :
    IntermediateStateSizeBound
      (StateBits fields order horder grade rootOrder hrootOrder hfields)
      (finBitEncoding fields.length)
      (gradedProductStepProgram fields order horder grade rootOrder
        hrootOrder hfields).run
      (monomialMajorant
        ((Finset.univ : Finset (GradedProductState fields order horder
          grade rootOrder hrootOrder hfields)).sup
          (StateBits fields order horder grade rootOrder hrootOrder
            hfields).size) 0) := by
  intro initial entries consumed remaining _
  simp only [monomialMajorant_eval, pow_zero, mul_one]
  exact Finset.le_sup (Finset.mem_univ
    (stateAfter (gradedProductStepProgram fields order horder grade
      rootOrder hrootOrder hfields).run initial consumed))

/-- The source-paid standard-TM2 fold of a word in the fixed palette. -/
def gradedProductWordProgram
    {α K : Type} [Finite α] [Field K]
    (fields : List (α → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1) :
    Program (List (Fin fields.length))
      (GradedProductState fields order horder grade rootOrder
        hrootOrder hfields)
      (listBitEncoding (finBitEncoding fields.length))
      (StateBits fields order horder grade rootOrder hrootOrder hfields) := by
  let B := StateBits fields order horder grade rootOrder hrootOrder hfields
  let F := finBitEncoding fields.length
  let initial : Program (List (Fin fields.length))
      (GradedProductState fields order horder grade rootOrder
        hrootOrder hfields) (listBitEncoding F) B :=
    constant (listBitEncoding F) B
      (gradedProductInitial fields order horder grade rootOrder
        hrootOrder hfields)
  let entries := Program.identity (listBitEncoding F)
  exact (threadedListFold B F
    (gradedProductStepProgram fields order horder grade rootOrder
      hrootOrder hfields)
    ((Finset.univ : Finset (GradedProductState fields order horder
      grade rootOrder hrootOrder hfields)).sup B.size) 0
    (gradedProductStep_prefixBound fields order horder grade
      rootOrder hrootOrder hfields)).comp (initial.fanout entries)

/-- Running `gradedProductWordProgram` on `word` returns `gradedProductWordState fields order
    horder grade rootOrder hrootOrder hfields word`. -/
@[simp] theorem gradedProductWordProgram_run
    {α K : Type} [Finite α] [Field K]
    (fields : List (α → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1)
    (word : List (Fin fields.length)) :
    (gradedProductWordProgram fields order horder grade rootOrder
      hrootOrder hfields).run word =
      gradedProductWordState fields order horder grade rootOrder
        hrootOrder hfields word := by
  rfl

/-- Choose the official field label corresponding to a finite graded
product state. The choice is a fixed finite lookup table. -/
def gradedProductStateFieldLabel
    {α K : Type} [Finite α] [Field K]
    (fields : List (α → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1)
    (state : GradedProductState fields order horder grade rootOrder
      hrootOrder hfields) :
    Fin (framedTableFieldList (gradedProductTableFinset fields order
      horder grade rootOrder hrootOrder hfields)).length :=
  Classical.choose (exists_framedTableFieldLabel
    (gradedProductTableFinset fields order horder grade rootOrder
      hrootOrder hfields) state.1 state.2.val state.2.property)

/-- The chosen official label has exactly the state's grade and
pointwise table. -/
theorem gradedProductStateFieldLabel_spec
    {α K : Type} [Finite α] [Field K]
    (fields : List (α → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1)
    (state : GradedProductState fields order horder grade rootOrder
      hrootOrder hfields) :
    framedTableFieldGrade (gradedProductTableFinset fields order
      horder grade rootOrder hrootOrder hfields)
      (gradedProductStateFieldLabel fields order horder grade
        rootOrder hrootOrder hfields state) = state.1 ∧
    (framedTableFieldList (gradedProductTableFinset fields order
      horder grade rootOrder hrootOrder hfields)).get
        (gradedProductStateFieldLabel fields order horder grade
          rootOrder hrootOrder hfields state) = state.2.val := by
  exact Classical.choose_spec (exists_framedTableFieldLabel
    (gradedProductTableFinset fields order horder grade rootOrder
      hrootOrder hfields) state.1 state.2.val state.2.property)

/-- Compress a source-paid mark word to one label of its finite
graded product-table palette. -/
def gradedProductWordFieldLabelProgram
    {α K : Type} [Finite α] [Field K]
    (fields : List (α → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1) :
    Program (List (Fin fields.length))
      (Fin (framedTableFieldList (gradedProductTableFinset fields order
        horder grade rootOrder hrootOrder hfields)).length)
      (listBitEncoding (finBitEncoding fields.length))
      (finBitEncoding (framedTableFieldList
        (gradedProductTableFinset fields order horder grade
          rootOrder hrootOrder hfields)).length) :=
  (ofFiniteDomain
    (StateBits fields order horder grade rootOrder hrootOrder hfields)
    (finBitEncoding (framedTableFieldList
      (gradedProductTableFinset fields order horder grade rootOrder
        hrootOrder hfields)).length)
    (gradedProductStateFieldLabel fields order horder grade rootOrder
      hrootOrder hfields)).comp
    (gradedProductWordProgram fields order horder grade rootOrder
      hrootOrder hfields)

/-- The official label represents the word's exact product table and
the sum of its grades. -/
theorem gradedProductWordFieldLabelProgram_spec
    {α K : Type} [Finite α] [Field K]
    (fields : List (α → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1)
    (word : List (Fin fields.length)) :
    framedTableFieldGrade (gradedProductTableFinset fields order
      horder grade rootOrder hrootOrder hfields)
      ((gradedProductWordFieldLabelProgram fields order horder grade
        rootOrder hrootOrder hfields).run word) =
        gradedProductResidue fields order horder grade word ∧
    (framedTableFieldList (gradedProductTableFinset fields order
      horder grade rootOrder hrootOrder hfields)).get
        ((gradedProductWordFieldLabelProgram fields order horder grade
          rootOrder hrootOrder hfields).run word) =
        gradedProductTable fields word := by
  rw [gradedProductWordFieldLabelProgram, Program.comp_run,
    ofFiniteDomain_run, gradedProductWordProgram_run]
  obtain ⟨hgrade, htable⟩ := gradedProductStateFieldLabel_spec
    fields order horder grade rootOrder hrootOrder hfields
    (gradedProductWordState fields order horder grade rootOrder
      hrootOrder hfields word)
  obtain ⟨hwordGrade, hwordTable⟩ := gradedProductWordState_spec
    fields order horder grade rootOrder hrootOrder hfields word
  exact ⟨hgrade.trans hwordGrade, htable.trans hwordTable⟩

end SymPlGH.TwoSorted
