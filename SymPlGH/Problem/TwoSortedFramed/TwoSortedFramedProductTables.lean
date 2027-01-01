module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugeFinitePresentation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Finite graded products of root-or-zero tables

Finite products of a fixed list of unary tables are graded by the sum
of their labels. When every entry of every base table is zero or an
`n`th root of one, all product tables lie in one finite coordinatewise
carrier. This gives the finite product-table families used by the
framing construction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

/-- The allowed coordinate values of a root-or-zero table. -/
def rootOrZeroValues (K : Type*) [Field K] (order : ℕ) : Set K :=
  {value | value = 0 ∨ value ^ order = 1}

/-- A positive root order gives only finitely many allowed coordinate
values. -/
theorem rootOrZeroValues_finite (K : Type*) [Field K]
    (order : ℕ) (horder : 0 < order) :
    (rootOrZeroValues K order).Finite := by
  classical
  have hcarrier :
      ((insert 0 (Polynomial.nthRootsFinset order (1 : K)) : Finset K) :
        Set K).Finite := Finset.finite_toSet _
  apply hcarrier.subset
  intro value hvalue
  rcases hvalue with hzero | hroot
  · simp [hzero]
  · simp [Polynomial.mem_nthRootsFinset horder, hroot]

/-- Root-or-zero tables on a fixed finite coordinate set form a
finite set, even though the ambient field is infinite. -/
theorem rootOrZeroTables_finite
    {α K : Type*} [Finite α] [Field K]
    (order : ℕ) (horder : 0 < order) :
    ({table : α → K | ∀ x, table x = 0 ∨
      table x ^ order = 1} : Set (α → K)).Finite := by
  simpa [rootOrZeroValues] using
    (Set.Finite.pi'
      (t := fun _ : α => rootOrZeroValues K order)
      (fun _ => rootOrZeroValues_finite K order horder))

/-- Products of two allowed coordinate values remain allowed. -/
theorem rootOrZeroValues_mul
    {K : Type*} [Field K] (order : ℕ) {a b : K}
    (ha : a = 0 ∨ a ^ order = 1)
    (hb : b = 0 ∨ b ^ order = 1) :
    a * b = 0 ∨ (a * b) ^ order = 1 := by
  rcases ha with hzero | hrootA
  · left
    simp [hzero]
  rcases hb with hzero | hrootB
  · left
    simp [hzero]
  · right
    rw [mul_pow, hrootA, hrootB, one_mul]

/-- The pointwise table carried by a finite word of base labels. -/
def gradedProductTable {α K : Type*} [Field K]
    (fields : List (α → K))
    (word : List (Fin fields.length)) : α → K :=
  (word.map fields.get).prod

/-- The residue of a word is the sum of its base-label grades. -/
def gradedProductResidue {α K : Type*}
    (fields : List (α → K))
    (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (word : List (Fin fields.length)) : Fin order :=
  ⟨(word.map fun label => (grade label).val).sum % order,
    Nat.mod_lt _ horder⟩

/-- All product tables available at one degree residue. -/
def gradedProductTableFamily {α K : Type*} [Field K]
    (fields : List (α → K))
    (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (residue : Fin order) : Set (α → K) :=
  {table | ∃ word : List (Fin fields.length),
    gradedProductResidue fields order horder grade word = residue ∧
      gradedProductTable fields word = table}

/-- Products of root-or-zero base tables stay root-or-zero at every
coordinate. -/
theorem gradedProductTable_rootOrZero
    {α K : Type*} [Field K]
    (fields : List (α → K)) (rootOrder : ℕ)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1)
    (word : List (Fin fields.length)) (x : α) :
    gradedProductTable fields word x = 0 ∨
      gradedProductTable fields word x ^ rootOrder = 1 := by
  induction word with
  | nil =>
      right
      simp [gradedProductTable]
  | cons mark rest ih =>
      have hmul := rootOrZeroValues_mul rootOrder
        (hfields mark x) ih
      simpa [gradedProductTable, Pi.mul_apply] using hmul

/-- Each graded product family is finite because it is contained in
the finite coordinatewise root-or-zero carrier. -/
theorem gradedProductTableFamily_finite
    {α K : Type*} [Finite α] [Field K]
    (fields : List (α → K))
    (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1)
    (residue : Fin order) :
    (gradedProductTableFamily fields order horder grade residue).Finite := by
  apply (rootOrZeroTables_finite rootOrder hrootOrder).subset
  intro table htable
  obtain ⟨word, _, rfl⟩ := htable
  exact gradedProductTable_rootOrZero fields rootOrder hfields word

/-- Enumerate a graded product family by restricting the finite
root-or-zero carrier to words of the requested residue. -/
def gradedProductTableFinset
    {α K : Type*} [Finite α] [Field K]
    (fields : List (α → K))
    (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1)
    (residue : Fin order) : Finset (α → K) :=
  (gradedProductTableFamily_finite fields order horder grade
    rootOrder hrootOrder hfields residue).toFinset

/-- A function lies in the finite set of graded product tables exactly when it is the graded
    product of some mark word. -/
@[simp] theorem mem_gradedProductTableFinset_iff
    {α K : Type*} [Finite α] [Field K]
    (fields : List (α → K))
    (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1)
    (residue : Fin order) (table : α → K) :
    table ∈ gradedProductTableFinset fields order horder grade
        rootOrder hrootOrder hfields residue ↔
      ∃ word : List (Fin fields.length),
        gradedProductResidue fields order horder grade word = residue ∧
          gradedProductTable fields word = table := by
  simp [gradedProductTableFinset, gradedProductTableFamily]

/-- Concatenating words multiplies their pointwise tables. -/
theorem gradedProductTable_append
    {α K : Type*} [Field K]
    (fields : List (α → K))
    (first second : List (Fin fields.length)) :
    gradedProductTable fields (first ++ second) =
      gradedProductTable fields first * gradedProductTable fields second := by
  simp [gradedProductTable, List.map_append, List.prod_append]

/-- Concatenating words adds their residues. -/
theorem gradedProductResidue_append
    {α K : Type*}
    (fields : List (α → K))
    (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (first second : List (Fin fields.length)) :
    gradedProductResidue fields order horder grade (first ++ second) =
      ⟨((gradedProductResidue fields order horder grade first).val +
        (gradedProductResidue fields order horder grade second).val) % order,
        Nat.mod_lt _ horder⟩ := by
  apply Fin.ext
  simp [gradedProductResidue, List.map_append, List.sum_append,
    Nat.add_mod]

/-- The empty word supplies the degree-zero unit table. -/
theorem one_mem_gradedProductTableFinset
    {α K : Type*} [Finite α] [Field K]
    (fields : List (α → K))
    (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1) :
    (1 : α → K) ∈ gradedProductTableFinset fields order horder
      grade rootOrder hrootOrder hfields ⟨0, horder⟩ := by
  apply (mem_gradedProductTableFinset_iff fields order horder grade
    rootOrder hrootOrder hfields ⟨0, horder⟩ 1).mpr
  refine ⟨[], ?_, ?_⟩
  · apply Fin.ext
    simp [gradedProductResidue]
  · simp [gradedProductTable]

/-- A one-letter word recovers each original table at its declared
degree residue. -/
theorem base_mem_gradedProductTableFinset
    {α K : Type*} [Finite α] [Field K]
    (fields : List (α → K))
    (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1)
    (mark : Fin fields.length) :
    fields.get mark ∈ gradedProductTableFinset fields order horder
      grade rootOrder hrootOrder hfields (grade mark) := by
  apply (mem_gradedProductTableFinset_iff fields order horder grade
    rootOrder hrootOrder hfields (grade mark) (fields.get mark)).mpr
  refine ⟨[mark], ?_, ?_⟩
  · apply Fin.ext
    simp [gradedProductResidue, Nat.mod_eq_of_lt (grade mark).isLt]
  · simp [gradedProductTable]

/-- The finite product-table families are closed under pointwise
multiplication with addition of grades. -/
theorem gradedProductTableFinset_mul_closed
    {α K : Type*} [Finite α] [Field K]
    (fields : List (α → K))
    (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨
        fields.get mark x ^ rootOrder = 1)
    (firstResidue secondResidue : Fin order)
    (first second : α → K)
    (hfirst : first ∈ gradedProductTableFinset fields order horder
      grade rootOrder hrootOrder hfields firstResidue)
    (hsecond : second ∈ gradedProductTableFinset fields order horder
      grade rootOrder hrootOrder hfields secondResidue) :
    first * second ∈ gradedProductTableFinset fields order horder
      grade rootOrder hrootOrder hfields
      ⟨(firstResidue.val + secondResidue.val) % order,
        Nat.mod_lt _ horder⟩ := by
  obtain ⟨firstWord, hfirstGrade, hfirstTable⟩ :=
    (mem_gradedProductTableFinset_iff fields order horder grade
      rootOrder hrootOrder hfields firstResidue first).mp hfirst
  obtain ⟨secondWord, hsecondGrade, hsecondTable⟩ :=
    (mem_gradedProductTableFinset_iff fields order horder grade
      rootOrder hrootOrder hfields secondResidue second).mp hsecond
  apply (mem_gradedProductTableFinset_iff fields order horder grade
    rootOrder hrootOrder hfields
      ⟨(firstResidue.val + secondResidue.val) % order,
        Nat.mod_lt _ horder⟩ (first * second)).mpr
  refine ⟨firstWord ++ secondWord, ?_, ?_⟩
  · rw [gradedProductResidue_append, hfirstGrade, hsecondGrade]
  · rw [gradedProductTable_append, hfirstTable, hsecondTable]

end SymPlGH.TwoSorted
