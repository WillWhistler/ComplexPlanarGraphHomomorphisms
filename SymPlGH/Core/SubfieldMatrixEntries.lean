module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import SymPlGH.Core.AlgebraicMatrixEntries

/-!
# Matrix entries in a subfield of `ℂ`

For a subfield `S` of `ℂ`, matrices whose entries lie in `S` are closed under sums, products, Kronecker products,
reindexing and finite products of square matrices; when `S` is closed under complex conjugation, also under conjugate
transposes. The range of an embedding of a field with a star into `ℂ`, compatible with conjugation, is such a
subfield (`starClosed_fieldRange`), and so are the algebraic numbers (`algebraicSubfield`), where these closure
properties are those of `SymPlGH.AlgEntries`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.FieldEntries

open Matrix
open scoped Kronecker

variable (S : Subfield ℂ)

/-- A subfield of `ℂ` is closed under conjugation. -/
def StarClosed : Prop := ∀ z ∈ S, starRingEnd ℂ z ∈ S

/-- **The range of a conjugation-compatible embedding is closed under conjugation.** -/
theorem starClosed_fieldRange {K : Type} [Field K] [StarRing K] (φ : K →+* ℂ)
    (hφ : ∀ x, φ (star x) = star (φ x)) : StarClosed φ.fieldRange := by
  rintro z ⟨x, rfl⟩
  exact ⟨star x, hφ x⟩

/-- **The algebraic numbers**, a subfield of `ℂ`. -/
def algebraicSubfield : Subfield ℂ := (algebraicClosure ℚ ℂ).toSubfield

/-- A complex number lies in the algebraic subfield exactly when it is algebraic over `ℚ`. -/
theorem mem_algebraicSubfield {z : ℂ} : z ∈ algebraicSubfield ↔ IsAlgebraic ℚ z :=
  mem_algebraicClosure_iff

/-- The algebraic numbers are closed under conjugation. -/
theorem starClosed_algebraicSubfield : StarClosed algebraicSubfield :=
  fun _ hz => mem_algebraicSubfield.mpr (SymPlGH.AlgEntries.star (mem_algebraicSubfield.mp hz))

variable {S}

/-- A subfield is closed under finite sums. -/
theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, f i ∈ S) : ∑ i ∈ s, f i ∈ S :=
  S.sum_mem h

/-- A conditional choice between two elements of a subfield lies in the subfield. -/
theorem ite (p : Prop) [Decidable p] {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) : (if p then a else b) ∈ S := by
  split
  · exact ha
  · exact hb

/-- The values `1` and `0` of an indicator lie in every subfield. -/
theorem indicator (p : Prop) [Decidable p] : (if p then (1 : ℂ) else 0) ∈ S :=
  ite p S.one_mem S.zero_mem

/-- The product of matrices with entries in a subfield has entries in the subfield. -/
theorem mul {X Y Z : Type*} [Fintype Y] {M : Matrix X Y ℂ} {N : Matrix Y Z ℂ} (hM : ∀ i j, M i j ∈ S)
    (hN : ∀ i j, N i j ∈ S) : ∀ i j, (M * N) i j ∈ S := fun i j => by
  rw [Matrix.mul_apply]
  exact sum _ _ fun s _ => S.mul_mem (hM i s) (hN s j)

/-- The identity matrix has entries in every subfield. -/
theorem one {X : Type*} [DecidableEq X] : ∀ i j, (1 : Matrix X X ℂ) i j ∈ S := fun i j => by
  rw [Matrix.one_apply]
  exact indicator _

/-- The Kronecker product of matrices with entries in a subfield has entries in the subfield. -/
theorem kronecker {X Y U W : Type*} {M : Matrix X Y ℂ} {N : Matrix U W ℂ} (hM : ∀ i j, M i j ∈ S)
    (hN : ∀ i j, N i j ∈ S) : ∀ i j, (M ⊗ₖ N) i j ∈ S := fun i j => S.mul_mem (hM i.1 j.1) (hN i.2 j.2)

/-- For a conjugation-closed subfield, the conjugate transpose of a matrix with entries in it has
    entries in it. -/
theorem conjTranspose (hS : StarClosed S) {X Y : Type*} {M : Matrix X Y ℂ} (hM : ∀ i j, M i j ∈ S) :
    ∀ i j, Mᴴ i j ∈ S := fun i j => hS _ (hM j i)

/-- Every submatrix of a matrix with entries in a subfield has entries in the subfield. -/
theorem submatrix {X Y U W : Type*} {M : Matrix X Y ℂ} (hM : ∀ i j, M i j ∈ S) (e : U → X) (d : W → Y) :
    ∀ i j, M.submatrix e d i j ∈ S := fun i j => hM (e i) (d j)

/-- A matrix with entries in a subfield maps vectors with entries in it to such vectors. -/
theorem mulVec {X Y : Type*} [Fintype Y] {M : Matrix X Y ℂ} {v : Y → ℂ} (hM : ∀ i j, M i j ∈ S)
    (hv : ∀ j, v j ∈ S) : ∀ i, (M *ᵥ v) i ∈ S := fun i => by
  rw [Matrix.mulVec, dotProduct]
  exact sum _ _ fun j _ => S.mul_mem (hM i j) (hv j)

/-- A product of square matrices with entries in a subfield has entries in the subfield. -/
theorem list_prod {X : Type*} [Fintype X] [DecidableEq X] :
    ∀ L : List (Matrix X X ℂ), (∀ M ∈ L, ∀ i j, M i j ∈ S) → ∀ i j, L.prod i j ∈ S
  | [], _ => by rw [List.prod_nil]; exact one
  | M :: L, h => by
    rw [List.prod_cons]
    exact mul (h M (List.mem_cons_self ..)) (list_prod L fun N hN => h N (List.mem_cons_of_mem _ hN))

end SymPlGH.FieldEntries
