module

public import SymPlGH.Core.OrderedCablePassageUnitarity
public import Mathlib.Algebra.Module.Torsion.Free

/-!
# The vacuum of an anchored projection reader

The matrix reader contracts the second site of the code carrier
against the adjacent input. On the physical anchor its result is
the anchor times the marked coordinate. Naturality of the reader
then gives the vacuum passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {A V : Type*}
/-- Evaluate one code matrix on the adjacent carrier input, retaining
its literal pair coordinates. -/
def projectionCodeReader (J : Matrix (V × V) A ℂ) : Matrix V (A × V) ℂ :=
  fun x ai => J (x, ai.2) ai.1

variable [DecidableEq V]
/-- The adjacent evaluation cap on the two physical host sites. -/
def codeEvaluationCap : Matrix V ((V × V) × V) ℂ :=
  fun x ai => if x = ai.1.1 ∧ ai.1.2 = ai.2 then 1 else 0

variable [Fintype V]

/-- The matrix reader is the adjacent cap composed with the code
inclusion on the input pair. -/
theorem projectionCodeReader_eq_cap (J : Matrix (V × V) A ℂ) :
    projectionCodeReader J = codeEvaluationCap * (J ⊗ₖ (1 : Matrix V V ℂ)) := by
  ext x ⟨a, y⟩
  change J (x, y) a = ∑ z : (V × V) × V, codeEvaluationCap x z *
    (J ⊗ₖ (1 : Matrix V V ℂ)) z (a, y)
  simp [codeEvaluationCap, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, mul_ite, ite_and]

variable [Fintype A] [DecidableEq A]

omit [DecidableEq V] in
/-- With projection columns divided by their common scale, the
normalized reader on the anchor is the marked basis effect. -/
theorem projectionCodeReader_anchor (J : Matrix (V × V) A ℂ)
    (P : A → Matrix V V ℂ) (scale : ℂ) (scaleLive : scale ≠ 0)
    (atomRead : ∀ x y a, J (x, y) a = scale⁻¹ * P a x y)
    (eta : Matrix V Unit ℂ) (vacuum : Matrix A Unit ℂ) (a0 : A)
    (vacuumRead : ∀ a, vacuum a () = if a = a0 then 1 else 0)
    (orthogonal : ∀ a b, P a * P b = if a = b then P a else 0)
    (fixed : P a0 *ᵥ (fun x => eta x ()) = fun x => eta x ()) :
    (((scale • projectionCodeReader J) * ((1 : Matrix A A ℂ) ⊗ₖ eta)).submatrix
      id (fun a => (a, ()))) = eta * vacuumᴴ := by
  let v : V → ℂ := fun x => eta x ()
  have carry (a : A) : P a *ᵥ v = if a = a0 then v else 0 := by
    calc
      _ = P a *ᵥ (P a0 *ᵥ v) := by rw [show P a0 *ᵥ v = v from fixed]
      _ = (P a * P a0) *ᵥ v := Matrix.mulVec_mulVec _ _ _
      _ = _ := by
        rw [orthogonal]
        by_cases same : a = a0
        · subst a
          simpa only [ite_true, v] using fixed
        · simp only [ite_eq_right same, Matrix.zero_mulVec]
  have block (x y : V) (a : A) : (scale • projectionCodeReader J) x (a, y) = P a x y := by
    change scale * J (x, y) a = P a x y
    rw [atomRead, ← mul_assoc, mul_inv_cancel₀ scaleLive, one_mul]
  ext x a
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [id_eq, block, Matrix.kronecker_apply, Matrix.one_apply, Matrix.mul_apply,
    Fintype.sum_unique, Matrix.conjTranspose_apply, vacuumRead]
  rw [Finset.sum_eq_single a]
  · simp only [ite_true, one_mul]
    change (P a *ᵥ v) x = _
    rw [carry]
    by_cases same : a = a0 <;> simp [same, v]
  · intro b _ different
    simp only [ite_eq_right different, zero_mul, mul_zero, Finset.sum_const_zero]
  · simp

omit [DecidableEq A] in
private theorem vacuumEffect_passage
    (R : Matrix (V × V) (V × V) ℂ) (C : Matrix (V × A) (A × V) ℂ)
    (eta : Matrix V Unit ℂ) (effect : Matrix Unit A ℂ) (live : eta ≠ 0)
    (unitNatural : MatrixPassNatural unitCarrierPassage R eta)
    (read : MatrixPassNatural C R (eta * effect)) :
    MatrixPassNatural C unitCarrierPassage effect := by
  obtain ⟨x, hx⟩ : ∃ x, eta x () ≠ 0 := by
    by_contra! allZero
    apply live
    ext x u
    cases u
    exact allZero x
  rw [matrixPassNatural_iff_block] at unitNatural read ⊢
  intro u a
  cases u
  have unit : passageBlock (unitCarrierPassage (H := V)) () () = (1 : Matrix V V ℂ) := rfl
  have flip := unitNatural x ()
  simp only [Fintype.sum_unique, unit] at flip
  have same := read x a
  simp only [Matrix.mul_apply, Fintype.sum_unique] at same
  have left : (∑ y : V, (eta y () * effect () a) • passageBlock R x y) =
      eta x () • (effect () a • (1 : Matrix V V ℂ)) := by
    calc
      _ = effect () a • (∑ y : V, eta y () • passageBlock R x y) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl (fun y _ => by rw [smul_smul, mul_comm (effect () a)])
      _ = _ := by rw [flip, smul_comm]
  have right : (∑ b : A, (eta x () * effect () b) • passageBlock C b a) =
      eta x () • (∑ b : A, effect () b • passageBlock C b a) := by
    simp only [Finset.smul_sum, smul_smul]
  change (∑ y : V, (eta y () * effect () a) • passageBlock R x y) =
    ∑ b : A, (eta x () * effect () b) • passageBlock C b a at same
  rw [left, right] at same
  simpa only [Fintype.sum_unique, unit] using (smul_right_injective (Matrix V V ℂ) hx) same

/-- Insert the nonzero physical anchor into the exact reader slide.
The effect can then slide across the carrier, and the reflected
state slides in the same direction by unitarity. -/
theorem readerVacuum_passage
    (R : Matrix (V × V) (V × V) ℂ) (C : Matrix (V × A) (A × V) ℂ)
    (reader : Matrix V (A × V) ℂ) (eta : Matrix V Unit ℂ) (vacuum : Matrix A Unit ℂ)
    (live : eta ≠ 0) (unitNatural : MatrixPassNatural unitCarrierPassage R eta)
    (readerSlide : MatrixPassNatural (successiveCablePassage C R) R reader)
    (anchor : (reader * ((1 : Matrix A A ℂ) ⊗ₖ eta)).submatrix id (fun a => (a, ())) = eta * vacuumᴴ)
    (coisometry : C * Cᴴ = 1) :
    MatrixPassNatural unitCarrierPassage C vacuum := by
  let e := (Equiv.prodUnique A Unit).symm
  let U : Matrix (V × Unit) (Unit × V) ℂ := unitCarrierPassage
  have empty : reindexMatrixPassage e (successiveCablePassage C U) = C := by
    ext ⟨x, a⟩ ⟨b, y⟩
    change (passageBlock C a b * (1 : Matrix V V ℂ)) x y = passageBlock C a b x y
    rw [Matrix.mul_one]
  have read := (readerSlide.mul ((MatrixPassNatural.one C).kronecker unitNatural)).reindex e (Equiv.refl V)
  change MatrixPassNatural (reindexMatrixPassage e (successiveCablePassage C U)) R
    ((reader * ((1 : Matrix A A ℂ) ⊗ₖ eta)).submatrix id (fun a => (a, ()))) at read
  rw [empty, anchor] at read
  have effect := vacuumEffect_passage R C eta vacuumᴴ live unitNatural read
  simpa only [Matrix.conjTranspose_conjTranspose] using
    effect.adjoint coisometry (unitCarrierPassage_unitary (X := V)).1

end SymPlGH.CopyPartition
