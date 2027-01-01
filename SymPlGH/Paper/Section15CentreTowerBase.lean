module

public import SymPlGH.Evaluation.Odd.Fine.RefChainRealize
public import SymPlGH.Evaluation.Frames.FrobeniusCompress

/-!
# Column chains between references, and their transport to numbered coordinates

A **column chain** (`ColChain`) from a special dagger Frobenius reference `(X, m, η)` into a second
one `(X', m', η')` is a column map `K`, multiplicative on columns, unital, compatible with the point
adjoints, with `Kᴴ K` a nonzero multiple of the identity. Column chains compose (`ColChain.comp`),
the identity is one (`ColChain.refl`), and a chain from the reference of a slot resolution into a
reference in the standard form, read through a unitary numbering `ι` of its coordinates, is a
`RefChain` (`ColChain.toRefChain`). The product and the unit read through `ι` are again a special
dagger Frobenius reference in the standard form (`numberedMul_laws`, `numberedMul_std`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section Chain

variable {X X' X'' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  [Fintype X''] [DecidableEq X'']

/-- **A column chain between two references**: a column map, multiplicative on columns, unital
and compatible with the point adjoints, with `Kᴴ K` a nonzero multiple of the identity. -/
structure ColChain (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ) (m' : Matrix X' (X' × X') ℂ)
    (η' : Matrix X' Unit ℂ) where
  K : Matrix X' X ℂ
  mul : ∀ a b : Matrix X Unit ℂ,
    K * (frobeniusLeftAction m a * b) = frobeniusLeftAction m' (K * a) * (K * b)
  unit : K * η = η'
  star : ∀ a : Matrix X Unit ℂ,
    K * ((frobeniusLeftAction m a)ᴴ * η) = (frobeniusLeftAction m' (K * a))ᴴ * η'
  c : ℂ
  c_ne : c ≠ 0
  iso : Kᴴ * K = c • 1

namespace ColChain

/-- The identity is a column chain. -/
def refl (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ) : ColChain m η m η where
  K := 1
  mul a b := by simp only [Matrix.one_mul]
  unit := Matrix.one_mul η
  star a := by simp only [Matrix.one_mul]
  c := 1
  c_ne := one_ne_zero
  iso := by rw [conjTranspose_one, Matrix.one_mul, one_smul]

/-- **Column chains compose.** -/
def comp {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ} {m' : Matrix X' (X' × X') ℂ}
    {η' : Matrix X' Unit ℂ} {m'' : Matrix X'' (X'' × X'') ℂ} {η'' : Matrix X'' Unit ℂ}
    (A : ColChain m η m' η') (B : ColChain m' η' m'' η'') : ColChain m η m'' η'' where
  K := B.K * A.K
  mul a b := by
    rw [Matrix.mul_assoc, A.mul, B.mul, Matrix.mul_assoc, Matrix.mul_assoc]
  unit := by rw [Matrix.mul_assoc, A.unit, B.unit]
  star a := by
    rw [Matrix.mul_assoc, A.star, B.star, Matrix.mul_assoc]
  c := B.c * A.c
  c_ne := mul_ne_zero B.c_ne A.c_ne
  iso := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B.Kᴴ, B.iso, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, A.iso, smul_smul]

@[simp] theorem comp_K {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ} {m' : Matrix X' (X' × X') ℂ}
    {η' : Matrix X' Unit ℂ} {m'' : Matrix X'' (X'' × X'') ℂ} {η'' : Matrix X'' Unit ℂ}
    (A : ColChain m η m' η') (B : ColChain m' η' m'' η'') : (A.comp B).K = B.K * A.K := rfl

@[simp] theorem refl_K (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ) : (refl m η).K = 1 := rfl

end ColChain

end Chain

section Numbered

variable {X : Type} [Fintype X] [DecidableEq X] {k' : ℕ}

/-- The product of a reference read in numbered coordinates `ι`. -/
def numberedMul (ι : Matrix X (Fin k') ℂ) (m : Matrix X (X × X) ℂ) : Matrix (Fin k') (Fin k' × Fin k') ℂ :=
  ιᴴ * m * (ι ⊗ₖ ι)

/-- The unit of a reference read in numbered coordinates `ι`. -/
def numberedUnit (ι : Matrix X (Fin k') ℂ) (η : Matrix X Unit ℂ) : Matrix (Fin k') Unit ℂ := ιᴴ * η

variable {ι : Matrix X (Fin k') ℂ} (iso : ιᴴ * ι = 1) (iso' : ι * ιᴴ = 1)
include iso iso'

/-- Left multiplications read in numbered coordinates. -/
theorem numberedMul_leftAction (m : Matrix X (X × X) ℂ) (a : Matrix (Fin k') Unit ℂ) :
    frobeniusLeftAction (numberedMul ι m) a = ιᴴ * frobeniusLeftAction m (ι * a) * ι := by
  unfold frobeniusLeftAction numberedMul
  rw [Matrix.mul_assoc (ιᴴ * m), kronecker_mul_insertLeftUnit, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

/-- **The reference read in numbered coordinates is a special dagger Frobenius reference.** -/
theorem numberedMul_laws {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η 1) :
    SpecialDaggerFrobeniusMatrix (numberedMul ι m) (numberedUnit ι η) 1 :=
  specialDaggerFrobeniusMatrix_compress m η 1 laws (Matrix.one_mul m)
    (by rw [one_kronecker_one, Matrix.mul_one]) (Matrix.one_mul η) ι iso iso'

/-- **The reference read in numbered coordinates is in the standard form.** -/
theorem numberedMul_std {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    (std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace) (a : Matrix (Fin k') Unit ℂ) :
    ((numberedUnit ι η)ᴴ * a) () () = (frobeniusLeftAction (numberedMul ι m) a).trace := by
  rw [numberedMul_leftAction iso iso', Matrix.trace_mul_comm, ← Matrix.mul_assoc, iso', Matrix.one_mul,
    ← std, numberedUnit, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **A column chain read through a numbering of its target.** -/
def ColChain.numbered {Z : Type} [Fintype Z] [DecidableEq Z] {m₀ : Matrix Z (Z × Z) ℂ}
    {η₀ : Matrix Z Unit ℂ} {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ} (C : ColChain m₀ η₀ m η) :
    ColChain m₀ η₀ (numberedMul ι m) (numberedUnit ι η) where
  K := ιᴴ * C.K
  mul a b := by
    have h : ∀ Y : Matrix X Unit ℂ, ι * (ιᴴ * Y) = Y := fun Y => by
      rw [← Matrix.mul_assoc, iso', Matrix.one_mul]
    rw [numberedMul_leftAction iso iso', Matrix.mul_assoc, C.mul]
    simp only [Matrix.mul_assoc, h]
  unit := by rw [Matrix.mul_assoc, C.unit, numberedUnit]
  star a := by
    have h : ∀ Y : Matrix X Unit ℂ, ι * (ιᴴ * Y) = Y := fun Y => by
      rw [← Matrix.mul_assoc, iso', Matrix.one_mul]
    rw [numberedMul_leftAction iso iso', Matrix.mul_assoc, C.star, numberedUnit]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, h]
  c := C.c
  c_ne := C.c_ne
  iso := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc ι, iso',
      Matrix.one_mul, C.iso]

end Numbered

section ToRefChain

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {X : Type} [Fintype X] [DecidableEq X] {k' : ℕ}

/-- **A column chain from the reference of a slot resolution, read through a numbering of a
standard target, is a `RefChain`.** -/
def ColChain.toRefChain (R : F.SlotResolution sort k) {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η 1)
    (std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace)
    (C : ColChain (F.compMulOf sort R.ι) R.unitCol m η)
    {ι : Matrix X (Fin k') ℂ} (iso : ιᴴ * ι = 1) (iso' : ι * ιᴴ = 1) :
    RefChain R (numberedMul ι m) (numberedUnit ι η) :=
  let D := C.numbered iso iso'
  { laws := numberedMul_laws iso iso' laws
    std := numberedMul_std iso iso' std
    K := D.K
    mul := D.mul
    unit := D.unit
    star := D.star
    c := D.c
    c_ne := D.c_ne
    iso := D.iso }

end ToRefChain

section Perm

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The permutation matrix of the numbering `Fintype.equivFin` of a finite type. -/
def finNumbering (X : Type) [Fintype X] [DecidableEq X] : Matrix X (Fin (Fintype.card X)) ℂ :=
  fun x j => if Fintype.equivFin X x = j then 1 else 0

theorem finNumbering_iso : (finNumbering X)ᴴ * finNumbering X = 1 := by
  ext i j
  rw [Matrix.mul_apply, ← (Fintype.equivFin X).symm.sum_comp]
  simp [finNumbering, Matrix.one_apply, @eq_comm _ j i]

theorem finNumbering_iso' : finNumbering X * (finNumbering X)ᴴ = 1 := by
  ext x y
  simp [finNumbering, Matrix.mul_apply, Matrix.one_apply, eq_comm]

end Perm

end SymPlGH.Paper.Section15
