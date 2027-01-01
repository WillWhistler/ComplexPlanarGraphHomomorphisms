module

public import SymPlGH.Core.Physical.PhysicalRegularPointIdempotents

/-!
# Coordinates of a normalized COPY point

In the one-wire coordinates each normalized copied point is a
single basis vector. This determines its adjoint as the matching
basis effect.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]

local notation "H₁" => (Fin 1 → C)

private theorem oneWireCoproduct_mul_entry (p : Matrix H₁ Unit ℂ) (x y : H₁) :
    ((oneWireCoproduct : Matrix (H₁ × H₁) H₁ ℂ) * p) (x, y) () =
      if x = y then p x () else 0 := by
  let D : Matrix (Fin 2 → C) H₁ ℂ := copyLastWireMatrix
  let e := Fin.appendEquiv (α := C) 1 1
  have read := Matrix.submatrix_mul_equiv D p e (Equiv.refl H₁) id
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at read
  change (D.submatrix e id * p) (x, y) () = _
  rw [read, Matrix.submatrix_apply]
  change (D * p) (Fin.append x y) () = _
  rw [copyLastWireMatrix_mul]
  have init : Fin.init (Fin.append x y) = x := by
    funext i
    exact Fin.append_left _ _ _
  have last : Fin.append x y (Fin.last 1) = y 0 := Fin.append_right _ _ (0 : Fin 1)
  have first : Fin.append x y (Fin.last 0).castSucc = x 0 := Fin.append_left _ _ (0 : Fin 1)
  rw [init, last, first]
  have same : y 0 = x 0 ↔ x = y := by
    constructor
    · intro eq
      funext i
      rw [show i = 0 from Subsingleton.elim _ _]
      exact eq.symm
    · rintro rfl
      rfl
  simp only [same]

/-- The code point corresponding to an ordinary basis vector. -/
def oneWireBasisPoint (a : H₁) : Matrix H₁ Unit ℂ :=
  Matrix.of fun x _ => if x = a then 1 else 0

/-- A basis state of the one-wire COPY is copied and normalized. -/
theorem oneWireBasisPoint_copyPoint (a : H₁) : OneWireCopyPoint (oneWireBasisPoint a) := by
  constructor
  · ext ⟨x, y⟩ t
    cases t
    rw [oneWireCoproduct_mul_entry]
    change (if x = y then (if x = a then (1 : ℂ) else 0) else 0) =
      (if x = a then 1 else 0) * (if y = a then 1 else 0)
    by_cases xeq : x = a <;> by_cases yeq : y = a <;> simp [xeq, yeq, Ne.symm]
  · ext x y
    cases x
    cases y
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, physicalCableUnit, oneWireBasisPoint]

/-- The nonzero entry of a normalized code point is one. -/
theorem OneWireCopyPoint.exists_basis {p : Matrix H₁ Unit ℂ} (point : OneWireCopyPoint p) :
    ∃ a : H₁, ∀ x, p x () = if x = a then 1 else 0 := by
  have relation (x y : H₁) : (if x = y then p x () else 0) = p x () * p y () := by
    have h := congrArg (fun M : Matrix (H₁ × H₁) Unit ℂ => M (x, y) ()) point.copied
    change ((oneWireCoproduct : Matrix (H₁ × H₁) H₁ ℂ) * p) (x, y) () = p x () * p y () at h
    rwa [oneWireCoproduct_mul_entry] at h
  have total : (∑ x : H₁, p x ()) = 1 := by
    have h := congrArg (fun M : Matrix Unit Unit ℂ => M () ()) point.normalized
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, physicalCableUnit] using h
  obtain ⟨a, ha⟩ : ∃ a, p a () ≠ 0 := by
    by_contra! zero
    simp [zero] at total
  have one : p a () = 1 := by
    have eq := relation a a
    rw [ite_eq_left rfl] at eq
    exact mul_left_cancel₀ ha (eq.symm.trans (mul_one _).symm)
  refine ⟨a, fun x => ?_⟩
  by_cases eq : x = a
  · simp [eq, one]
  · simpa [eq, one] using (relation x a).symm

end SymPlGH.CopyPartition
