module

public import SymPlGH.Problem.Masked.MaskedHadamardClassNumbering
public import SymPlGH.Core.DoubleHadamardFactorOrthogonality

/-!
# Double Hadamard form of the masked block

Choose one reference column in each class, using the mask's
literal anchor for its own class. The ratio theorem identifies
the opposite factor in the original row classes. The row
phases restoring the original interaction are its anchor entries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition
open scoped Classical Matrix BigOperators ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]
  {H : Matrix I I ℂ} {S : Finset I}

abbrev MaskedMaskedDoubleHadamardForm.Width := Fin (Fintype.card I / S.card)
open MaskedMaskedDoubleHadamardForm

private def dephaseAt (M : Matrix I I ℂ) (anchor : I) : Matrix I I ℂ :=
  Matrix.of fun i j => star (M i anchor) * M i j

private theorem dephaseAt_isHadamard (M : Matrix I I ℂ) (hadamard : M.IsHadamard) (anchor : I) :
    (dephaseAt M anchor).IsHadamard := by
  let D := Matrix.diagonal (fun i => star (M i anchor))
  have Dl : D * Dᴴ = 1 := by
    have unit (i : I) : star (M i anchor) * star (star (M i anchor)) = 1 := by
      rw [star_star,mul_comm,Unitary.mul_star_self_of_mem (hadamard.apply_mem _ _)]
    simp only [D,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    change Matrix.diagonal (fun i => star (M i anchor) * star (star (M i anchor))) = 1
    simp only [unit,Matrix.diagonal_one]
  have read : dephaseAt M anchor = D * M := by
    ext i j
    change star (M i anchor) * M i j = (Matrix.diagonal (fun x => star (M x anchor)) * M) i j
    rw [Matrix.diagonal_mul]
  have live : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨anchor⟩).ne'
  apply Matrix.IsHadamard.of_mul_conjTranspose
    (fun i j => mul_mem (Unitary.star_mem (hadamard.apply_mem i anchor)) (hadamard.apply_mem i j))
    _ (isRegular_iff_ne_zero.mpr live)
  change dephaseAt M anchor * (dephaseAt M anchor)ᴴ = _
  rw [read,Matrix.conjTranspose_mul]
  calc
    _ = D * (M * Mᴴ) * Dᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hadamard.mul_conjTranspose,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Dl]

/-- The two Hadamard factors, with the actual row gauge and
the reference column class visible. -/
structure MaskedDoubleHadamardForm (C : MaskedHadamardClassNumbering H S) where
  rowFactor : S → Matrix (Width (I := I) (S := S)) (Width (I := I) (S := S)) ℂ
  columnFactor : Width (I := I) (S := S) → Matrix S S ℂ
  rowHadamard : ∀ l, (rowFactor l).IsHadamard
  columnHadamard : ∀ j, (columnFactor j).IsHadamard
  anchor : ∀ l x, rowFactor l x C.referenceClass = 1
  exactValue : ∀ a j, H a j = H a C.anchor.val *
    (rowFactor (C.row a).2 (C.row a).1 (C.column j).1 *
      columnFactor (C.column j).1 (C.row a).2 (C.column j).2)

/-- In the uniform coordinates, the original block has the
double Hadamard form after the specified physical row gauge. -/
theorem nonempty_maskedDoubleHadamardForm (C : MaskedHadamardClassNumbering H S)
    (hadamard : H.IsHadamard) : Nonempty (MaskedDoubleHadamardForm C) := by
  let D := Width (I := I) (S := S)
  let _ : Nonempty D := ⟨C.referenceClass⟩
  let _ : Nonempty S := ⟨C.anchor⟩
  let r (l : S) : I := Quotient.out (C.rowChart.index.symm l)
  let j₀ (d : D) : I := if d = C.referenceClass then C.anchor.val else C.column.symm (d,C.anchor)
  have chosen (d : D) : (C.column (j₀ d)).1 = d := by
    by_cases home : d = C.referenceClass
    · subst d
      simpa only [j₀,ite_true] using (C.maskClass C.anchor.val).mpr C.anchor.property
    · simp only [j₀,ite_eq_right home,Equiv.apply_symm_apply]
  let K (l : S) : Matrix D D ℂ := Matrix.of fun x d =>
    dephaseAt H C.anchor.val (C.row.symm (x,l)) (j₀ d)
  let A (d : D) : Matrix S S ℂ := Matrix.of fun l s =>
    H (r l) (C.column.symm (d,s)) * star (H (r l) (j₀ d))
  have ref (a : I) :
      MaskedRadialRowChart.representative (H := H) (S := S) a = r (C.row a).2 := by
    change Quotient.out (maskedRadialRowClassOf H S a) = Quotient.out (C.rowChart.index.symm (C.row a).2)
    rw [C.rowClass,Equiv.symm_apply_apply]
  have value (a j : I) :
      dephaseAt H C.anchor.val a j = K (C.row a).2 (C.row a).1 (C.column j).1 *
        A (C.column j).1 (C.row a).2 (C.column j).2 := by
    let k := j₀ (C.column j).1
    have same := (chosen (C.column j).1).symm
    have ratio := C.ratio a j k same
    rw [ref] at ratio
    have rowIdentity : ((C.row a).1,(C.row a).2) = C.row a := Prod.eta _
    have colIdentity : ((C.column j).1,(C.column j).2) = C.column j := Prod.eta _
    simp only [K,A,Matrix.of_apply,rowIdentity,colIdentity,Equiv.symm_apply_apply,dephaseAt]
    change _ = (star (H a C.anchor.val) * H a k) *
      (H (r (C.row a).2) j * star (H (r (C.row a).2) k))
    rw [← ratio]
    calc
      _ = (star (H a C.anchor.val) * H a j) * (H a k * star (H a k)) := by
        rw [Unitary.mul_star_self_of_mem (hadamard.apply_mem a k),mul_one]
      _ = _ := by ring
  have table : (dephaseAt H C.anchor.val).submatrix C.row.symm C.column.symm = doubleHadamardTable K A := by
    ext x y
    have h := value (C.row.symm x) (C.column.symm y)
    simpa only [Matrix.submatrix_apply,doubleHadamardTable,Matrix.of_apply,Equiv.apply_symm_apply] using h
  have full : (doubleHadamardTable K A).IsHadamard := by
    rw [← table]
    exact (Matrix.isHadamard_submatrix_equiv_iff C.row.symm C.column.symm).mpr (dephaseAt_isHadamard H hadamard C.anchor.val)
  have rowUnit (l : S) (x d : D) : K l x d ∈ unitary ℂ :=
    (dephaseAt_isHadamard H hadamard C.anchor.val).apply_mem _ _
  have colUnit (d : D) (l s : S) : A d l s ∈ unitary ℂ :=
    mul_mem (hadamard.apply_mem _ _) (Unitary.star_mem (hadamard.apply_mem _ _))
  obtain ⟨rowHadamard,colHadamard⟩ := doubleHadamard_factors K A full rowUnit colUnit
  refine ⟨⟨K,A,rowHadamard,colHadamard,?_,?_⟩⟩
  · intro l x
    simp only [K,Matrix.of_apply,j₀,ite_true,dephaseAt]
    rw [mul_comm,Unitary.mul_star_self_of_mem (hadamard.apply_mem _ _)]
  · intro a j
    rw [← value]
    change H a j = H a C.anchor.val * (star (H a C.anchor.val) * H a j)
    rw [← mul_assoc,Unitary.mul_star_self_of_mem (hadamard.apply_mem _ _),one_mul]

end SymPlGH.TwoSorted
