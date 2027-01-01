module

public import SymPlGH.Problem.NativeFine.NativeFineFlatCode

/-!
# Common support of all fine projection atoms

The physical vacuum and the physical sum of squares are read
on the same fine representatives. Finite raw type forces
uniform vacuum classes and full flat support on each class.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.PlacedFineClassProjection

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {q l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)} {side : Bool}
  {E : Matrix (S × S) (S × S) ℂ}

local notation "site" => (fun _ : Fin 1 => side)

/-- The two paid fine tables supply the exact uniform class
support, diagonal and constant modulus of every code atom. -/
theorem exists_flatFineAtomSupport
    (A : MaskedHadamardClassNumbering H S) (f : Fin q ↪ (Fin 1 → Fin l ⊕ Fin r))
    (D : SplitExpectationModel S E) (root : Fin D.blockCount)
    (line : D.codeAtom root *ᵥ (1 : S → ℂ) = 1)
    (one : ∀ a, D.multiplicity a = 1) (uniform : ∀ a, D.size a = D.size root)
    (vacuum :
      let J := physicalPinChart f * numberedClassIncidence A.row
      D.codeAtom root ∈ R.currentCodeMapBank site site 0 0 J J)
    (schur :
      let J := physicalPinChart f * numberedClassIncidence A.row
      (Matrix.of fun a b => (projectionSchurRead D.codeAtom a b : ℂ)) ∈
        R.currentCodeMapBank site site 0 0 J J)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour site site)).Finite) :
    ∃ classes : Setoid S, 0 < D.blockCount ∧
      (∀ x, (matrixAverageClass classes x).card = D.blockCount) ∧
      D.codeAtom root = (matrixClassAverage classes).map Complex.ofReal ∧
      (∀ a i, D.codeAtom a i i = (D.blockCount : ℂ)⁻¹) ∧
      (∀ a i j, ¬ classes.r i j → D.codeAtom a i j = 0) ∧
      (∀ a i j, classes.r i j → ‖D.codeAtom a i j‖ = (D.blockCount : ℝ)⁻¹) := by
  let _ : Nonempty S := ⟨A.anchor⟩
  have idem (a : Fin D.blockCount) : D.codeAtom a * D.codeAtom a = D.codeAtom a :=
    (D.codeAtom_mul a a).trans (ite_eq_left rfl)
  have modVacuum (a b u v : S) :
      D.codeAtom root a b ≠ 0 → D.codeAtom root u v ≠ 0 →
        ‖D.codeAtom root a b‖ = ‖D.codeAtom root u v‖ :=
    fineTable_norm_eq A f vacuum finite
  obtain ⟨classes,s,pos,width,_,average⟩ :=
    exists_uniformClassAverage_of_commonModulus_projection _ (D.codeAtom_hermitian root) (idem root) line modVacuum
  have modSchur (a b u v : S) (first : projectionSchurRead D.codeAtom a b ≠ 0)
      (second : projectionSchurRead D.codeAtom u v ≠ 0) :
      projectionSchurRead D.codeAtom a b = projectionSchurRead D.codeAtom u v := by
    have nonnegative (i j : S) : 0 ≤ projectionSchurRead D.codeAtom i j :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have equal := fineTable_norm_eq A f schur finite (a := a) (b := b) (c := u) (d := v)
      (Complex.ofReal_ne_zero.mpr first) (Complex.ofReal_ne_zero.mpr second)
    change ‖(projectionSchurRead D.codeAtom a b : ℂ)‖ = ‖(projectionSchurRead D.codeAtom u v : ℂ)‖ at equal
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonnegative a b),
      abs_of_nonneg (nonnegative u v)] using equal
  have trace (a : Fin D.blockCount) : (D.codeAtom a).trace = (D.codeAtom root).trace := by
    rw [D.codeAtom_trace,D.codeAtom_trace,one,one,mul_one,mul_one,uniform]
  obtain ⟨count,diagonal,off,on⟩ := flat_projection_atoms_of_physicalSchur D.codeAtom
    D.codeAtom_hermitian idem D.codeAtom_sum root trace classes s pos width average modSchur
  have size : s = D.blockCount := by simpa only [Fintype.card_fin] using count.symm
  subst s
  simp only [Fintype.card_fin] at pos width diagonal on
  exact ⟨classes,pos,width,average,diagonal,off,on⟩

/-- The vacuum, diagonal and block trace identities survive
on the original coordinate COPY of the fine carrier. -/
theorem fineAtom_copyIdentities (D : SplitExpectationModel S E) (root : Fin D.blockCount)
    (one : ∀ a, D.multiplicity a = 1) (uniform : ∀ a, D.size a = D.size root)
    (classes : Setoid S) (size : ∀ x, (matrixAverageClass classes x).card = D.blockCount)
    (average : D.codeAtom root = (matrixClassAverage classes).map Complex.ofReal)
    (diagonal : ∀ a i, D.codeAtom a i i = (D.blockCount : ℂ)⁻¹)
    (off : ∀ a i j, ¬ classes.r i j → D.codeAtom a i j = 0) :
    let μ := (coordinateCopy (C := S))ᴴ
    (∀ a, μ * (D.codeAtom a ⊗ₖ (1 : Matrix S S ℂ)) * μᴴ =
      (D.blockCount : ℂ)⁻¹ • (1 : Matrix S S ℂ)) ∧
    (∀ a, μ * (D.codeAtom root ⊗ₖ D.codeAtom a) * μᴴ =
      (D.blockCount : ℂ)⁻¹ • D.codeAtom a) ∧
    ∀ a b, (μ * (D.codeAtom a ⊗ₖ D.codeAtom b) * μᴴ).trace =
      (D.blockCount : ℂ)⁻¹ * (D.size root : ℂ) := by
  intro μ
  have read (X Y : Matrix S S ℂ) (i j : S) :
      (μ * (X ⊗ₖ Y) * μᴴ) i j = X i j * Y i j := by
    change (((coordinateCopy (C := S))ᴴ * (X ⊗ₖ Y)) * ((coordinateCopy (C := S))ᴴ)ᴴ) i j = _
    rw [Matrix.conjTranspose_conjTranspose,mul_coordinateCopy_apply,coordinateCopy_adjoint_mul_apply]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro a
    ext i j
    rw [read,Matrix.smul_apply,smul_eq_mul]
    by_cases same : i = j
    · subst j
      rw [diagonal]
    · rw [Matrix.one_apply_ne same,mul_zero,mul_zero]
  · intro a
    ext i j
    rw [read,Matrix.smul_apply,smul_eq_mul]
    by_cases same : classes.r i j
    · rw [congrArg (fun M : Matrix S S ℂ => M i j) average]
      simp only [Matrix.map_apply,matrixClassAverage,same,ite_true,size,Complex.ofReal_inv,Complex.ofReal_natCast]
    · rw [off a i j same,mul_zero,mul_zero]
  · intro a b
    simp only [Matrix.trace,Matrix.diag,read,diagonal a,← Finset.mul_sum]
    rw [show (∑ i, D.codeAtom b i i) = (D.codeAtom b).trace from rfl,
      D.codeAtom_trace,one,mul_one,uniform]

end SymPlGH.TwoSorted.PlacedFineClassProjection
