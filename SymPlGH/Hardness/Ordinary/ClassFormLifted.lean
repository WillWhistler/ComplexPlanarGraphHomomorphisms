module

public import SymPlGH.Hardness.Ordinary.ScalarTheorem
public import SymPlGH.Structure.Lift.Tests
public import Mathlib.LinearAlgebra.Matrix.Rank
public import SymPlGH.Structure.Grid.OrdinaryData
public import SymPlGH.Structure.Sheet.Labels
public import SymPlGH.Structure.Fields

@[expose] public section

attribute [local simp] Function.swap

/-!
# A matrix in class form with invertible quotient is a lifted table

Section 22 (the hypotheses of the grid theorem) read on
`LiftedTable` of `Structure/Lift/Tests` (Lemma 20.5). For
a `ClassForm` (physical classes of one size, torsion phases, symmetric
zero-free quotient with pairwise nonproportional rows and entry phases
roots of unity up to one scalar) whose quotient is invertible:

* proportional rows are exactly rows of one class
  (`ClassForm.rowsProportional_iff`), with root-of-unity ratios;
* every class has the common size, there are `r` classes, and the rank is
  `r`, read through the factorization `A = E K Eᵀ` and a left inverse of
  `E` (`ClassForm.rank_eq`);
* `liftedTable_of_classForm`: the table is a `LiftedTable`.

This is the passage from the premise of `GridTheorem` to the premise of
`GridStructure` (Lemma 31.4 → Theorems 22.8 and 23.3).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Structure
open scoped BigOperators Matrix

variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℂ} (F : ClassForm A)

/-- Every class of a class form is attained. -/
theorem ClassForm.exists_mem (i : Fin F.r) : ∃ x, F.cls x = i := by
  have : 0 < Fintype.card {x // F.cls x = i} := by rw [F.card i]; exact F.size_pos
  obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
  exact ⟨x, hx⟩

/-- Every scale of a class form is nonzero. -/
theorem ClassForm.xi_ne_zero (x : Fin q) : F.xi x ≠ 0 := (F.xi_torsion x).ne_zero

include F in
/-- Every entry of a matrix in class form is nonzero. -/
theorem ClassForm.entry_ne_zero (x y : Fin q) : A x y ≠ 0 := by
  rw [F.entry]
  exact mul_ne_zero (mul_ne_zero (F.xi_ne_zero x) (F.xi_ne_zero y)) (F.K_ne_zero _ _)

/-- The quotient matrix of a class form is symmetric. -/
theorem ClassForm.K_symm' (i j : Fin F.r) : F.K j i = F.K i j := by
  have := congrFun (congrFun F.k_symm i) j
  simpa [Matrix.transpose_apply] using this

include F in
/-- A matrix in class form is symmetric. -/
theorem ClassForm.symm (x y : Fin q) : A x y = A y x := by
  rw [F.entry, F.entry, F.K_symm']
  ring

/-- Proportional rows lie in one class, with ratio the phase ratio. -/
theorem ClassForm.cls_eq_of_row {x x' : Fin q} {c : ℂ} (h : ∀ y, A x y = c * A x' y) :
    F.cls x = F.cls x' ∧ c = F.xi x / F.xi x' := by
  have hx := F.xi_ne_zero x
  have hx' := F.xi_ne_zero x'
  have hK : ∀ l, F.K (F.cls x) l = (c * F.xi x' / F.xi x) * F.K (F.cls x') l := by
    intro l
    obtain ⟨y, rfl⟩ := F.exists_mem l
    have hy := h y
    rw [F.entry, F.entry] at hy
    have hy0 := F.xi_ne_zero y
    rw [div_mul_eq_mul_div, eq_div_iff hx]
    apply mul_left_cancel₀ hy0
    linear_combination hy
  have hcl : F.cls x = F.cls x' := by
    by_contra hne
    exact F.distinct (F.cls x') (F.cls x) (Ne.symm hne) ⟨_, hK⟩
  refine ⟨hcl, ?_⟩
  obtain ⟨y, -⟩ := F.exists_mem (F.cls x)
  have hy := h y
  rw [F.entry, F.entry, hcl] at hy
  have hK0 := F.K_ne_zero (F.cls x') (F.cls y)
  have hy0 := F.xi_ne_zero y
  rw [eq_div_iff hx']
  apply mul_left_cancel₀ (mul_ne_zero hy0 hK0)
  linear_combination -hy
/-- Two rows of a matrix in class form are proportional exactly when they lie in the same class. -/
theorem ClassForm.rowsProportional_iff (x x' : Fin q) :
    RowsProportional A x x' ↔ F.cls x = F.cls x' := by
  constructor
  · rintro ⟨c, -, h⟩
    exact (F.cls_eq_of_row h).1
  · intro h
    refine ⟨F.xi x / F.xi x', div_ne_zero (F.xi_ne_zero x) (F.xi_ne_zero x'), fun y => ?_⟩
    rw [F.entry, F.entry, h]
    have := F.xi_ne_zero x'
    field_simp

include F in
/-- A matrix in class form equals its transpose table. -/
theorem ClassForm.transposeTable_eq : transposeTable A = A := by
  funext y x
  exact F.symm x y

/-- Every row class of a matrix in class form has the common class size. -/
theorem ClassForm.rowClassSize_eq (x : Fin q) : rowClassSize A x = F.size := by
  classical
  unfold rowClassSize
  rw [← F.card (F.cls x), Fintype.card_subtype]
  congr 1
  ext x'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact F.rowsProportional_iff x' x

/-- A matrix in class form has as many row classes as its class form. -/
theorem ClassForm.rowClassCount_eq : rowClassCount A = F.r := by
  classical
  unfold rowClassCount
  let R : Fin F.r → Fin q := fun i => rowRep A (Classical.choose (F.exists_mem i))
  have hR : rowRep A = R ∘ F.cls := by
    funext x
    simp only [Function.comp, R]
    apply rowRep_eq_of_proportional
    rw [F.rowsProportional_iff, Classical.choose_spec (F.exists_mem (F.cls x))]
  have hinj : Function.Injective R := by
    intro i j h
    have := (rowsProportional_iff_rowRep_eq A _ _).mpr h
    rw [F.rowsProportional_iff, Classical.choose_spec (F.exists_mem i),
      Classical.choose_spec (F.exists_mem j)] at this
    exact this
  have hsurj : Finset.univ.image F.cls = Finset.univ := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact F.exists_mem i
  rw [hR, ← Finset.image_image, hsurj, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin]

/-- The class matrix with phases. -/
def ClassForm.E : Matrix (Fin q) (Fin F.r) ℂ :=
  Matrix.of fun x i => if F.cls x = i then F.xi x else 0

/-- Its left inverse. -/
def ClassForm.Linv : Matrix (Fin F.r) (Fin q) ℂ :=
  Matrix.of fun i x => if F.cls x = i then (F.xi x)⁻¹ / F.size else 0

/-- A matrix in class form factors as `E K Eᵀ`. -/
theorem ClassForm.factor : A = F.E * F.K * F.Eᵀ := by
  ext x y
  simp only [Matrix.mul_apply, ClassForm.E, Matrix.of_apply, Matrix.transpose_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [F.entry]
  ring

/-- The left inverse of a class form is a left inverse of its expansion matrix. -/
theorem ClassForm.Linv_mul_E : F.Linv * F.E = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [ClassForm.E, ClassForm.Linv, Matrix.of_apply]
  have hs : (F.size : ℂ) ≠ 0 := by exact_mod_cast F.size_pos.ne'
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq]
    have : ∀ x, (if F.cls x = i then (F.xi x)⁻¹ / F.size else 0) *
        (if F.cls x = i then F.xi x else 0) = if F.cls x = i then 1 / (F.size : ℂ) else 0 := by
      intro x
      split_ifs
      · have := F.xi_ne_zero x
        field_simp
      · simp
    simp only [this, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    rw [← Fintype.card_subtype, F.card]
    field_simp
  · rw [Matrix.one_apply_ne hij]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with h1 h2 <;> simp_all

/-- The quotient matrix is recovered from the factorization by the left inverse. -/
theorem ClassForm.K_eq : F.K = F.Linv * (F.E * F.K * F.Eᵀ) * F.Linvᵀ := by
  have h := F.Linv_mul_E
  have h' : F.Eᵀ * F.Linvᵀ = 1 := by rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  calc F.K = (F.Linv * F.E) * F.K * (F.Eᵀ * F.Linvᵀ) := by rw [h, h', Matrix.one_mul, Matrix.mul_one]
    _ = F.Linv * (F.E * F.K * F.Eᵀ) * F.Linvᵀ := by simp only [Matrix.mul_assoc]

/-- A matrix in class form with invertible quotient has rank the number of classes. -/
theorem ClassForm.rank_eq (hdet : F.K.det ≠ 0) : A.rank = F.r := by
  have hK : F.K.rank = F.r := by
    rw [Matrix.rank_of_isUnit F.K ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)),
      Fintype.card_fin]
  have hA : A.rank = (F.E * F.K * F.Eᵀ).rank := congrArg Matrix.rank F.factor
  apply le_antisymm
  · exact hA.trans_le (((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans_eq hK)
  · refine hK.symm.trans_le ?_
    calc F.K.rank = (F.Linv * (F.E * F.K * F.Eᵀ) * F.Linvᵀ).rank := congrArg Matrix.rank F.K_eq
      _ ≤ (F.E * F.K * F.Eᵀ).rank :=
        (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      _ = A.rank := hA.symm

/-- **The hypotheses of the grid theorem hold** (Section 22, on
`LiftedTable`): a nonempty matrix in class form with invertible quotient
is a lifted table. -/
theorem liftedTable_of_classForm (hdet : F.K.det ≠ 0) (hq : 0 < q) : LiftedTable A := by
  have hT := F.transposeTable_eq
  have twin : RowTwinRatiosTorsion A := by
    intro x x' c h
    rw [(F.cls_eq_of_row h).2, ← isTorsion_iff]
    exact (F.xi_torsion x).div (F.xi_torsion x')
  obtain ⟨i0, -⟩ : ∃ i : Fin F.r, True := ⟨F.cls ⟨0, hq⟩, trivial⟩
  have hps : ‖F.phaseScalar‖ = 1 := by
    have h1 := (F.phase_torsion i0 i0).norm_eq_one
    have hK := F.K_ne_zero i0 i0
    rw [norm_div, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.mpr hK)] at h1
    have : ‖F.phaseScalar‖ ≠ 0 := by
      intro h; rw [h, div_zero] at h1; exact zero_ne_one h1
    field_simp at h1
    linarith
  have hps0 : F.phaseScalar ≠ 0 := by
    intro h; rw [h, norm_zero] at hps; exact zero_ne_one hps
  refine ⟨hq, hq, F.entry_ne_zero, fun x x' => by rw [F.rowClassSize_eq, F.rowClassSize_eq],
    fun y y' => by rw [hT, F.rowClassSize_eq, F.rowClassSize_eq], ⟨by rw [hT], ?_⟩,
    twin, by rw [hT]; exact twin, F.phaseScalar, hps0, fun x y => ?_⟩
  · rw [F.rowClassCount_eq]
    exact F.rank_eq hdet
  · have hnorm : ‖A x y / F.phaseScalar‖ = ‖F.K (F.cls x) (F.cls y)‖ := by
      rw [norm_div, hps, div_one, F.entry, norm_mul, norm_mul,
        (F.xi_torsion x).norm_eq_one, (F.xi_torsion y).norm_eq_one, one_mul, one_mul]
    rw [hnorm, ← isTorsion_iff]
    have e : A x y / F.phaseScalar / (‖F.K (F.cls x) (F.cls y)‖ : ℂ) =
        F.xi x * F.xi y * (F.K (F.cls x) (F.cls y) / (‖F.K (F.cls x) (F.cls y)‖ : ℂ) /
          F.phaseScalar) := by
      rw [F.entry]; ring
    rw [e]
    exact ((F.xi_torsion x).mul (F.xi_torsion y)).mul (F.phase_torsion _ _)


/-- The grid data of an empty colour set. -/
def emptyGridData (A : Matrix (Fin 0) (Fin 0) ℂ) : GridData A where
  m := 0
  e := 0
  core := fun x => x.elim0
  bits := fun x => x.elim0
  lam := 1
  phase := fun x => x.elim0
  H := fun a => a.elim0
  kappa := fun ν => ν.elim0
  sign := fun _ ν => ν.elim0
  rep := fun k => k.1.elim0
  lam_ne_zero := one_ne_zero
  phase_torsion := fun x => x.elim0
  H_torsion := fun a => a.elim0
  kappa_ne_zero := fun ν => ν.elim0
  entry := fun x => x.elim0
  moment := fun _ a => a.elim0
  rep_core := fun k => k.1.elim0
  rep_bits := fun k => k.1.elim0

/-- **`GridTheorem` from `GridStructure`** (for Corollary 31.5): the
class form with invertible quotient is a lifted edge, the symmetric grid
is converted by `SymmetricGrid.toGridData`, and its labels are the
proportional classes by `GridPresentation.rowsProportional_iff`. -/
theorem gridTheorem_of_gridStructure (grid : SymPlGH.Assembly.GridStructure) : GridTheorem := by
  intro q P F hdet nh
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact ⟨emptyGridData _, fun x => x.elim0⟩
  have hl : (SymPlGH.Assembly.EdgeProblem.ordinary P).Lifted :=
    liftedTable_of_classForm F hdet hq
  obtain ⟨G⟩ := grid _ hl nh
  refine ⟨G.toGridData, fun x x' => ?_⟩
  rw [← F.rowsProportional_iff]
  have h := G.toPresentation.rowsProportional_iff x x'
  change RowsProportional (cmat P) x x' ↔ _ at h
  rw [h]
  change (G.label x = G.label x' ∧ G.word x = G.word x') ↔
    (G.label x = G.label x' ∧ (fun j => bitBool (G.word x j)) = fun j => bitBool (G.word x' j))
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, funext fun j => bitBool_injective (congrFun h2 j)⟩

end SymPlGH.Hardness.Ordinary
