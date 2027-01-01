module

public import SymPlGH.Evaluation.Odd.Structure.OuterStepSpectators
public import SymPlGH.Even.Record.ActionReaderLine
public import SymPlGH.Core.Physical.PhysicalRegularSlotMultiplication

/-!
# The step merge is the product by the images of the two slots (Lemmas 13.19 and 15.17)

Lemma 13.19 (the merges `β_i = m (I ⊗ γ_i)` copy slots of the regular frame into new wires), Lemma 15.17 (the
old slot maps into it by the relative unit).

* `appendWire_submatrix_kron`, `appendWire_mul_placed`: an identity wire appended to a box, on appended coordinates;
* `twoSlotCopy_adjoint_mul_placed`: **the adjoint of the physical copy of two slots, on a column with points on the
  two new wires, is the product by the images of the points at the two slots**,
  `Vᴴ (A ⊗ p₁ ⊗ p₂) = m (m (A ⊗ γ_i p₁) ⊗ γ_j p₂)`, from the slot multiplications being the adjoint copies;
* `compress_twoMerges`: the compression by the coordinates of the regular range of two such products;
* `onePairIota_eq_placed`: the coordinates of the old frame with one pair, with the points of the pair on the two new
  wires;
* `stepOne_adjoint_eq_merges`: **the adjoint of the step merge at `x` is the merge of the point of sort `false` at
  its slot of that sort followed by the merge of the point of sort `true` at the other**:
  `stepOne_xᴴ = m (m (1 ⊗ γ_(x₁)) ⊗ γ_(x₂))` in the coordinates of the reference.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Kronecker

section Append

variable {C : Type} [Fintype C] [DecidableEq C]

/-- An identity wire appended to a box, read on appended coordinates. -/
theorem appendWire_submatrix_kron {a b : ℕ} (M : Matrix (Fin a → C) (Fin b → C) ℂ) :
    (appendWireMatrix M).submatrix (Fin.appendEquiv a 1) (Fin.appendEquiv b 1) =
      M ⊗ₖ (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ) := by
  ext ⟨x, u⟩ ⟨y, v⟩
  change appendWireMatrix M (Fin.append x u) (Fin.append y v) =
    M x y * (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ) u v
  have init (w : ℕ) (t : Fin w → C) (s : Fin 1 → C) : Fin.init (Fin.append t s) = t := by
    funext i
    exact Fin.append_left _ _ _
  have last (w : ℕ) (t : Fin w → C) (s : Fin 1 → C) : Fin.append t s (Fin.last w) = s 0 :=
    Fin.append_right t s (0 : Fin 1)
  have eq : u 0 = v 0 ↔ u = v := by
    constructor
    · intro h
      funext i
      rw [show i = 0 from Subsingleton.elim _ _]
      exact h
    · rintro rfl
      rfl
  rw [appendWireMatrix_apply, init, init, last, last, Matrix.one_apply]
  by_cases h : u = v <;> simp [eq, h]

/-- **An identity wire appended to a box, after a column placed on appended coordinates.** -/
theorem appendWire_mul_placed {a b : ℕ} {K L : Type} (M : Matrix (Fin a → C) (Fin b → C) ℂ)
    (N : Matrix (Fin b → C) K ℂ) (z : Matrix (Fin 1 → C) L ℂ) {Q : Type} (g : Q → K × L) :
    appendWireMatrix M * (N ⊗ₖ z).submatrix (Fin.appendEquiv b 1).symm g =
      ((M * N) ⊗ₖ z).submatrix (Fin.appendEquiv a 1).symm g := by
  have hA : appendWireMatrix M = (M ⊗ₖ (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ)).submatrix
      (Fin.appendEquiv a 1).symm (Fin.appendEquiv b 1).symm := by
    rw [← appendWire_submatrix_kron, Matrix.submatrix_submatrix]
    simp only [Equiv.self_comp_symm, Matrix.submatrix_id_id]
  rw [hA, Matrix.submatrix_mul_equiv _ _ _ (Fin.appendEquiv b 1).symm, ← mul_kronecker_mul, Matrix.one_mul]

end Append

section TwoSlots

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "γ" => physicalRegularSlotMap (n := n) R square braid self fix natural

include flip in
/-- **The adjoint of the physical copy of two slots on a column with points on the two new wires** is the product by
the images of the points at the two slots: `Vᴴ (A ⊗ p₁ ⊗ p₂) = m (m (A ⊗ γ_i p₁) ⊗ γ_j p₂)`. -/
theorem twoSlotCopy_adjoint_mul_placed (i j : Fin (n + 2)) {K P₁ P₂ : Type}
    (A : Matrix (Fin (n + 2) → C) K ℂ) (p₁ : Matrix (Fin 1 → C) P₁ ℂ) (p₂ : Matrix (Fin 1 → C) P₂ ℂ) :
    (physicalRegularTwoSlotCopy (n := n) R square braid self fix natural i j)ᴴ *
        (((A ⊗ₖ p₁).submatrix (Fin.appendEquiv (n + 2) 1).symm id) ⊗ₖ p₂).submatrix
          (Fin.appendEquiv (n + 3) 1).symm (Equiv.prodAssoc K P₁ P₂).symm =
      (m * ((m * (A ⊗ₖ (γ i * p₁))) ⊗ₖ (γ j * p₂))).submatrix id (Equiv.prodAssoc K P₁ P₂).symm := by
  have hU : ∀ k : Fin (n + 2), (physicalRegularSlotCopy (n := n) R square braid self fix natural k)ᴴ =
      (m * ((1 : Matrix (Fin (n + 2) → C) (Fin (n + 2) → C) ℂ) ⊗ₖ γ k)).submatrix id
        (Fin.appendEquiv (n + 2) 1).symm := fun k =>
    (physicalRegularSlotMultiplication_eq_copy R square braid self fix natural flip k).symm
  unfold physicalRegularTwoSlotCopy
  rw [Matrix.conjTranspose_mul, appendWireMatrix_adjoint, Matrix.mul_assoc, appendWire_mul_placed, hU i,
    Matrix.submatrix_mul_equiv _ _ _ (Fin.appendEquiv (n + 2) 1).symm, Matrix.mul_assoc, ← mul_kronecker_mul,
    Matrix.one_mul, hU j, Matrix.submatrix_mul_equiv _ _ _ (Fin.appendEquiv (n + 2) 1).symm, Matrix.mul_assoc,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.submatrix_id_id]

end TwoSlots

end SymPlGH.CopyPartition

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Even.Record
open scoped Kronecker

section Compress

variable {Hf Tf Kf P₁ P₂ : Type} [Fintype Hf] [DecidableEq Hf] [Fintype Tf] [Fintype Kf] [DecidableEq Kf]
  [Fintype P₁] [DecidableEq P₁] [Fintype P₂] [DecidableEq P₂]

/-- **The compression of two products by images** (matrix algebra): with `J` the sector, `ι` the coordinates of the
regular range and the products of images in the regular range, the compressed product of the compressed images is the
compression of the product of the images. -/
theorem compress_twoMerges (M : Matrix Hf (Hf × Hf) ℂ) (J : Matrix Hf Tf ℂ) (ι : Matrix Tf Kf ℂ)
    (Λ Q : Matrix Hf Hf ℂ) (U₁ : Matrix Hf P₁ ℂ) (U₂ : Matrix Hf P₂ ℂ)
    (hJJ : J * Jᴴ = Λ) (hJs : Λ * J = J) (hJΛ : Jᴴ * Λ = Jᴴ) (hrs : ι * ιᴴ * Jᴴ = Jᴴ * Q)
    (hQ₁ : Q * U₁ = U₁) (hQ₂ : Q * U₂ = U₂) (hMΛ : M * (Λ ⊗ₖ Λ) = Λ * M) (hQM : Q * M = M) :
    (ιᴴ * Jᴴ * M * ((J * ι) ⊗ₖ (J * ι))) *
        ((ιᴴ * Jᴴ * M * ((J * ι) ⊗ₖ (J * ι)) * ((1 : Matrix Kf Kf ℂ) ⊗ₖ (ιᴴ * (Jᴴ * U₁)))) ⊗ₖ
          (ιᴴ * (Jᴴ * U₂))) =
      ιᴴ * Jᴴ * (M * ((M * ((J * ι) ⊗ₖ U₁)) ⊗ₖ U₂)) := by
  have hP : J * ι * (ιᴴ * Jᴴ) = Λ * Q := by
    calc J * ι * (ιᴴ * Jᴴ) = J * (ι * ιᴴ * Jᴴ) := by simp only [Matrix.mul_assoc]
      _ = Λ * Q := by rw [hrs, ← Matrix.mul_assoc, hJJ]
  have hγ₁ : J * ι * (ιᴴ * (Jᴴ * U₁)) = Λ * U₁ := by
    rw [← Matrix.mul_assoc (ιᴴ), ← Matrix.mul_assoc, hP, Matrix.mul_assoc, hQ₁]
  have hγ₂ : J * ι * (ιᴴ * (Jᴴ * U₂)) = Λ * U₂ := by
    rw [← Matrix.mul_assoc (ιᴴ), ← Matrix.mul_assoc, hP, Matrix.mul_assoc, hQ₂]
  have hΛA : Λ * (J * ι) = J * ι := by rw [← Matrix.mul_assoc, hJs]
  have inner : ιᴴ * Jᴴ * M * ((J * ι) ⊗ₖ (J * ι)) * ((1 : Matrix Kf Kf ℂ) ⊗ₖ (ιᴴ * (Jᴴ * U₁))) =
      ιᴴ * Jᴴ * (M * ((J * ι) ⊗ₖ U₁)) := by
    rw [Matrix.mul_assoc _ ((J * ι) ⊗ₖ (J * ι)), ← mul_kronecker_mul, Matrix.mul_one, hγ₁,
      show (J * ι) ⊗ₖ (Λ * U₁) = (Λ ⊗ₖ Λ) * ((J * ι) ⊗ₖ U₁) by rw [← mul_kronecker_mul, hΛA],
      ← Matrix.mul_assoc, Matrix.mul_assoc (ιᴴ * Jᴴ) M, hMΛ, ← Matrix.mul_assoc, Matrix.mul_assoc ιᴴ Jᴴ Λ, hJΛ]
    simp only [Matrix.mul_assoc]
  have hZ : ∀ {P : Type} (Z : Matrix Hf P ℂ), J * ι * (ιᴴ * Jᴴ * Z) = Λ * (Q * Z) := by
    intro P Z
    rw [show J * ι * (ιᴴ * Jᴴ * Z) = (J * ι * (ιᴴ * Jᴴ)) * Z by simp only [Matrix.mul_assoc], hP,
      Matrix.mul_assoc]
  rw [inner, Matrix.mul_assoc _ ((J * ι) ⊗ₖ (J * ι)), ← mul_kronecker_mul, hγ₂, hZ, ← Matrix.mul_assoc Q, hQM,
    show (Λ * (M * ((J * ι) ⊗ₖ U₁))) ⊗ₖ (Λ * U₂) = (Λ ⊗ₖ Λ) * ((M * ((J * ι) ⊗ₖ U₁)) ⊗ₖ U₂) by
      rw [← mul_kronecker_mul],
    ← Matrix.mul_assoc, Matrix.mul_assoc (ιᴴ * Jᴴ) M, hMΛ, ← Matrix.mul_assoc, Matrix.mul_assoc ιᴴ Jᴴ Λ, hJΛ]
  simp only [Matrix.mul_assoc]

end Compress

section Step

variable (F : CodeFamily Bool) (O : OuterOpening F)

/-- The points of one code on one wire. -/
abbrev wirePointMat (s : Bool) : Matrix (Fin 1 → F.Pt) (F.X s) ℂ :=
  Matrix.of fun w a => if w 0 = ⟨s, a⟩ then 1 else 0

/-- **The coordinates of the old frame with one pair, with the points of the pair on the two new wires.** -/
theorem onePairIota_eq_placed :
    onePairIota F O =
      (((fusedOldIota F O ⊗ₖ wirePointMat F false).submatrix (Fin.appendEquiv (O.n + 2) 1).symm id) ⊗ₖ
        wirePointMat F true).submatrix (Fin.appendEquiv (O.n + 3) 1).symm
          (Equiv.prodAssoc (Fin O.k) (F.X false) (F.X true)).symm := by
  ext y ⟨t, a, b⟩
  simp only [onePairIota, adjOnePairMat, fusedSortPoint, Matrix.submatrix_apply, kroneckerMap_apply, id,
    Equiv.prodAssoc_symm_apply, Equiv.refl_apply, Matrix.of_apply]
  rw [mul_assoc (fusedOldIota F O _ t)]
  rfl

/-- **The adjoint of the step merge at `x` is the product by the point of sort `false` at its slot of that sort,
then by the point of sort `true` at the other** (Lemmas 13.19 and 15.17). -/
theorem stepOne_adjoint_eq_merges (x : PositionPair F O) :
    (stepOne F O x)ᴴ =
      (F.compMulOf O.sort O.res.ι * ((F.compMulOf O.sort O.res.ι *
        ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ compSlotCols O.res false (pairSlots F O x).1)) ⊗ₖ
          compSlotCols O.res true (pairSlots F O x).2)).submatrix id
        (Equiv.prodAssoc (Fin O.k) (F.X false) (F.X true)).symm := by
  have hV := twoSlotCopy_adjoint_mul_placed F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural
    F.fR_flip (pairSlots F O x).1 (pairSlots F O x).2 (fusedOldIota F O) (wirePointMat F false)
    (wirePointMat F true)
  have hc : ∀ (s : Bool) (j : Fin (O.n + 2)),
      physicalRegularSlotMap (n := O.n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural j *
        wirePointMat F s = fusedSlotCols F j * pointIncl F s := by
    intro s j
    ext v a
    simp only [Matrix.mul_apply, wirePointMat, Matrix.of_apply, fusedSlotCols, pointIncl, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, CodeFamily.fusedSlotPoint, physicalRegularSlotPoint,
      oneWireBasisPoint]
    rw [Finset.sum_eq_single (fun _ => (⟨s, a⟩ : F.Pt)) (fun w _ hw => ?_) (by simp)]
    · simp
    · have h : ¬ w 0 = ⟨s, a⟩ := fun h => hw (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h)
      simp [h]
  rw [hc, hc] at hV
  have e : (stepOne F O x)ᴴ = (fusedOldIota F O)ᴴ *
      ((physicalRegularTwoSlotCopy (n := O.n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural
        (pairSlots F O x).1 (pairSlots F O x).2)ᴴ * onePairIota F O) := by
    simp only [stepOne, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e, onePairIota_eq_placed, hV]
  simp only [compSlotCols]
  rw [compMulOf_eq_regular O.res,
    compress_twoMerges _ (F.sectorMat O.sort) O.res.ι (F.sortProjection O.sort) (F.fQ O.n) _ _
      (F.sectorMat_range O.sort) (CodeFamily.sort_sectorMat F O.sort) (CodeFamily.sectorMat_adj_sort F O.sort)
      O.res.range_sectorAdj (by rw [← Matrix.mul_assoc, fusedSlotCols_supported])
      (by rw [← Matrix.mul_assoc, fusedSlotCols_supported]) regular_sort_kron
      (by rw [CodeFamily.regularMul_eq, ← Matrix.mul_assoc, CodeFamily.fQ_idem])]
  rw [show fusedOldIota F O = F.sectorMat O.sort * O.res.ι from rfl, Matrix.conjTranspose_mul]
  ext v q
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

end Step

end SymPlGH.Evaluation.Odd
