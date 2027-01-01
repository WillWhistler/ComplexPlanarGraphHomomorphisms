module

public import SymPlGH.Problem.Masked.MaskedFineTraceChart
public import SymPlGH.Problem.Masked.MaskedHadamardBank

@[expose] public section

attribute [local simp] Function.swap

/-!
# The two outer banks in the original fine host

The transported right outer bank is block diagonal on the
fine row classes. The transported fine column projections
are block diagonal on the original left outer classes.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition Matrix
open scoped Classical Matrix

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {C : MaskedHadamardClassNumbering H S} {D : MaskedHadamardClassNumbering Hᵀ T}

abbrev MaskedFineBanks.Width (s : Finset (Fin q)) := Fin (Fintype.card (Fin q) / s.card)
open MaskedFineBanks

/-- The diagonal of the original fine row projection. -/
theorem fineRowCorner_diagonal (C : MaskedHadamardClassNumbering H S) (a : S) :
    fineRowCorner C a = Matrix.diagonal (fun x => if (C.row x).2 = a then 1 else 0) := by
  ext x y
  rw [Matrix.diagonal_apply]
  by_cases same : x = y
  · subst y
    simp only [fineRowCorner, Matrix.sum_apply, checkerboardRowProjection_apply, and_self, ite_true]
    have read (i : Width S) : x = C.row.symm (i,a) ↔ (C.row x).1 = i ∧ (C.row x).2 = a := by
      rw [Equiv.eq_symm_apply, Prod.ext_iff]
    simp only [read]
    by_cases inClass : (C.row x).2 = a
    · simp [inClass]
    · simp [inClass]
  · have never (i : Width S) : ¬ (x = C.row.symm (i,a) ∧ y = C.row.symm (i,a)) :=
      fun h => same (h.1.trans h.2.symm)
    simp [fineRowCorner, Matrix.sum_apply, checkerboardRowProjection_apply, never, same]

/-- The transported outer bank commutes with every original
fine row projection. -/
theorem fineRowCorner_commutes_rightOuter (F : MaskedDoubleHadamardForm C) (a : S) (j : Width S) :
    Commute (fineRowCorner C a) (MaskedDoubleHadamardForm.transportedColumnClass (C := C) j) := by
  rw [fineRowCorner_diagonal]
  exact F.transportedColumnClass_commutes_diagonal _ (fun _ _ same => by rw [same]) j

/-- The normalized left bank read of one fine column projection. -/
theorem fineColumnCorner_bankRead (G : MaskedDoubleHadamardForm D) (hadamard : H.IsHadamard)
    (b : T) (i j : Fin q) :
    fineColumnCorner D b i j =
      if (D.column i).1 = (D.column j).1 then
        (T.card : ℂ)⁻¹ *
          (G.columnFactor (D.column i).1 b (D.column i).2 *
            star (G.columnFactor (D.column j).1 b (D.column j).2))
      else 0 := by
  let z (x : Width T) := D.row.symm (x,b)
  let α := G.columnFactor (D.column i).1 b (D.column i).2 *
    star (G.columnFactor (D.column j).1 b (D.column j).2)
  let K₀ := G.rowFactor b
  have read (x : Width T) (a : Fin q) :
      H a (z x) = Hᵀ (z x) D.anchor.val *
        (K₀ x (D.column a).1 * G.columnFactor (D.column a).1 b (D.column a).2) := by
    change Hᵀ (z x) a = _
    rw [G.exactValue (z x) a, show D.row (z x) = (x,b) from D.row.apply_symm_apply _, ← mul_assoc]
  have pair (x : Width T) :
      H i (z x) * star (H j (z x)) = α * (K₀ x (D.column i).1 * star (K₀ x (D.column j).1)) := by
    rw [read x i, read x j]
    simp only [star_mul]
    calc
      _ = (Hᵀ (z x) D.anchor.val * star (Hᵀ (z x) D.anchor.val)) *
          (α * (K₀ x (D.column i).1 * star (K₀ x (D.column j).1))) := by
        dsimp only [α]
        ring
      _ = _ := by
        rw [Unitary.mul_star_self_of_mem (hadamard.transpose.apply_mem (z x) D.anchor.val), one_mul]
  have gram :
      (∑ x : Width T, K₀ x (D.column i).1 * star (K₀ x (D.column j).1)) =
        (Fintype.card (Width T) : ℂ) * if (D.column i).1 = (D.column j).1 then 1 else 0 := by
    have value : (K₀ᴴ * K₀) (D.column j).1 (D.column i).1 =
        ((Fintype.card (Width T) : ℂ) •
          (1 : Matrix (Width T) (Width T) ℂ)) (D.column j).1 (D.column i).1 :=
      congrArg (fun M : Matrix (Width T) (Width T) ℂ => M (D.column j).1 (D.column i).1)
        (G.rowHadamard b).conjTranspose_mul
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, mul_comm (star _), eq_comm] using value
  have card : (Fintype.card (Fin q) : ℂ) =
      (Fintype.card (Width T) : ℂ) * (T.card : ℂ) := by
    simpa only [Nat.cast_mul,Fintype.card_coe] using
      congrArg (fun n : ℕ => (n : ℂ)) ((Fintype.card_congr D.row).trans (Fintype.card_prod _ _))
  let _ : Nonempty (Width T) := ⟨D.referenceClass⟩
  have live : (Fintype.card (Width T) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have scale : (Fintype.card (Fin q) : ℂ)⁻¹ * (Fintype.card (Width T) : ℂ) = (T.card : ℂ)⁻¹ := by
    rw [card, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ live, mul_one]
  simp only [fineColumnCorner, Matrix.sum_apply, checkerboardColumnProjection_apply, ← Finset.mul_sum]
  change (Fintype.card (Fin q) : ℂ)⁻¹ * (∑ x, H i (z x) * star (H j (z x))) = _
  simp_rw [pair, ← Finset.mul_sum, gram]
  by_cases same : (D.column i).1 = (D.column j).1
  · rw [ite_eq_left same, ite_eq_left same, mul_one]
    calc
      _ = ((Fintype.card (Fin q) : ℂ)⁻¹ * (Fintype.card (Width T) : ℂ)) * α := by ring
      _ = _ := by rw [scale]
  · rw [ite_eq_right same, ite_eq_right same, mul_zero, mul_zero, mul_zero]

/-- The left outer projection and fine column projection are on
the same original bank and commute. -/
theorem fineColumnCorner_commutes_leftOuter (G : MaskedDoubleHadamardForm D) (hadamard : H.IsHadamard)
    (b : T) (i : Width T) :
    Commute (fineColumnCorner D b) (MaskedDoubleHadamardForm.columnClassProjector (C := D) i) := by
  ext x y
  rw [MaskedDoubleHadamardForm.columnClassProjector, Matrix.mul_diagonal, Matrix.diagonal_mul,
    fineColumnCorner_bankRead G hadamard b x y]
  split
  · rename_i same
    rw [same, mul_comm]
  · simp

/-- Transporting the diagonal fine projection gives its column
projection in the original host coordinates. -/
theorem fineColumnCorner_eq_transport (D : MaskedHadamardClassNumbering Hᵀ T) (b : T) :
    fineColumnCorner D b = (Fintype.card (Fin q) : ℂ)⁻¹ • (H * fineRowCorner D b * Hᴴ) := by
  ext i j
  simp only [fineRowCorner_diagonal, fineColumnCorner, Matrix.sum_apply, checkerboardColumnProjection_apply,
    Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  congr 1
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  rw [← D.row.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, mul_ite, ite_mul, mul_zero, zero_mul, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Absorption of a fine row projection by its own outer class. -/
theorem fineRowCorner_absorb_outer {H' : Matrix (Fin q) (Fin q) ℂ}
    (C : MaskedHadamardClassNumbering H S) (D : MaskedHadamardClassNumbering H' T)
    (refines : ∀ x y, (C.row x).2 = (C.row y).2 → (D.column x).1 = (D.column y).1)
    (a : S) :
    let Z := MaskedDoubleHadamardForm.columnClassProjector (C := D) (C.outerOfFine D a)
    Z * fineRowCorner C a = fineRowCorner C a ∧ fineRowCorner C a * Z = fineRowCorner C a := by
  intro Z
  change MaskedDoubleHadamardForm.columnClassProjector (C := D) (C.outerOfFine D a) *
    fineRowCorner C a = fineRowCorner C a ∧ fineRowCorner C a *
      MaskedDoubleHadamardForm.columnClassProjector (C := D) (C.outerOfFine D a) = fineRowCorner C a
  rw [fineRowCorner_diagonal, MaskedDoubleHadamardForm.columnClassProjector,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have occurs (x : Fin q) (h : (C.row x).2 = a) :
      (D.column x).1 = C.outerOfFine D a := by
    rw [← h, C.outerOfFine_read D refines x]
  constructor <;> apply congrArg Matrix.diagonal <;> funext x
  · by_cases h : (C.row x).2 = a
    · simp [h, occurs x h]
    · simp [h]
  · by_cases h : (C.row x).2 = a
    · simp [h, occurs x h]
    · simp [h]

private theorem transported_product (hadamard : H.IsHadamard)
    (live : (Fintype.card (Fin q) : ℂ) ≠ 0) (A B : Matrix (Fin q) (Fin q) ℂ) :
    ((Fintype.card (Fin q) : ℂ)⁻¹ • (H * A * Hᴴ)) *
        ((Fintype.card (Fin q) : ℂ)⁻¹ • (H * B * Hᴴ)) =
      (Fintype.card (Fin q) : ℂ)⁻¹ • (H * (A * B) * Hᴴ) := by
  have contract :
      (H * A * Hᴴ) * (H * B * Hᴴ) =
        (Fintype.card (Fin q) : ℂ) • (H * (A * B) * Hᴴ) := calc
    _ = H * A * (Hᴴ * H) * B * Hᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hadamard.conjTranspose_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc H]
  rw [Matrix.smul_mul, Matrix.mul_smul, contract, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ live, mul_one]

/-- The transported fine column projection is absorbed by its
corresponding transported outer class. -/
theorem fineColumnCorner_absorb_outer (C : MaskedHadamardClassNumbering H S)
    (D : MaskedHadamardClassNumbering Hᵀ T) (hadamard : H.IsHadamard)
    (refines : ∀ x y, (D.row x).2 = (D.row y).2 → (C.column x).1 = (C.column y).1)
    (b : T) :
    let Z := MaskedDoubleHadamardForm.transportedColumnClass (C := C) (D.outerOfFine C b)
    Z * fineColumnCorner D b = fineColumnCorner D b ∧ fineColumnCorner D b * Z = fineColumnCorner D b := by
  intro Z
  have live : (Fintype.card (Fin q) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨C.anchor.val⟩).ne'
  have h := fineRowCorner_absorb_outer D C refines b
  dsimp only at h
  dsimp only [Z, MaskedDoubleHadamardForm.transportedColumnClass]
  rw [fineColumnCorner_eq_transport, transported_product hadamard live, transported_product hadamard live, h.1, h.2]
  exact ⟨rfl,rfl⟩

/-- Each ordered fine product belongs to the corner indexed
by its pair of original outer classes. -/
theorem fineHostCorner_supported (F : MaskedDoubleHadamardForm C) (G : MaskedDoubleHadamardForm D)
    (hadamard : H.IsHadamard)
    (leftRefines : ∀ x y, (C.row x).2 = (C.row y).2 → (D.column x).1 = (D.column y).1)
    (rightRefines : ∀ x y, (D.row x).2 = (D.row y).2 → (C.column x).1 = (C.column y).1)
    (a : S) (b : T) :
    let L := MaskedDoubleHadamardForm.columnClassProjector (C := D) (C.outerOfFine D a)
    let R := MaskedDoubleHadamardForm.transportedColumnClass (C := C) (D.outerOfFine C b)
    let P := fineRowCorner C a
    let Q := fineColumnCorner D b
    (L * R) * (Q * P) * (L * R) = Q * P := by
  intro L R P Q
  have l : L * P = P ∧ P * L = P := fineRowCorner_absorb_outer C D leftRefines a
  have r : R * Q = Q ∧ Q * R = Q := fineColumnCorner_absorb_outer C D hadamard rightRefines b
  have ql : Commute Q L := fineColumnCorner_commutes_leftOuter G hadamard b (C.outerOfFine D a)
  have pr : Commute P R := fineRowCorner_commutes_rightOuter F a (D.outerOfFine C b)
  calc
    _ = (L * (R * Q) * (P * L)) * R := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [r.1, l.2, ← ql.eq, Matrix.mul_assoc Q L, l.1, Matrix.mul_assoc Q P,
      pr.eq, ← Matrix.mul_assoc Q R, r.2]

end SymPlGH.TwoSorted
