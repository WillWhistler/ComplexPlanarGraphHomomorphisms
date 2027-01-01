module

public import SymPlGH.Problem.ClassDiamondCoordinates
public import SymPlGH.Problem.DephasedPrimaryTensor
public import SymPlGH.Problem.HadamardTensorFactors

/-!
# Primary Hadamard factors from class diamonds

The row and column diamonds supply joint power-class coordinates.
Coprime exponent reconstruction gives the literal product over the
same field. The two factors inherit the Hadamard identities using the
anchor sections of the dephased table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

private theorem rectRowProportional_pow {F : Type} [Field F] {q r : ℕ}
    (M : Fin q → Fin r → F) {i j : Fin q} (h : RectRowProportional M i j) (e : ℕ) :
    RectRowProportional (fun x y => M x y ^ e) i j := by
  obtain ⟨ratio, nz, row⟩ := h
  exact ⟨ratio ^ e, pow_ne_zero _ nz, fun j => by simp [row j, mul_pow]⟩

/-- A dephased core with both class-diamond factorizations and the
specified powered quotients splits into exact Hadamard factors at
the two coprime periods. -/
theorem classDiamond_primaryTensor
    {F : Type} [Field F] {q t b a m e : ℕ}
    (embed : F →+* ℂ) (H : Matrix (Fin q) (Fin q) F) (hadamard : (H.map embed).IsHadamard)
    (i₀ j₀ : Fin q) (firstRow : ∀ j, H i₀ j = 1) (firstColumn : ∀ i, H i j₀ = 1)
    (period : ∀ i j, H i j ^ (m * 2 ^ a) = 1)
    (coprime : m.Coprime (2 ^ a)) (odd : Odd t) (unitPower : e ≡ 1 [MOD 2 ^ a]) (divides : m ∣ e)
    (rows : ClassDiamondFactorization (t := t) (b := b) (fun i j => embed (H i j)) (2 ^ a))
    (cols : ClassDiamondFactorization (t := t) (b := b) (fun i j => embed (H j i)) (2 ^ a))
    (rowPeriod : ∀ r i w, rows.outer r i w ^ ((2 ^ a : ℕ) * m) = 1)
    (colPeriod : ∀ r i w, cols.outer r i w ^ ((2 ^ a : ℕ) * m) = 1)
    (rowBlowup : HadamardBlowup (fun i j => embed (H i j) ^ e))
    (colBlowup : HadamardBlowup (fun i j => embed (H j i) ^ e))
    (rowCount : Nat.card (Quotient (rectRowSetoid (fun i j => H i j ^ (2 ^ a : ℕ)))) = t)
    (colCount : Nat.card (Quotient (rectColumnSetoid (fun i j => H i j ^ (2 ^ a : ℕ)))) = t) :
    ∃ (row col : Fin q ≃ Fin t × Fin b) (A : Matrix (Fin t) (Fin t) F)
      (C : Matrix (Fin b) (Fin b) F),
      (∀ i j, H i j = A (row i).1 (col j).1 * C (row i).2 (col j).2) ∧
      (∀ i j, A i j ^ m = 1) ∧ (∀ i j, C i j ^ (2 ^ a : ℕ) = 1) ∧
      (A.map embed).IsHadamard ∧ (C.map embed).IsHadamard ∧
      (∀ j, A (row i₀).1 j = 1) ∧ (∀ i, A i (col j₀).1 = 1) ∧
      (∀ j, C (row i₀).2 j = 1) ∧ (∀ i, C i (col j₀).2 = 1) := by
  obtain ⟨row, rowOdd, rowTwo⟩ := rows.exists_jointRowCoordinates embed H odd unitPower divides
    rowPeriod rowBlowup rowCount
  obtain ⟨col, colOdd, colTwo⟩ := cols.exists_jointColumnCoordinates embed H odd unitPower divides
    colPeriod colBlowup colCount
  let first := Nat.chineseRemainder coprime 1 0
  have kills : 2 ^ a ∣ first.val := Nat.modEq_zero_iff_dvd.mp first.property.2
  have reconstruct : first.val + e ≡ 1 [MOD m * 2 ^ a] :=
    (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp ⟨
      by simpa using first.property.1.add (Nat.modEq_zero_iff_dvd.mpr divides),
      by simpa using first.property.2.add unitPower⟩
  have rowAtFirst (i j : Fin q) (same : (row i).1 = (row j).1) :
      RectRowProportional (fun x y => H x y ^ first.val) i j := by
    obtain ⟨k, hk⟩ := kills
    simpa only [hk, pow_mul] using rectRowProportional_pow
      (fun x y => H x y ^ (2 ^ a : ℕ)) ((rowOdd i j).mp same) k
  have colAtFirst (i j : Fin q) (same : (col i).1 = (col j).1) :
      RectColumnProportional (fun x y => H x y ^ first.val) i j := by
    obtain ⟨k, hk⟩ := kills
    rw [hk]
    unfold RectColumnProportional
    simpa only [pow_mul] using rectRowProportional_pow
      (fun y x => H x y ^ (2 ^ a : ℕ)) ((colOdd i j).mp same) k
  obtain ⟨A, C, table, Aperiod, Cperiod, Arow, Acol, Crow, Ccol⟩ :=
    dephasedCore_tensor_of_powerClasses H i₀ j₀ firstRow firstColumn row col m (2 ^ a) first.val e
      period kills divides reconstruct rowAtFirst colAtFirst
      (fun i j => (rowTwo i j).mp) (fun i j => (colTwo i j).mp)
  have both := hadamardFactors_of_exactTensor embed H hadamard A C row col i₀ j₀
    (Arow _) (Crow _) table
  exact ⟨row, col, A, C, table, Aperiod, Cperiod, both.1, both.2, Arow, Acol, Crow, Ccol⟩

end SymPlGH.TwoSorted
