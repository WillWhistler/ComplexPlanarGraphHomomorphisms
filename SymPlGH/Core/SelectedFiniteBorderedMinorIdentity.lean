module

public import SymPlGH.Core.BorderedMinorPivotIdentity

/-!
# Selected finite bordered-minor identity

The block identity for a nonzero Gaussian prefix is presented here as
determinants of selected `Fin k`, `Fin (k + 1)`, and `Fin (k + 2)` minors
of one rectangular matrix. The selection maps may repeat indices;
the nonzero prefix determinant supplies the invertibility needed for
the identity. These are the map shapes used by source-relative minor
height bounds.
-/

@[expose] public section

namespace SymPlGH.Core

/-- Append one selected index after the `Fin k` prefix. -/
def rationalSelectOne {k : ℕ} {α : Type*}
    (base : Fin k → α) (extra : α) : Fin (k + 1) → α :=
  (Sum.elim base (fun _ : Fin 1 => extra)) ∘ finSumFinEquiv.symm

/-- Append two selected indices after the `Fin k` prefix. -/
def rationalSelectTwo {k : ℕ} {α : Type*}
    (base : Fin k → α) (extra : Fin 2 → α) : Fin (k + 2) → α :=
  (Sum.elim base extra) ∘ finSumFinEquiv.symm

/-- Selecting one extra index after `base` is appending it. -/
theorem rationalSelectOne_eq_append {k : ℕ} {α : Type*}
    (base : Fin k → α) (extra : α) :
    rationalSelectOne base extra =
      Fin.append base (fun _ : Fin 1 => extra) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun r => ?_) i
  · simp [rationalSelectOne]
  · simp [rationalSelectOne]

/-- Selecting two index lists is appending them. -/
theorem rationalSelectTwo_eq_append {k : ℕ} {α : Type*}
    (base : Fin k → α) (extra : Fin 2 → α) :
    rationalSelectTwo base extra = Fin.append base extra := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun r => ?_) i
  · simp [rationalSelectTwo]
  · simp [rationalSelectTwo]

/-- Appending a new pivot and then a target agrees exactly with the
two-border index order. This is the map equality needed to close the
successful-pivot history induction. -/
theorem rationalSelectOne_append {k : ℕ} {α : Type*}
    (base : Fin k → α) (pivot target : α) :
    rationalSelectOne (rationalSelectOne base pivot) target =
      rationalSelectTwo base (fun i : Fin 2 =>
        if i = 0 then pivot else target) := by
  simp only [rationalSelectOne_eq_append,
    rationalSelectTwo_eq_append]
  rw [Fin.append_assoc]
  have htwo : Fin.append (fun _ : Fin 1 => pivot)
      (fun _ : Fin 1 => target) =
      (fun i : Fin 2 => if i = 0 then pivot else target) := by
    funext i
    fin_cases i
    · simpa using Fin.append_left
        (fun _ : Fin 1 => pivot)
        (fun _ : Fin 1 => target) (0 : Fin 1)
    · simpa using Fin.append_right
        (fun _ : Fin 1 => pivot)
        (fun _ : Fin 1 => target) (0 : Fin 1)
  rw [htwo]
  funext i
  simp

/-- The four selected order-`k+1` determinants. -/
def rationalSelectedFiniteBorderedTable {k m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℚ)
    (baseRows : Fin k → Fin m) (baseColumns : Fin k → Fin n)
    (extraRows : Fin 2 → Fin m)
    (extraColumns : Fin 2 → Fin n) :
    Matrix (Fin 2) (Fin 2) ℚ :=
  fun row column =>
    (M.submatrix
      (rationalSelectOne baseRows (extraRows row))
      (rationalSelectOne baseColumns (extraColumns column))).det

/-- The selected order-`k+2` determinant. -/
def rationalSelectedFiniteDoubleMinor {k m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℚ)
    (baseRows : Fin k → Fin m) (baseColumns : Fin k → Fin n)
    (extraRows : Fin 2 → Fin m)
    (extraColumns : Fin 2 → Fin n) : ℚ :=
  (M.submatrix
    (rationalSelectTwo baseRows extraRows)
    (rationalSelectTwo baseColumns extraColumns)).det

variable {k m n : ℕ}

private def A (M : Matrix (Fin m) (Fin n) ℚ)
    (br : Fin k → Fin m) (bc : Fin k → Fin n) :=
  M.submatrix br bc

private def B (M : Matrix (Fin m) (Fin n) ℚ)
    (br : Fin k → Fin m) (ec : Fin 2 → Fin n) :
    Matrix (Fin k) (Fin 2) ℚ :=
  fun i j => M (br i) (ec j)

private def C (M : Matrix (Fin m) (Fin n) ℚ)
    (er : Fin 2 → Fin m) (bc : Fin k → Fin n) :
    Matrix (Fin 2) (Fin k) ℚ :=
  fun i j => M (er i) (bc j)

private def D (M : Matrix (Fin m) (Fin n) ℚ)
    (er : Fin 2 → Fin m) (ec : Fin 2 → Fin n) :
    Matrix (Fin 2) (Fin 2) ℚ :=
  fun i j => M (er i) (ec j)

private theorem border_eq_selectedOne
    (M : Matrix (Fin m) (Fin n) ℚ)
    (br : Fin k → Fin m) (bc : Fin k → Fin n)
    (er : Fin 2 → Fin m) (ec : Fin 2 → Fin n)
    (i j : Fin 2) :
    (rationalBorderedMinor (A M br bc) (B M br ec)
      (C M er bc) (D M er ec) i j).det =
      (M.submatrix (rationalSelectOne br (er i))
        (rationalSelectOne bc (ec j))).det := by
  let rowSum : Fin k ⊕ Fin 1 → Fin m :=
    Sum.elim br (fun _ => er i)
  let colSum : Fin k ⊕ Fin 1 → Fin n :=
    Sum.elim bc (fun _ => ec j)
  let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
  have hblock : rationalBorderedMinor (A M br bc) (B M br ec)
      (C M er bc) (D M er ec) i j =
      M.submatrix rowSum colSum := by
    ext x y
    cases x <;> cases y <;> rfl
  rw [hblock]
  change (M.submatrix rowSum colSum).det =
    ((M.submatrix rowSum colSum).submatrix e.symm e.symm).det
  rw [Matrix.det_submatrix_equiv_self]

private theorem block_eq_selectedTwo
    (M : Matrix (Fin m) (Fin n) ℚ)
    (br : Fin k → Fin m) (bc : Fin k → Fin n)
    (er : Fin 2 → Fin m) (ec : Fin 2 → Fin n) :
    (Matrix.fromBlocks (A M br bc) (B M br ec)
      (C M er bc) (D M er ec)).det =
    (M.submatrix (rationalSelectTwo br er)
        (rationalSelectTwo bc ec)).det := by
  let rowSum : Fin k ⊕ Fin 2 → Fin m := Sum.elim br er
  let colSum : Fin k ⊕ Fin 2 → Fin n := Sum.elim bc ec
  let e : Fin k ⊕ Fin 2 ≃ Fin (k + 2) := finSumFinEquiv
  have hblock : Matrix.fromBlocks (A M br bc) (B M br ec)
      (C M er bc) (D M er ec) =
      M.submatrix rowSum colSum := by
    ext x y
    cases x <;> cases y <;> rfl
  rw [hblock]
  change (M.submatrix rowSum colSum).det =
    ((M.submatrix rowSum colSum).submatrix e.symm e.symm).det
  rw [Matrix.det_submatrix_equiv_self]

/-- Cross identity in the exact selected-minor indexing used for
the source-relative rational bit bound. -/
theorem rationalSelectedFiniteBorderedMinor_cross
    (M : Matrix (Fin m) (Fin n) ℚ)
    (br : Fin k → Fin m) (bc : Fin k → Fin n)
    (er : Fin 2 → Fin m) (ec : Fin 2 → Fin n)
    (hbase : (M.submatrix br bc).det ≠ 0) :
    (M.submatrix (rationalSelectOne br (er 0))
        (rationalSelectOne bc (ec 0))).det *
      (M.submatrix (rationalSelectOne br (er 1))
        (rationalSelectOne bc (ec 1))).det -
      (M.submatrix (rationalSelectOne br (er 1))
        (rationalSelectOne bc (ec 0))).det *
      (M.submatrix (rationalSelectOne br (er 0))
        (rationalSelectOne bc (ec 1))).det =
      (M.submatrix br bc).det *
        (M.submatrix (rationalSelectTwo br er)
          (rationalSelectTwo bc ec)).det := by
  rw [← border_eq_selectedOne M br bc er ec 0 0,
    ← border_eq_selectedOne M br bc er ec 1 1,
    ← border_eq_selectedOne M br bc er ec 1 0,
    ← border_eq_selectedOne M br bc er ec 0 1,
    ← block_eq_selectedTwo M br bc er ec]
  exact rationalBorderedMinor_cross
    (A M br bc) (B M br ec) (C M er bc) (D M er ec)
      hbase

/-- If the base minor is nonzero, the two-by-two determinant of the bordered minor table equals the
    base minor times the double minor. -/
theorem rationalSelectedFiniteBorderedTable_cross
    (M : Matrix (Fin m) (Fin n) ℚ)
    (baseRows : Fin k → Fin m)
    (baseColumns : Fin k → Fin n)
    (extraRows : Fin 2 → Fin m)
    (extraColumns : Fin 2 → Fin n)
    (hbase : (M.submatrix baseRows baseColumns).det ≠ 0) :
    let N := rationalSelectedFiniteBorderedTable M
      baseRows baseColumns extraRows extraColumns
    N 0 0 * N 1 1 - N 1 0 * N 0 1 =
      (M.submatrix baseRows baseColumns).det *
        rationalSelectedFiniteDoubleMinor M
          baseRows baseColumns extraRows extraColumns := by
  exact rationalSelectedFiniteBorderedMinor_cross M
    baseRows baseColumns extraRows extraColumns hbase

end SymPlGH.Core
