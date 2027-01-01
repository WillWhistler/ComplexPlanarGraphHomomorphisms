module

public import SymPlGH.Paper.ProcedureForward

/-!
# Carrying a bipartite normal form forward to the purification and to the
block without magnitudes

Let `A` be a rectangular block (no zero entry) with a bipartite normal form and
`B` a purification of `A`.

* **Forward to the purification** (`BipartiteNormalForm.forwardForm`): `B` has
  a bipartite normal form with the colours of the rows and of the columns, the
  bit vectors, indices, twin numbers and Hadamard factor of the form of `A`,
  with positive rational magnitudes on both sides, and with phases that differ
  from those of `A` by roots of unity depending on the magnitude of the twin
  only (`forwardForm_rowPhase`, `fwdRowRoot_eq_of_rowMagnitude_eq`,
  `forwardForm_rowMagnitude` and their column versions). The transfer `σ` of
  the scalar, couplings and magnitudes gives roots of unity times positive
  rationals; on each side the roots of unity, the same for equal magnitudes,
  are moved into the phases of that side.
* **Forward to the block without magnitudes**
  (`BipartiteNormalForm.unitForm`): for any bipartite normal form, the block
  with the magnitudes of its row and column colours divided out,
  `A(x, y)/(ρ_x ρ'_y)`, has a bipartite normal form with the same data and
  every magnitude equal to one.

Both steps are the nonbipartite ones of `ProcedureForward` done on each side.
The one-sided statements are stated here for a single family of phases and
magnitudes (`laws_purified`, `laws_unit`), so that the two sides are two
instances of them.
-/

@[expose] public section

noncomputable section

/-! ### Bipartite forms -/

namespace SymPlGH.Paper.BipartiteNormalForm

open SymPlGH.Paper.Choices SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Procedure
open scoped BigOperators

variable {l r : ℕ} {A B : Fin l → Fin r → ℂ}

section Forward

variable (F : SymPlGH.Paper.BipartiteNormalForm A) (hA : ∀ x y, A x y ≠ 0)
  (hB : ∀ x y, B x y ≠ 0)
  (hpur : ∀ x y, ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 < c ∧ B x y = φ * c)
  (hR : SameRelations A B)

include hpur in
/-- The row magnitudes transferred to the purification are roots of unity times
positive rationals. -/
theorem fwdRow_purified (k : Fin F.rowTwins) : ∃ (τ : ℂ) (c : ℚ), IsOfFinOrder τ ∧ 0 < c ∧
    (F.transferForm hA hB hR).rowMagnitude k = τ * c :=
  InGroup.purified hpur (transfer_inGroup hA hB hR (F.purRowMagnitude_inGroup hA k))

include hpur in
/-- The column magnitudes transferred to the purification are roots of unity
times positive rationals. -/
theorem fwdCol_purified (k : Fin F.colTwins) : ∃ (τ : ℂ) (c : ℚ), IsOfFinOrder τ ∧ 0 < c ∧
    (F.transferForm hA hB hR).colMagnitude k = τ * c :=
  InGroup.purified hpur (transfer_inGroup hA hB hR (F.purColMagnitude_inGroup hA k))

/-- The root of unity of a transferred row magnitude. -/
def fwdRowRoot (k : Fin F.rowTwins) : ℂ := purRoot (F.fwdRow_purified hA hB hpur hR) k

/-- The positive rational row magnitude. -/
def fwdRowMag (k : Fin F.rowTwins) : ℚ := purRat (F.fwdRow_purified hA hB hpur hR) k

/-- The root of unity of a transferred column magnitude. -/
def fwdColRoot (k : Fin F.colTwins) : ℂ := purRoot (F.fwdCol_purified hA hB hpur hR) k

/-- The positive rational column magnitude. -/
def fwdColMag (k : Fin F.colTwins) : ℚ := purRat (F.fwdCol_purified hA hB hpur hR) k

/-- **The bipartite normal form carried forward to the purification**: positive
rational magnitudes on both sides, the phases of each side multiplied by the
roots of unity of its magnitudes. -/
def forwardForm : SymPlGH.Paper.BipartiteNormalForm B where
  bits := F.bits
  order := F.order
  rowTwins := F.rowTwins
  colTwins := F.colTwins
  order_pos := F.order_pos
  rowTwins_pos := F.rowTwins_pos
  colTwins_pos := F.colTwins_pos
  rowColour := F.rowColour
  colColour := F.colColour
  scale := Procedure.transfer A B F.purScale
  scale_ne_zero := (F.transferForm hA hB hR).scale_ne_zero
  coupling j := Procedure.transfer A B (F.coupling j)
  coupling_ne_zero := (F.transferForm hA hB hR).coupling_ne_zero
  coupling_pow_four_ne_one := (F.transferForm hA hB hR).coupling_pow_four_ne_one
  hadamard := F.hadamard
  hadamard_isRootHadamard := F.hadamard_isRootHadamard
  rowMagnitude k := F.fwdRowMag hA hB hpur hR k
  colMagnitude k := F.fwdColMag hA hB hpur hR k
  rowMagnitude_reduced := magnitudesReduced_ratCast (purRat_pos (F.fwdRow_purified hA hB hpur hR))
  colMagnitude_reduced := magnitudesReduced_ratCast (purRat_pos (F.fwdCol_purified hA hB hpur hR))
  rowPhase s a k := F.fwdRowRoot hA hB hpur hR k * F.rowPhase s a k
  colPhase s a k := F.fwdColRoot hA hB hpur hR k * F.colPhase s a k
  rowPhase_root s a k := (purRoot_torsion _ k).mul (F.rowPhase_root s a k)
  colPhase_root s a k := (purRoot_torsion _ k).mul (F.colPhase_root s a k)
  entry s a k s' a' k' := by
    have hent := (F.transferForm hA hB hR).entry s a k s' a' k'
    change B (F.rowColour.symm (s, a, k)) (F.colColour.symm (s', a', k')) =
      Procedure.transfer A B F.purScale * gridFactor
        (fun j => Procedure.transfer A B (F.coupling j)) s s' *
        F.hadamard a a' * (F.transferForm hA hB hR).rowMagnitude k *
          (F.transferForm hA hB hR).colMagnitude k' * F.rowPhase s a k * F.colPhase s' a' k' at hent
    rw [hent, purRoot_mul_purRat (F.fwdRow_purified hA hB hpur hR) k,
      purRoot_mul_purRat (F.fwdCol_purified hA hB hpur hR) k']
    simp only [fwdRowRoot, fwdRowMag, fwdColRoot, fwdColMag]
    ring
  rowProfileLaw := (laws_purified _ F.rowPhase (F.transferForm hA hB hR).rowMagnitude_reduced
    (F.transferForm hA hB hR).rowProfileLaw (F.transferForm hA hB hR).rowSignLaw).1
  rowSignLaw := (laws_purified _ F.rowPhase (F.transferForm hA hB hR).rowMagnitude_reduced
    (F.transferForm hA hB hR).rowProfileLaw (F.transferForm hA hB hR).rowSignLaw).2
  colProfileLaw := (laws_purified _ F.colPhase (F.transferForm hA hB hR).colMagnitude_reduced
    (F.transferForm hA hB hR).colProfileLaw (F.transferForm hA hB hR).colSignLaw).1
  colSignLaw := (laws_purified _ F.colPhase (F.transferForm hA hB hR).colMagnitude_reduced
    (F.transferForm hA hB hR).colProfileLaw (F.transferForm hA hB hR).colSignLaw).2

/-- The row phases of the form carried forward are those of `F` times a root of
unity of the twin. -/
theorem forwardForm_rowPhase (s a k) :
    (F.forwardForm hA hB hpur hR).rowPhase s a k = F.fwdRowRoot hA hB hpur hR k *
      F.rowPhase s a k :=
  rfl

/-- The column phases of the form carried forward are those of `F` times a root
of unity of the twin. -/
theorem forwardForm_colPhase (s a k) :
    (F.forwardForm hA hB hpur hR).colPhase s a k = F.fwdColRoot hA hB hpur hR k *
      F.colPhase s a k :=
  rfl

theorem fwdRowRoot_torsion (k : Fin F.rowTwins) : IsOfFinOrder (F.fwdRowRoot hA hB hpur hR k) :=
  purRoot_torsion _ k

theorem fwdColRoot_torsion (k : Fin F.colTwins) : IsOfFinOrder (F.fwdColRoot hA hB hpur hR k) :=
  purRoot_torsion _ k

/-- The root of unity of a row twin depends on its magnitude only. -/
theorem fwdRowRoot_eq_of_rowMagnitude_eq {k k' : Fin F.rowTwins}
    (e : F.rowMagnitude k = F.rowMagnitude k') :
    F.fwdRowRoot hA hB hpur hR k = F.fwdRowRoot hA hB hpur hR k' :=
  purRoot_eq_of_eq _ (F.transferForm hA hB hR).rowMagnitude_reduced
    ((F.purRowTransfer_pattern hA hB hR k k').mpr e)

/-- The root of unity of a column twin depends on its magnitude only. -/
theorem fwdColRoot_eq_of_colMagnitude_eq {k k' : Fin F.colTwins}
    (e : F.colMagnitude k = F.colMagnitude k') :
    F.fwdColRoot hA hB hpur hR k = F.fwdColRoot hA hB hpur hR k' :=
  purRoot_eq_of_eq _ (F.transferForm hA hB hR).colMagnitude_reduced
    ((F.purColTransfer_pattern hA hB hR k k').mpr e)

/-- The row magnitudes of the form carried forward are positive rationals. -/
theorem forwardForm_rowMagnitude (k : Fin F.rowTwins) :
    0 < F.fwdRowMag hA hB hpur hR k ∧
      (F.forwardForm hA hB hpur hR).rowMagnitude k = F.fwdRowMag hA hB hpur hR k :=
  ⟨purRat_pos _ k, rfl⟩

/-- The column magnitudes of the form carried forward are positive rationals. -/
theorem forwardForm_colMagnitude (k : Fin F.colTwins) :
    0 < F.fwdColMag hA hB hpur hR k ∧
      (F.forwardForm hA hB hpur hR).colMagnitude k = F.fwdColMag hA hB hpur hR k :=
  ⟨purRat_pos _ k, rfl⟩

end Forward

/-- **The block without magnitudes**: `A(x, y)/(ρ_x ρ'_y)` with `ρ_x` the
magnitude of the row colour `x` and `ρ'_y` that of the column colour `y`. -/
def unitTable (F : SymPlGH.Paper.BipartiteNormalForm A) : Fin l → Fin r → ℂ := fun x y =>
  A x y / (colourMag F.rowColour F.rowMagnitude x * colourMag F.colColour F.colMagnitude y)

/-- **A bipartite normal form carried forward to the block without
magnitudes**: the same data, every magnitude one on both sides. -/
def unitForm (F : SymPlGH.Paper.BipartiteNormalForm A) :
    SymPlGH.Paper.BipartiteNormalForm F.unitTable where
  bits := F.bits
  order := F.order
  rowTwins := F.rowTwins
  colTwins := F.colTwins
  order_pos := F.order_pos
  rowTwins_pos := F.rowTwins_pos
  colTwins_pos := F.colTwins_pos
  rowColour := F.rowColour
  colColour := F.colColour
  scale := F.scale
  scale_ne_zero := F.scale_ne_zero
  coupling := F.coupling
  coupling_ne_zero := F.coupling_ne_zero
  coupling_pow_four_ne_one := F.coupling_pow_four_ne_one
  hadamard := F.hadamard
  hadamard_isRootHadamard := F.hadamard_isRootHadamard
  rowMagnitude _ := 1
  colMagnitude _ := 1
  rowMagnitude_reduced := ⟨fun _ => one_ne_zero, fun _ _ _ => rfl⟩
  colMagnitude_reduced := ⟨fun _ => one_ne_zero, fun _ _ _ => rfl⟩
  rowPhase := F.rowPhase
  colPhase := F.colPhase
  rowPhase_root := F.rowPhase_root
  colPhase_root := F.colPhase_root
  entry s a k s' a' k' := by
    unfold unitTable
    rw [F.entry]
    simp only [colourMag, Equiv.apply_symm_apply]
    have h1 := F.rowMagnitude_reduced.1 k
    have h2 := F.colMagnitude_reduced.1 k'
    field_simp
  rowProfileLaw := (laws_unit _ _ F.rowProfileLaw F.rowSignLaw).1
  rowSignLaw := (laws_unit _ _ F.rowProfileLaw F.rowSignLaw).2
  colProfileLaw := (laws_unit _ _ F.colProfileLaw F.colSignLaw).1
  colSignLaw := (laws_unit _ _ F.colProfileLaw F.colSignLaw).2

/-- **Carrying a bipartite normal form forward**: the purification of a
rectangular block in bipartite normal form has a bipartite normal form with
positive rational magnitudes and the same colours, bit vectors, indices, twin
numbers and Hadamard factor, and the purification with these magnitudes
divided out has one with every magnitude one. -/
theorem hasBipartiteNormalForm_forward (F : SymPlGH.Paper.BipartiteNormalForm A)
    (hA : ∀ x y, A x y ≠ 0) (hP : IsPurification A B) :
    HasBipartiteNormalForm B ∧
      HasBipartiteNormalForm (F.forwardForm hA hP.1 hP.2.1 hP.2.2).unitTable :=
  ⟨⟨F.forwardForm hA hP.1 hP.2.1 hP.2.2⟩, ⟨(F.forwardForm hA hP.1 hP.2.1 hP.2.2).unitForm⟩⟩

end SymPlGH.Paper.BipartiteNormalForm
