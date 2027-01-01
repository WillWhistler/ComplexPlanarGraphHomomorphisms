module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCuts
public import SymPlGH.Evaluation.Odd.Record.VerificationClosed
public import SymPlGH.Evaluation.Odd.Record.VerificationNatural
public import SymPlGH.Evaluation.Odd.Record.SelectedTransport

/-!
# A cut that commutes with the tensor rule passes the word

Lemma 13.25 (the tensor rule), Lemma 15.17 (available projections pass
the neutral family).

The converse of `otensor_ocut_right` at the identity: if cutting the second factor of
`id_u ⊗ id_[]` by a central `z` is the cut of the tensor product, then `z` passes the word passage
of `u` (`passes_of_otensor_ocut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- A central element passes a passage when the passage conjugates its right placement to its left
placement. -/
theorem passes_of_conj {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage R.Reg Y L.K)
    (Lz : Matrix R.Reg R.Reg L.K)
    (h : P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ Lz) * P.c = Lz ⊗ₖ (1 : Matrix Y Y L.K)) : Passes Lz P := by
  rw [passes_iff, ← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, P.c_cinv, Matrix.one_mul]

/-- **A cut that commutes with the tensor rule at the identity passes the word.** -/
theorem passes_of_otensor_ocut {z : R.Reg → L.K} (hz : R.IsCentral z) (u : List (Fin R.letters))
    (h : otensor laws (oid laws u) (ocut R z (oid laws [])) =
      ocut R z (otensor laws (oid laws u) (oid laws []))) :
    Passes (R.leftMul z) (wordPassage (R.refPassage laws) u) := by
  apply passes_of_conj (wordPassage (R.refPassage laws) u)
  rw [otensor, otensor, tensorNode, tensorNode, R.leftExtend_submatrix laws, R.leftExtend_submatrix laws,
    ocut_leftExtend laws hz] at h
  have h1 := congrArg (atUnit (R.regAlgebra laws)) h
  rw [atUnit_leftExtend, atUnit_leftExtend] at h1
  have hid : ∀ w : List (Fin R.letters), atUnit (R.regAlgebra laws) (oid laws w) = 1 := by
    intro w; rw [oid_eq_leftExtend, atUnit_leftExtend]
  ext ⟨i, w⟩ ⟨j, w'⟩
  have h2 := congrFun (congrFun h1 (i, (appendEquiv R.letterDim u []).symm (w, ())))
    (j, (appendEquiv R.letterDim u []).symm (w', ()))
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    Equiv.apply_symm_apply, tensorConj, Matrix.of_apply, hid, Matrix.one_mul] at h2
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Prod.map, id, Equiv.apply_symm_apply, Matrix.of_apply] at h2 ⊢
  have hL : ∀ x₂ x₁, atUnit (R.regAlgebra laws) (ocut R z (oid laws [])) (x₂, ()) (x₁, ()) = R.leftMul z x₂ x₁ := by
    intro x₂ x₁
    rw [atUnit_ocut, hid, Matrix.mul_one]
    simp [Matrix.kroneckerMap_apply]
  have hcc : ∀ p q, ∑ x₂, ∑ x₃, (wordPassage (R.refPassage laws) u).cinv p (x₂, x₃) *
      (wordPassage (R.refPassage laws) u).c (x₂, x₃) q = (1 : Matrix _ _ L.K) p q := by
    intro p q
    rw [← (wordPassage (R.refPassage laws) u).cinv_c, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [hL] at h2
  simp only [Equiv.apply_symm_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Prod.mk.injEq, and_true] at h2
  simp only [hcc, Matrix.one_apply, Prod.mk.injEq] at h2
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, mul_assoc, Finset.sum_ite_irrel, Finset.sum_const_zero,
    ite_and] at h2 ⊢
  exact h2

/-- A central element passing the word of one letter passes the letter. -/
theorem passes_letter_of_word {Lz : Matrix R.Reg R.Reg L.K} (b : Fin R.letters)
    (h : Passes Lz (wordPassage (R.refPassage laws) [b])) : Passes Lz (R.refPassage laws b) := by
  intro y v u' z
  have := h (y, ()) v u' (z, ())
  rw [R.refPassage_c_eq laws b]
  simpa using this

/-- A closed bimodule map is the cut of the identity by its central element. -/
theorem closed_eq_ocut {f : R.OMap [] []} (hf : R.OBimod laws f) {x : R.Reg → L.K} (hxc : R.IsCentral x)
    (hx : toReg (atUnit (R.regAlgebra laws) f) = R.leftMul x) : f = ocut R x (oid laws []) := by
  rw [R.eq_leftExtend_atUnit laws hf.1, oid_eq_leftExtend, ocut_leftExtend laws hxc, Matrix.mul_one]
  congr 1
  ext ⟨i, u⟩ ⟨j, v⟩
  cases u; cases v
  have := congrFun (congrFun hx i) j
  simp only [toReg, Matrix.submatrix_apply] at this
  simp [this, Matrix.kroneckerMap_apply]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
