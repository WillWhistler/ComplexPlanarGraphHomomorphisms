module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopy

/-!
# A compressed matrix opened by the slots before the last two is a sum over the pins (Lemma 15.17)

Lemma 15.17 and its proof (the old slot pair at its slots of the regular reference; base
change: the realisation of a lift `X` at the first pair of slots of `K` is `X^1 := F_B(U X)`), Section 13.

For a regular frame matrix opened by the slots before the last two with a matrix diagonal in the points of the last two
slots, the compression to the regular range has at the unit, at the coordinates `(z, y)` of the words, the sum over
the point pairs `t` of the last two slots of the entry of the matrix at `t` times the pin of `t`: the compression of
the frame unit cut to the tuples with `t` at the last two slots (`Fine.pairPinCol`, `Fine.fcol_cmp_pairOpened`). A
compression of this kind commuting with the left multiplications is the sum over the pins of the right multiplication
by the pin beside the block of the matrix at the pin (`Fine.cmp_pairOpened_eq_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k)

/-- **The pin of a point pair of the last two slots**: the compression of the frame unit cut to the tuples with the
point pair at the last two slots. -/
def pairPinCol (t : F.Tup (lastTwo sort)) : Matrix (Fin k) Unit ℂ :=
  R.ιᴴ * Matrix.of fun τ (_ : Unit) => (if cellTup F sort τ = t then (1 : ℂ) else 0) * F.frameUnit sort τ

/-- The block of a matrix at a point pair. -/
def pinBlockAt {Ya Yb : Type} (f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ)
    (t : F.Tup (lastTwo sort)) : Matrix Yb Ya ℂ :=
  Matrix.of fun z y => f (t, z) (t, y)

variable {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

/-- **The compression of a regular matrix opened by the slots before the last two, at the unit**, is the sum over the
point pairs of the last two slots of the entries of the matrix at the pair times the pin. -/
theorem fcol_cmp_pairOpened {Mb : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ} (hpo : PairOpened sort Mb f)
    (hdiag : ∀ t t' z y, t ≠ t' → f (t, z) (t', y) = 0) (rMb : FrameBank.Regular (R := R) Mb) (z : Yb) (y : Ya) :
    fcol R.unitCol (FrameBank.cmp (R := R) Mb) z y = ∑ t, f (t, z) (t, y) • pairPinCol R t := by
  set E : Matrix (F.Tup sort × Ya) Unit ℂ := Matrix.of fun p _ => if p.2 = y then F.frameUnit sort p.1 else 0
  set e : Matrix (Fin k × Ya) Unit ℂ := Matrix.of fun p _ => if p.2 = y then R.unitCol p.1 () else 0
  have h1 : fcol R.unitCol (FrameBank.cmp (R := R) Mb) z y =
      Matrix.of fun x (_ : Unit) => (FrameBank.cmp (R := R) Mb * e) (x, z) () := by
    ext x u
    simp only [fcol, blockAt, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, e, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : (R.ι ⊗ₖ (1 : Matrix Ya Ya ℂ)) * e = ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ)) * E := by
    ext ⟨τ, y'⟩ u
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type,
      e, E, SlotResolution.unitCol, Matrix.mulVec, dotProduct, mul_ite, mul_zero, ite_mul, zero_mul, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    split_ifs
    · simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    · simp
  have h3 : ∀ τ, (Mb * E) (τ, z) () = f (cellTup F sort τ, z) (cellTup F sort τ, y) * F.frameUnit sort τ := by
    intro τ
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, E, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [Finset.sum_eq_single τ]
    · rw [PairOpened.apply F hpo]
      simp
    · intro τ' _ hτ
      rw [PairOpened.apply F hpo]
      split_ifs with hb
      · have hl : cellTup F sort τ ≠ cellTup F sort τ' := fun hl => hτ (tup_eq_of_cellTup F hb hl).symm
        rw [hdiag _ _ _ _ hl, zero_mul]
      · rw [zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h4 : FrameBank.cmp (R := R) Mb * e = R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) * (Mb * E) := by
    have hQ : R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ)) =
        R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, R.iso, Matrix.one_mul, Matrix.one_mul]
    calc FrameBank.cmp (R := R) Mb * e
        = R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) * (Mb * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ))) * E := by
          rw [FrameBank.cmp, Matrix.mul_assoc, Matrix.mul_assoc, h2]
          simp only [Matrix.mul_assoc]
      _ = R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) * (Mb * E) := by
          rw [rMb, ← Matrix.mul_assoc, hQ, Matrix.mul_assoc]
  rw [h1, h4]
  ext x u
  rw [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [h3]
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, pairPinCol, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_eq_single (cellTup F sort τ) (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
  simp only [ite_true, one_mul]
  ring

/-- Right Frobenius multiplication is linear. -/
theorem frobRight_sum_smul {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] (m : Matrix X (X × X) ℂ)
    (c : ι → ℂ) (b : ι → Matrix X Unit ℂ) : frobRight m (∑ i, c i • b i) = ∑ i, c i • frobRight m (b i) := by
  ext a a'
  simp only [frobRight, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The induced map of a matrix whose values at the unit are combinations of pins** is the sum over the pins of the
right multiplication by the image of the pin beside the matrix of the coefficients. -/
theorem indMat_eq_sum_pins {X X' Y Z T : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype T] (m' : Matrix X' (X' × X') ℂ)
    (η : Matrix X Unit ℂ) (K : Matrix X' X ℂ) (f : Matrix (X × Z) (X × Y) ℂ) (p : T → Matrix X Unit ℂ)
    (C : T → Matrix Z Y ℂ) (h : ∀ z y, fcol η f z y = ∑ t, C t z y • p t) :
    indMat m' η K f = ∑ t, frobRight m' (K * p t) ⊗ₖ C t := by
  unfold indMat
  simp only [h, Matrix.mul_sum, Matrix.mul_smul, frobRight_sum_smul]
  ext ⟨a, z⟩ ⟨b, y⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, ite_and, Finset.sum_mul]
  rw [Finset.sum_eq_single y (fun y' _ hy => by simp [Ne.symm hy, hy]) (by simp),
    Finset.sum_eq_single z (fun z' _ hz => by simp [Ne.symm hz, hz]) (by simp)]
  simp only [ite_true]
  exact Finset.sum_congr rfl fun t _ => by ring

end SymPlGH.Evaluation.Odd.Fine
