module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreSelectorRead
public import SymPlGH.Evaluation.Odd.Record.RefinedPieceChart
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSelectorLeafParts

/-!
# The selector of a slot from the split place action (Lemma 15.17)

See Lemma 15.17.

A place action reindexed along a coordinate equivalence is a place action (`splitPlace`, `splitPlace_laws`); the
selector of the slot read on the split action gives the register multiplication on the comparison reader
(`slot_selector_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
open Matrix SymPlGH.Evaluation.Odd.Codes
open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open scoped Kronecker
namespace SymPlGH.Evaluation.Odd.Record.CentreSelector

variable {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

/-- The place action `p` transported along an equivalence `e : W ≃ Y`. -/
def splitPlace {H : Type} (p : Matrix Y (H × Y) ℂ) (e : W ≃ Y) : Matrix W (H × W) ℂ :=
  p.submatrix e (Equiv.prodCongr (Equiv.refl _) e)

omit [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] in
/-- The slices of the transported place action are the reindexed slices. -/
theorem splitPlace_slice {H : Type} (p : Matrix Y (H × Y) ℂ) (e : W ≃ Y) (b : H) :
    placeSlice (splitPlace p e) b = (placeSlice p b).submatrix e e := rfl

/-- The transported place action of a place action satisfies the place laws. -/
theorem splitPlace_laws {J : FrobCode} {p : Matrix Y (J.H × Y) ℂ} (hp : J.PlaceAction p)
    (e : W ≃ Y) : J.PlaceAction (splitPlace p e) := by
  constructor
  · intro a b
    rw [splitPlace_slice, splitPlace_slice, Matrix.submatrix_mul_equiv, hp.mul]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, splitPlace_slice]
  · have h := congrArg (fun M => M.submatrix e e) hp.unit
    rw [Matrix.submatrix_one_equiv] at h
    refine Eq.trans ?_ h
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, splitPlace_slice]
  · intro b
    rw [splitPlace_slice, Matrix.conjTranspose_submatrix, hp.dagger]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, splitPlace_slice]

omit [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] in
/-- A split reader of a transported place action is the sum of the adjoint slices. -/
theorem split_reader {G H : Type} [Fintype G] [Fintype H]
    (m : Matrix G (G × G) ℂ) (h : H → G → ℂ) (p : Matrix Y (H × Y) ℂ) (e : W ≃ Y) :
    (actionReader m h (fun b => (placeSlice p b)ᴴ)).submatrix
      (Equiv.prodCongr (Equiv.refl G) e) (Equiv.prodCongr (Equiv.refl G) e) =
      actionReader m h (fun b => (placeSlice (splitPlace p e) b)ᴴ) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [actionReader, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, splitPlace_slice, Equiv.prodCongr_apply]
  rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
  {C : F.Coords} {n : ℕ} (R : C.FrameResolution n)
  {s t : σ} (i : Fin (Fintype.card (C.X s))) (j : Fin (Fintype.card (C.X t)))

/-- After the reindexed action reader `D` of the place action `p`, the sum over `z` of the right
    multiplications by the copy images at `j`, tensored with the adjoint `f`-weighted slices of the
    transported place action, acts as the left multiplication by the selector of `i`, `j` and `f`,
    tensored with the identity. -/
theorem slot_selector_split (hP : ∀ l, (F.code l).P = 1)
    (p : Matrix Y ((F.code s).H × Y) ℂ) (hp : (F.code s).PlaceAction p) (e : W ≃ Y)
    (f : Matrix (F.code s).H (F.code t).H ℂ)
    (hc : ∀ l, MatrixPassNatural (F.T s l) (F.T t l) fᴴ) :
    let d := Equiv.prodCongr (Equiv.refl (Fin n)) e
    let D := (actionReader R.toSlotFrame.mul (R.copyImage s i)
        (fun b => (placeSlice p b)ᴴ)).submatrix d d
    let G := leftMulM R.toSlotFrame.mul (g R i j f)
    (∑ z, rightMulM R.toSlotFrame.mul (R.copyImage t j z) ⊗ₖ
        (∑ b, f b z • placeSlice (splitPlace p e) b)ᴴ) * D =
      (G ⊗ₖ (1 : Matrix W W ℂ)) * D := by
  dsimp only
  rw [split_reader, slot_central R i j hP f hc]
  exact slot_selector R i j f (splitPlace p e) (splitPlace_laws hp e)
    (fun z => ∑ b, f b z • placeSlice (splitPlace p e) b) (fun _ => rfl)

end SymPlGH.Evaluation.Odd.Record.CentreSelector
