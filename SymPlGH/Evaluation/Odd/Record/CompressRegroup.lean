module

public import SymPlGH.Evaluation.Odd.Record.RealizedActual

/-!
# Members of the opened bank read through an equivalence of the word factors (Section 15; Lemma 13.19)

Section 15 (a supported actual map is the restriction of an actual map to the ranges of actual
orthogonal projections at its two ends), Lemma 13.19 (the right action of the reference on the opening
`K ⊗ Y` is `cᴴ (1 ⊗ R) c` through the passage `c` of the carrier).

Two words whose types correspond by an equivalence `e` carrying the passages of the frame, and the bank members, of the
one to those of the other, have the same opened members up to reading through `e`:

* `oneKron_submatrix_prodCongr`: the identity of the first factor beside a matrix, read through an equivalence of that
  factor;
* `isBimMat_reindex`: **a bimodule matrix read through an equivalence of the carriers carrying the passages is a
  bimodule matrix**;
* `cmp_reindex'`, `regular_reindex'`: compressing and regularity commute with reading through an equivalence of the
  word factors, for any slot resolution;
* `mem_compress_reindex`: **a member of the compression of a bank at one word, read through `e`, is a member at the
  other word**, when the passages and the bank members correspond.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

/-- The identity of the first factor beside a matrix, read through an equivalence of that factor. -/
theorem oneKron_submatrix_prodCongr {m n W W' : Type} [Fintype m] [Fintype n] [DecidableEq W] [DecidableEq W']
    (A : Matrix m n ℂ) (e : W ≃ W') :
    ((1 : Matrix W W ℂ) ⊗ₖ A).submatrix (e.prodCongr (Equiv.refl m)).symm (e.prodCongr (Equiv.refl n)).symm =
      (1 : Matrix W' W' ℂ) ⊗ₖ A := by
  ext ⟨y, i⟩ ⟨x, j⟩
  simp [Matrix.one_apply]

section Bim

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

/-- **A bimodule matrix read through an equivalence of the carriers carrying the passages is a bimodule matrix.** -/
theorem isBimMat_reindex {D₁ D₂ : OpenedCarrierData laws std hV hp} (e : D₂.Y ≃ D₁.Y)
    (hc : D₁.c = D₂.c.submatrix (e.prodCongr (Equiv.refl X)).symm ((Equiv.refl X).prodCongr e).symm)
    {g : Matrix (X × D₂.Y) (X × D₂.Y) ℂ} (hg : OpenedCarrierData.IsBimMat D₂ D₂ g) :
    OpenedCarrierData.IsBimMat D₁ D₁ (Matrix.reindex ((Equiv.refl X).prodCongr e) ((Equiv.refl X).prodCongr e) g) := by
  have hR : ∀ T, openedRight m η D₁.c T =
      (openedRight m η D₂.c T).submatrix ((Equiv.refl X).prodCongr e).symm ((Equiv.refl X).prodCongr e).symm := by
    intro T
    unfold openedRight
    rw [hc, Matrix.conjTranspose_submatrix, ← oneKron_submatrix_prodCongr (frobRight m (T * η)) e,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  refine ⟨fun A hA => ?_, fun T hT => ?_⟩
  · rw [Matrix.reindex_apply, ← kronOne_submatrix_prodCongr A e, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, hg.1 A hA]
  · rw [Matrix.reindex_apply, hR, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hg.2 T hT]

end Bim

section Bank

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ)}

variable {Wu Wv Wu' Wv' : Type} [Fintype Wu] [DecidableEq Wu] [Fintype Wv] [DecidableEq Wv] [Fintype Wu']
  [DecidableEq Wu'] [Fintype Wv'] [DecidableEq Wv']

/-- **Reading the compression of a frame matrix through equivalences of the word factors** is compressing the frame
matrix read through them. -/
theorem cmp_reindex' (ev : Wv ≃ Wv') (eu : Wu ≃ Wu') (M : Matrix (F.Tup sort × Wv) (F.Tup sort × Wu) ℂ) :
    Matrix.reindex ((Equiv.refl (Fin k)).prodCongr ev) ((Equiv.refl (Fin k)).prodCongr eu)
        (FrameBank.cmp (R := R) M) =
      FrameBank.cmp (R := R)
        (Matrix.reindex ((Equiv.refl (F.Tup sort)).prodCongr ev) ((Equiv.refl (F.Tup sort)).prodCongr eu) M) := by
  unfold FrameBank.cmp
  rw [Matrix.reindex_apply, Matrix.reindex_apply,
    ← Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl (F.Tup sort)).prodCongr eu).symm,
    ← Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl (F.Tup sort)).prodCongr ev).symm, kronOne_submatrix_prodCongr,
    kronOne_submatrix_prodCongr]

/-- **Reading a frame matrix through equivalences of the word factors keeps it regular.** -/
theorem regular_reindex' (ev : Wv ≃ Wv') (eu : Wu ≃ Wu') {M : Matrix (F.Tup sort × Wv) (F.Tup sort × Wu) ℂ}
    (hM : FrameBank.Regular (R := R) M) :
    FrameBank.Regular (R := R)
      (Matrix.reindex ((Equiv.refl (F.Tup sort)).prodCongr ev) ((Equiv.refl (F.Tup sort)).prodCongr eu) M) := by
  unfold FrameBank.Regular at hM ⊢
  rw [Matrix.reindex_apply, ← kronOne_submatrix_prodCongr (R.ι * R.ιᴴ) eu,
    ← kronOne_submatrix_prodCongr (R.ι * R.ιᴴ) ev, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hM]

/-- **A member of the compression of a bank at one word, read through an equivalence `e` of the word types, is a member
at the other word**, when `e` carries the compressed passages of the frame and the members of the bank. -/
theorem mem_compress_reindex (B : FrameBank (sort := sort) (Y := Y) P) {u w : Word L} (e : wordTy Y w ≃ wordTy Y u)
    (hc : F.compPass (wordCar P u) sort R.ι =
      (F.compPass (wordCar P w) sort R.ι).submatrix (e.prodCongr (Equiv.refl (Fin k))).symm
        ((Equiv.refl (Fin k)).prodCongr e).symm)
    (hbank : ∀ M ∈ B.mem w w,
      Matrix.reindex ((Equiv.refl (F.Tup sort)).prodCongr e) ((Equiv.refl (F.Tup sort)).prodCongr e) M ∈ B.mem u u)
    {x : Matrix (Fin k × wordTy Y w) (Fin k × wordTy Y w) ℂ} (hx : x ∈ (FrameBank.compress R hV hp P pass B).mem w w) :
    Matrix.reindex ((Equiv.refl (Fin k)).prodCongr e) ((Equiv.refl (Fin k)).prodCongr e) x ∈
      (FrameBank.compress R hV hp P pass B).mem u u := by
  obtain ⟨bx, M, hM, rM, rfl⟩ := hx
  refine ⟨isBimMat_reindex (D₁ := wordData R hV hp P pass u) (D₂ := wordData R hV hp P pass w) e hc bx, _,
    hbank M hM, regular_reindex' e e rM, cmp_reindex' e e M⟩

end Bank

end SymPlGH.Evaluation.Odd.Record
