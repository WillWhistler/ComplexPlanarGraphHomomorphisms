module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootReal
public import SymPlGH.Evaluation.Odd.Fine.OpenedFrameActual
public import SymPlGH.Evaluation.Odd.Record.CompressionScalars

/-!
# Realized maps between opened words are the actual maps up to scale (Lemma 15.16 and Section 13)

Lemma 13.19 (the opened carriers `F(Y) = K ⊗ Y`; the actual maps of the palette at one physical
boundary), Section 15 (an opened map is actual when it is the compression of a member natural for the
passages).

The record realizes maps of the regular coordinates of shapes by members of the frame placed on a palette
(`SlotPlacementData.Realized`); the opened words of a frame bank carry the actual class of the compressions of its
members (`Fine.frameAct`). The two meet at the opened words of letters:

* `realized_eq_cmp`, `realized_regular`: **a realized map between opened words is the compression
  `(ιᴴ ⊗ 1) M (ι ⊗ 1)` of its member `M`**, which commutes with the regular projection;
* `PlacementMatch`: **a placement of the record matched with a frame bank**: the letters of the record read as letters
  of the words (`lettersWord`, `lettersEquiv`), the members of the record between opened words of letters being, up to
  a nonzero factor, exactly the members of the bank on the matching words;
* `PlacementMatch.actual_of_realized`: **a realized map between opened words is actual up to scale**: a map of word
  readings whose transport to the openings is a realized bimodule matrix is zero, or a nonzero multiple of it is
  actual;
* `PlacementMatch.realized_of_actual`: **an actual map between opened words is realized**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Chains SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {D : RecordDatum L} {Lt : Type} {Y : Lt → Type} [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)]

/-- **The word of a list of letters of the record** at a letter map: the letters in order, ending in the empty word. -/
def lettersWord (ℓ : Fin D.letters → Lt) : List (Fin D.letters) → Word Lt
  | [] => .empty
  | a :: w => .tensor (.letter (ℓ a)) (lettersWord ℓ w)

/-- **The coordinates of a word of the record are those of its word of letters.** -/
def lettersEquiv (ℓ : Fin D.letters → Lt) (e : ∀ a, Fin (D.letterDim a) ≃ Y (ℓ a)) :
    ∀ u : List (Fin D.letters), WordIdx D.letterDim u ≃ Fine.wordTy Y (lettersWord ℓ u)
  | [] => Equiv.refl Unit
  | a :: w => (e a).prodCongr (lettersEquiv ℓ e w)

/-- A matrix beside the identity, read through an equivalence of the identity factor. -/
theorem kronOne_submatrix_prodCongr {m n W W' : Type} [Fintype m] [Fintype n] [DecidableEq W] [DecidableEq W']
    (A : Matrix m n ℂ) (e : W ≃ W') :
    (A ⊗ₖ (1 : Matrix W W ℂ)).submatrix ((Equiv.refl m).prodCongr e).symm ((Equiv.refl n).prodCongr e).symm =
      A ⊗ₖ (1 : Matrix W' W' ℂ) := by
  ext ⟨i, y⟩ ⟨j, x⟩
  simp [Matrix.one_apply]

variable {F : CodeFamily D.sorts} {n : ℕ} {sort : Fin (n + 2) → D.sorts} (R : F.SlotResolution sort D.rdim)

section Compression

variable {Wu Wv Wu' Wv' : Type} [Fintype Wu] [DecidableEq Wu] [Fintype Wv] [DecidableEq Wv] [Fintype Wu']
  [DecidableEq Wu'] [Fintype Wv'] [DecidableEq Wv']

/-- **Reading the compression of a frame matrix through equivalences of the word factors** is compressing the frame
matrix read through them. -/
theorem reindex_cmp (ev : Wv ≃ Wv') (eu : Wu ≃ Wu') (M : Matrix (F.Tup sort × Wv) (F.Tup sort × Wu) ℂ) :
    Matrix.reindex ((Equiv.refl D.Reg).prodCongr ev) ((Equiv.refl D.Reg).prodCongr eu)
        (Fine.FrameBank.cmp (R := R) M) =
      Fine.FrameBank.cmp (R := R)
        (Matrix.reindex ((Equiv.refl (F.Tup sort)).prodCongr ev) ((Equiv.refl (F.Tup sort)).prodCongr eu) M) := by
  unfold Fine.FrameBank.cmp
  rw [Matrix.reindex_apply, Matrix.reindex_apply,
    ← Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl (F.Tup sort)).prodCongr eu).symm,
    ← Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl (F.Tup sort)).prodCongr ev).symm, kronOne_submatrix_prodCongr,
    kronOne_submatrix_prodCongr]

/-- **Reading a frame matrix through equivalences of the word factors keeps it regular.** -/
theorem regular_reindex (ev : Wv ≃ Wv') (eu : Wu ≃ Wu') {M : Matrix (F.Tup sort × Wv) (F.Tup sort × Wu) ℂ}
    (hM : Fine.FrameBank.Regular (R := R) M) :
    Fine.FrameBank.Regular (R := R)
      (Matrix.reindex ((Equiv.refl (F.Tup sort)).prodCongr ev) ((Equiv.refl (F.Tup sort)).prodCongr eu) M) := by
  unfold Fine.FrameBank.Regular at hM ⊢
  rw [Matrix.reindex_apply, ← kronOne_submatrix_prodCongr (R.ι * R.ιᴴ) eu,
    ← kronOne_submatrix_prodCongr (R.ι * R.ιᴴ) ev, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hM]

end Compression

/-- The range projection of an opened word: the regular projection beside the identity. -/
theorem projR_prod_ref_word (w : List (Fin D.letters)) :
    projR sort R (.prod .ref (.word w)) =
      (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) := by
  change (R.ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ))ᴴ *
    (R.ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ)) = _
  rw [conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]

/-- **A realized map between opened words is the compression of its member**: `T = (ιᴴ ⊗ 1) M (ι ⊗ 1)` when the opening
intertwines `M` with `T`. -/
theorem realized_eq_cmp {u v : List (Fin D.letters)}
    {T : Matrix (D.Reg × WordIdx D.letterDim v) (D.Reg × WordIdx D.letterDim u) ℂ}
    {M : Matrix (F.Tup sort × WordIdx D.letterDim v) (F.Tup sort × WordIdx D.letterDim u) ℂ}
    (fM : openR sort R (.prod .ref (.word v)) * M = T * openR sort R (.prod .ref (.word u))) :
    T = Fine.FrameBank.cmp (R := R) M := by
  have co := openR_coiso sort R (.prod .ref (.word u))
  change (R.ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ)) *
      (R.ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ))ᴴ = 1 at co
  change (R.ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim v) ℂ)) * M =
    T * (R.ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ)) at fM
  rw [conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one] at co
  unfold Fine.FrameBank.cmp
  rw [fM, Matrix.mul_assoc, co, Matrix.mul_one]

/-- **The member of a realized map between opened words commutes with the regular projection.** -/
theorem realized_regular {u v : List (Fin D.letters)}
    {M : Matrix (F.Tup sort × WordIdx D.letterDim v) (F.Tup sort × WordIdx D.letterDim u) ℂ}
    (cM : projR sort R (.prod .ref (.word v)) * M = M * projR sort R (.prod .ref (.word u))) :
    Fine.FrameBank.Regular (R := R) M := by
  rw [projR_prod_ref_word R v, projR_prod_ref_word R u] at cM
  exact cM.symm

section Scalars

open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure

variable {X : Type} [Fintype X] [DecidableEq X] {m₀ : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m₀ η 1} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m₀ a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m₀ laws) V} {hp : V * Vᴴ ∈ regularAlg m₀ laws}
  {D₁ D₂ : OpenedCarrierData laws std hV hp} {g : Matrix (X × D₂.Y) (X × D₁.Y) ℂ}

private theorem isBimMat_smul' (hg : OpenedCarrierData.IsBimMat D₁ D₂ g) (c : ℂ) :
    OpenedCarrierData.IsBimMat D₁ D₂ (c • g) :=
  isBimMat_smul hg c

private theorem cmpHom_smul' (hg : OpenedCarrierData.IsBimMat D₁ D₂ g) (c : ℂ) :
    OpenedCarrierData.cmpHom (c • g) (isBimMat_smul' hg c) = c • OpenedCarrierData.cmpHom g hg :=
  cmpHom_smul hg c

private theorem cmpHom_eq_zero (hg : OpenedCarrierData.IsBimMat D₁ D₂ g) (h : g = 0) :
    OpenedCarrierData.cmpHom g hg = 0 := by
  subst h
  apply BimCat.mat_injective
  rw [OpenedCarrierData.mat_cmpHom, Matrix.mul_zero, Matrix.zero_mul, BimCat.mat_zero]
  rfl

end Scalars

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} (S : SlotPlacementData D F (Rp := Rp))
  {P : ∀ a, F.Carrier (Y a)}

/-- **A placement of the record matched with a frame bank**: the letters of the record read as letters of the words,
with their coordinates, such that the members of the record between opened words of letters are, up to a nonzero
factor, exactly the members of the bank on the matching words. -/
structure PlacementMatch (B : Fine.FrameBank (sort := sort) (Y := Y) P) where
  /-- The letter of the words at each letter of the record. -/
  letter : Fin D.letters → Lt
  /-- The coordinates of each letter of the record as those of its letter. -/
  coord : ∀ a, Fin (D.letterDim a) ≃ Y (letter a)
  /-- The members between opened words of letters are the nonzero multiples of the members of the bank. -/
  mem_iff : ∀ (u v : List (Fin D.letters))
    (M : Matrix (PIdx F sort (.prod .ref (.word v))) (PIdx F sort (.prod .ref (.word u))) ℂ),
    S.ShapeMem sort (.prod .ref (.word u)) (.prod .ref (.word v)) M ↔
      M = 0 ∨ ∃ c : ℂ, c ≠ 0 ∧
        Matrix.reindex ((Equiv.refl (F.Tup sort)).prodCongr (lettersEquiv letter coord v))
          ((Equiv.refl (F.Tup sort)).prodCongr (lettersEquiv letter coord u)) (c • M) ∈
            B.mem (lettersWord letter u) (lettersWord letter v)

namespace PlacementMatch

variable {S} {B : Fine.FrameBank (sort := sort) (Y := Y) P} (m : PlacementMatch S B)

/-- The word of letters of a word of the record. -/
abbrev word (u : List (Fin D.letters)) : Word Lt := lettersWord m.letter u

/-- A map of the regular coordinates of opened words of the record, read on the words of letters. -/
abbrev reindex (u v : List (Fin D.letters))
    (T : Matrix (D.Reg × WordIdx D.letterDim v) (D.Reg × WordIdx D.letterDim u) ℂ) :
    Matrix (Fin D.rdim × Fine.wordTy Y (m.word v)) (Fin D.rdim × Fine.wordTy Y (m.word u)) ℂ :=
  Matrix.reindex ((Equiv.refl D.Reg).prodCongr (lettersEquiv m.letter m.coord v))
    ((Equiv.refl D.Reg).prodCongr (lettersEquiv m.letter m.coord u)) T

variable {r : ℕ} {V : Matrix (Fin D.rdim) (Fin r) ℂ} (hV : Fine.CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ w : Word Lt, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ))

/-- **A realized map between opened words is actual up to scale** (Lemma 15.16): a map of word readings whose transport
to the openings of the word carriers is a realized bimodule matrix is zero, or a nonzero multiple of it is actual. -/
theorem actual_of_realized {u v : List (Fin D.letters)}
    {T : Matrix (D.Reg × WordIdx D.letterDim v) (D.Reg × WordIdx D.letterDim u) ℂ}
    (hT : S.Realized sort R (.prod .ref (.word u)) (.prod .ref (.word v)) T)
    (hb : Fine.OpenedCarrierData.IsBimMat (Fine.wordData R hV hp P pass (m.word u))
      (Fine.wordData R hV hp P pass (m.word v)) (m.reindex u v T))
    (f : @Quiver.Hom (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ (m.word u) (m.word v))
    (hf : Fine.wordTransport R hV hp P pass f.hom = Fine.OpenedCarrierData.cmpHom _ hb) :
    f = 0 ∨ ∃ c : ℂ, c ≠ 0 ∧ c • f ∈ (Fine.frameAct R hV hp P pass B).actual := by
  obtain ⟨M, hM, fM, cM⟩ := hT
  have eT := realized_eq_cmp R fM
  have rM := realized_regular R cM
  rcases (m.mem_iff u v M).mp hM with rfl | ⟨c, hc, hmem⟩
  · left
    have h0 : m.reindex u v T = 0 := by
      rw [eT]
      exact Matrix.ext fun _ _ => by simp [Fine.FrameBank.cmp]
    rw [cmpHom_eq_zero hb h0] at hf
    have hf0 : f.hom = 0 := by
      have e := congrArg (fun t => (Fine.wordIso R hV hp P pass (m.word u)).hom ≫ t ≫
        (Fine.wordIso R hV hp P pass (m.word v)).inv) hf
      simpa [Fine.wordTransport] using e
    ext
    rw [hf0, ReadWords.zero_hom]
  · right
    refine ⟨c, hc, c • m.reindex u v T, ⟨isBimMat_smul' hb c, _, hmem, ?_, ?_⟩, ?_⟩
    · refine regular_reindex R _ _ ?_
      unfold Fine.FrameBank.Regular at rM ⊢
      rw [Matrix.smul_mul, Matrix.mul_smul, rM]
    · rw [← reindex_cmp R, eT]
      unfold Fine.FrameBank.cmp
      rw [Matrix.mul_smul, Matrix.smul_mul]
      rfl
    · change Fine.wordTransport R hV hp P pass (c • f.hom) = _
      have e : Fine.wordTransport R hV hp P pass (c • f.hom) = c • Fine.wordTransport R hV hp P pass f.hom := by
        unfold Fine.wordTransport
        rw [Linear.smul_comp, Linear.comp_smul]
      rw [e, hf]
      exact (cmpHom_smul' hb c).symm

/-- **An actual map between opened words is realized** (Lemma 15.16): its transport to the openings of the word
carriers is the compression of a realized map. -/
theorem realized_of_actual {u v : List (Fin D.letters)}
    {f : @Quiver.Hom (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ (m.word u) (m.word v)}
    (hf : f ∈ (Fine.frameAct R hV hp P pass B).actual) :
    ∃ (T : Matrix (D.Reg × WordIdx D.letterDim v) (D.Reg × WordIdx D.letterDim u) ℂ)
      (hb : Fine.OpenedCarrierData.IsBimMat (Fine.wordData R hV hp P pass (m.word u))
        (Fine.wordData R hV hp P pass (m.word v)) (m.reindex u v T)),
      S.Realized sort R (.prod .ref (.word u)) (.prod .ref (.word v)) T ∧
        Fine.wordTransport R hV hp P pass f.hom = Fine.OpenedCarrierData.cmpHom _ hb := by
  obtain ⟨g, ⟨hgb, M', hM', rM', rfl⟩, ef⟩ := hf
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix (F.Tup sort × WordIdx D.letterDim v) (F.Tup sort × WordIdx D.letterDim u) ℂ,
      M = Matrix.reindex ((Equiv.refl (F.Tup sort)).prodCongr (lettersEquiv m.letter m.coord v).symm)
        ((Equiv.refl (F.Tup sort)).prodCongr (lettersEquiv m.letter m.coord u).symm) M' := ⟨_, rfl⟩
  have hM'M : Matrix.reindex ((Equiv.refl (F.Tup sort)).prodCongr (lettersEquiv m.letter m.coord v))
      ((Equiv.refl (F.Tup sort)).prodCongr (lettersEquiv m.letter m.coord u)) M = M' := by
    rw [hMdef]
    ext ⟨t, y⟩ ⟨t', x⟩
    simp
  have rM : Fine.FrameBank.Regular (R := R) M := by
    rw [hMdef]
    exact regular_reindex R _ _ rM'
  have hT' : m.reindex u v (Fine.FrameBank.cmp (R := R) M) = Fine.FrameBank.cmp (R := R) M' := by
    change Matrix.reindex _ _ (Fine.FrameBank.cmp (R := R) M) = _
    rw [reindex_cmp R, hM'M]
  have hb : Fine.OpenedCarrierData.IsBimMat (Fine.wordData R hV hp P pass (m.word u))
      (Fine.wordData R hV hp P pass (m.word v)) (m.reindex u v (Fine.FrameBank.cmp (R := R) M)) := by
    rw [hT']
    exact hgb
  refine ⟨Fine.FrameBank.cmp (R := R) M, hb, ⟨M, (m.mem_iff u v M).mpr (Or.inr ⟨1, one_ne_zero, ?_⟩), ?_, ?_⟩,
    ef.trans (Fine.OpenedCarrierData.cmpHom_congr hT'.symm _ _)⟩
  · rw [one_smul, hM'M]
    exact hM'
  · unfold Fine.FrameBank.Regular at rM
    change (R.ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim v) ℂ)) * M =
      Fine.FrameBank.cmp (R := R) M * (R.ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ))
    unfold Fine.FrameBank.cmp
    rw [Matrix.mul_assoc _ (R.ι ⊗ₖ _), ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, rM,
      ← Matrix.mul_assoc, ← mul_kronecker_mul, ← Matrix.mul_assoc, R.iso, Matrix.one_mul, Matrix.mul_one]
  · rw [projR_prod_ref_word R v, projR_prod_ref_word R u]
    exact Eq.symm rM

end PlacementMatch

end SymPlGH.Evaluation.Odd.Record
