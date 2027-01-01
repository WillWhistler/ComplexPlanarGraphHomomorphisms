module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCellNil
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellC2.Notation


/-!
# The cell-level cut in star form, and the opened passage of a list of codes with one more code (Lemma 15.17)

Lemma 15.17 (the copies over the position pairs, each with its passage), Lemma 13.19
(the passage through a word is the successive passage through its letters).

* `cutStar_left`, `star_assemble`, `besideW_mul_adjoint`: matrix algebra of the merge beside a word through a passage of
  the frame with the pairs natural for it;
* `cutCell_of_star`: **the cell-level cut at `ts`, `cs` follows from its star form**, where the presented passage is
  read relative to the passage of the lift through the frame with the pairs (`adjoinedPass`) and the merge acts beside
  the lift: `((m ⊗ 1)ᴴ ⊗ 1) (Aᴴ Pr) V = K ((m ⊗ 1)ᴴ ⊗ 1) V`;
* `listOpenedPass`, `openedCodePass`, `regroupStep`, `regroupMat_cons`, `listOpenedPass_cons`: **the opened passage
  through `t :: ts` is the regrouping step of the successive passage through `ts`, then through `t`**
  (`cons_conj_algebra`, `cablePass_compress_conj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FVacY
  Notation.FObjY Notation.LObjY Notation.EActY_cellC2

section StarAlgebra

variable {X T Z W : Type} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]
  [Fintype W] [DecidableEq W]

/-- **A passage of the frame with the pairs, beside a word**: `A ⊗ 1`, reassociated. -/
abbrev besideW (W : Type) [Fintype W] [DecidableEq W] {F : Type} [Fintype F] [DecidableEq F]
    (A : Matrix (X × F) (F × X) ℂ) : Matrix (X × (F × W)) ((F × X) × W) ℂ :=
  (A ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc X F W).symm id

/-- The merge beside the word after the passage of the frame with the pairs, from its naturality for the merge. -/
theorem cutStar_left (Pi : Matrix (X × T) (T × X) ℂ) (A : Matrix (X × (T × Z)) ((T × Z) × X) ℂ)
    (m : Matrix (T × Z) T ℂ)
    (hA : ((1 : Matrix X X ℂ) ⊗ₖ mᴴ) * A = Pi * (mᴴ ⊗ₖ (1 : Matrix X X ℂ))) :
    ((1 : Matrix X X ℂ) ⊗ₖ (m ⊗ₖ (1 : Matrix W W ℂ))ᴴ) * besideW W A =
      besideCable Pi W * ((mᴴ ⊗ₖ (1 : Matrix X X ℂ)) ⊗ₖ (1 : Matrix W W ℂ)).submatrix
        (Equiv.prodAssoc T X W).symm id := by
  have hk : (((1 : Matrix X X ℂ) ⊗ₖ mᴴ) ⊗ₖ (1 : Matrix W W ℂ)) * (A ⊗ₖ (1 : Matrix W W ℂ)) =
      (Pi ⊗ₖ (1 : Matrix W W ℂ)) * ((mᴴ ⊗ₖ (1 : Matrix X X ℂ)) ⊗ₖ (1 : Matrix W W ℂ)) := by
    rw [← mul_kronecker_mul, hA, mul_kronecker_mul]
  have e1 : (1 : Matrix X X ℂ) ⊗ₖ (m ⊗ₖ (1 : Matrix W W ℂ))ᴴ =
      (((1 : Matrix X X ℂ) ⊗ₖ mᴴ) ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc X T W).symm
        (Equiv.prodAssoc X (T × Z) W).symm := by
    ext ⟨x, a, w⟩ ⟨x', b, w'⟩
    simp only [Matrix.kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply, Matrix.submatrix_apply,
      Equiv.prodAssoc_symm_apply, star_mul', star_one, star_zero, apply_ite star]
    split_ifs <;> simp_all
  rw [e1, besideW, Matrix.submatrix_mul_equiv, hk, besideCable, Matrix.submatrix_mul_equiv]

/-- A unitary passage beside a word is unitary. -/
theorem besideW_mul_adjoint {F : Type} [Fintype F] [DecidableEq F] (A : Matrix (X × F) (F × X) ℂ)
    (hu : A * Aᴴ = 1) {C : Type} (M : Matrix (X × (F × W)) C ℂ) :
    besideW W A * ((besideW W A)ᴴ * M) = M := by
  have h : besideW W A * (besideW W A)ᴴ = 1 := by
    rw [besideW, conjTranspose_submatrix]
    change (A ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc X F W).symm (Equiv.refl _) *
      ((A ⊗ₖ (1 : Matrix W W ℂ))ᴴ).submatrix (Equiv.refl _) (Equiv.prodAssoc X F W).symm = 1
    rw [Matrix.submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hu,
      Matrix.one_mul, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

end StarAlgebra

section StarAssemble

variable {R0 R1 R2 R3 R4 R5 C0 : Type} [Fintype R1] [Fintype R2] [Fintype R3] [Fintype R4] [Fintype R5]

/-- The assembly of the cut from its star form. -/
theorem star_assemble (L : Matrix R0 R1 ℂ) (Bw : Matrix R1 R2 ℂ) (Bc : Matrix R0 R3 ℂ) (Mm : Matrix R3 R2 ℂ)
    (Pr : Matrix R1 R4 ℂ) (V : Matrix R4 C0 ℂ) (K : Matrix R3 R5 ℂ) (M1 : Matrix R5 R4 ℂ)
    (OC : Matrix R5 R5 ℂ) (P : Matrix R4 R4 ℂ) (Λ1 : Matrix R4 C0 ℂ) (J1 : Matrix R5 C0 ℂ)
    (hs : L * Bw = Bc * Mm) (hbu : Bw * (Bwᴴ * Pr) = Pr) (hV : V = P * Λ1)
    (H : Mm * (Bwᴴ * Pr) * V = K * (M1 * V)) (hM : M1 * P = OC * M1) (hJ : J1 = M1 * Λ1) :
    L * Pr * V = Bc * K * (OC * J1) := by
  have e : L * Pr = Bc * (Mm * (Bwᴴ * Pr)) := by
    rw [← Matrix.mul_assoc Bc, ← hs, Matrix.mul_assoc L, hbu]
  rw [e, Matrix.mul_assoc Bc, H, hJ, hV, ← Matrix.mul_assoc M1, hM, Matrix.mul_assoc OC, Matrix.mul_assoc Bc]

end StarAssemble

section ConsAlgebra

variable {A B C Yx : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype Yx] [DecidableEq Yx]

/-- Conjugating by a product beside a strand is conjugating by the factors in turn. -/
theorem cons_conj_algebra (Sm : Matrix A B ℂ) (D : Matrix B C ℂ) (M : Matrix (Yx × C) (C × Yx) ℂ)
    (N' : Matrix (Yx × B) (B × Yx) ℂ)
    (h : ((1 : Matrix Yx Yx ℂ) ⊗ₖ D) * M * (D ⊗ₖ (1 : Matrix Yx Yx ℂ))ᴴ = N') :
    ((1 : Matrix Yx Yx ℂ) ⊗ₖ (Sm * D)) * M * ((Sm * D) ⊗ₖ (1 : Matrix Yx Yx ℂ))ᴴ =
      ((1 : Matrix Yx Yx ℂ) ⊗ₖ Sm) * N' * (Sm ⊗ₖ (1 : Matrix Yx Yx ℂ))ᴴ := by
  rw [← h]
  have e1 : (1 : Matrix Yx Yx ℂ) ⊗ₖ (Sm * D) = ((1 : Matrix Yx Yx ℂ) ⊗ₖ Sm) * ((1 : Matrix Yx Yx ℂ) ⊗ₖ D) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have e2 : (Sm * D) ⊗ₖ (1 : Matrix Yx Yx ℂ) = (Sm ⊗ₖ (1 : Matrix Yx Yx ℂ)) * (D ⊗ₖ (1 : Matrix Yx Yx ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [e1, e2, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Conjugating a successive passage by a tensor product beside the strand. -/
theorem cablePass_compress_conj {U S K L : Type} [Fintype U] [Fintype S] [Fintype K] [DecidableEq K] [Fintype L]
    [DecidableEq L] (A : Matrix K U ℂ) (Bm : Matrix L S ℂ) (Lp : Matrix (Yx × U) (U × Yx) ℂ)
    (Rp : Matrix (Yx × S) (S × Yx) ℂ) :
    ((1 : Matrix Yx Yx ℂ) ⊗ₖ (A ⊗ₖ Bm)) * successiveCablePassage Lp Rp * ((A ⊗ₖ Bm) ⊗ₖ (1 : Matrix Yx Yx ℂ))ᴴ =
      successiveCablePassage (((1 : Matrix Yx Yx ℂ) ⊗ₖ A) * Lp * (A ⊗ₖ (1 : Matrix Yx Yx ℂ))ᴴ)
        (((1 : Matrix Yx Yx ℂ) ⊗ₖ Bm) * Rp * (Bm ⊗ₖ (1 : Matrix Yx Yx ℂ))ᴴ) := by
  have hc := successiveCablePassage_compress (Y := Yx) Aᴴ Bmᴴ Lp Rp
  simpa only [conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one] using hc

end ConsAlgebra

section Frame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

/-- **The opened passage of a strand through the codes `ts`, presented**: the passage back through the opened
letters of the codes, read on the pairs of all the codes in front of their cell words. -/
abbrev strandListOpenedPass (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t) (I t × (Fine.wordTy (YB) ((CBaseY)
        A))) ℂ) (ts : List N.τ) :
    Matrix (Fine.wordTy (YB) ((CBaseY) A) × ((Fin ts.length → S.outer.X false × S.outer.X true) ×
        Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)))
      (((Fin ts.length → S.outer.X false × S.outer.X true) × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t))
        ts)) × Fine.wordTy (YB) ((CBaseY) A)) ℂ :=
  ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
      A)) ℂ) ⊗ₖ regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts) *
    FrameChain.listPass Q ts * (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts ⊗ₖ
      (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
        A)) ℂ))ᴴ

/-- **The opened passage of a strand through one code**, on the pair and the cell word of the code. -/
abbrev strandOpenedCodePass (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t) (I t × (Fine.wordTy (YB) ((CBaseY)
        A))) ℂ) (t : N.τ) :
    Matrix (Fine.wordTy (YB) ((CBaseY) A) × ((S.outer.X false × S.outer.X true) ×
        Fine.wordTy (YB) ((CBaseY) (Sw t))))
      (((S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t))) ×
        Fine.wordTy (YB) ((CBaseY) A)) ℂ :=
  ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
      A)) ℂ) ⊗ₖ ofEquiv (eI t)) * Q t * (ofEquiv (eI t) ⊗ₖ
      (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
        A)) ℂ))ᴴ

/-- **The opened passage of the lift through the codes `ts`, presented**: the passage back through the opened
letters of the codes, read on the pairs of all the codes in front of their cell words. -/
abbrev listOpenedPass (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t) (I t × (Fine.wordTy (YB) ((CBaseY)
        (cellLiftLetter Y x)))) ℂ) (ts : List N.τ) :
    Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) × ((Fin ts.length → S.outer.X false × S.outer.X true) ×
        Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)))
      (((Fin ts.length → S.outer.X false × S.outer.X true) × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t))
        ts)) × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ :=
  strandListOpenedPass Y N Sw eI (cellLiftLetter Y x) Q ts

/-- **The opened passage of the lift through one code**, on the pair and the cell word of the code. -/
abbrev openedCodePass (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t) (I t × (Fine.wordTy (YB) ((CBaseY)
        (cellLiftLetter Y x)))) ℂ) (t : N.τ) :
    Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) × ((S.outer.X false × S.outer.X true) ×
        Fine.wordTy (YB) ((CBaseY) (Sw t))))
      (((S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t))) ×
        Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ :=
  strandOpenedCodePass Y N Sw eI (cellLiftLetter Y x) Q t

/-- **The regrouping step**: the pair of the first code, then the pairs of the later codes passed back through the
cell word of the first code. -/
abbrev regroupStep (t : N.τ) (ts : List N.τ) :
    Matrix ((Fin (ts.length + 1) → S.outer.X false × S.outer.X true) × Fine.wordTy (YB)
        (regroupWord (fun t => (CBaseY) (Sw t)) (t :: ts)))
      (((S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t))) ×
        ((Fin ts.length → S.outer.X false × S.outer.X true) ×
          Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))) ℂ :=
  ofEquiv (((Equiv.refl (S.outer.X false × S.outer.X true)).prodCongr
      (Equiv.prodAssoc (Fin ts.length → S.outer.X false × S.outer.X true) (Fine.wordTy (YB) ((CBaseY) (Sw t)))
        (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)))).trans
      ((Equiv.prodAssoc (S.outer.X false × S.outer.X true) (Fin ts.length → S.outer.X false × S.outer.X true)
        (Fine.wordTy (YB) ((CBaseY) (Sw t)) × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))).symm.trans
        ((Fin.consEquiv fun _ : Fin (ts.length + 1) => S.outer.X false × S.outer.X true).prodCongr
          (Equiv.refl (Fine.wordTy (YB) ((CBaseY) (Sw t)) ×
            Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)))))) *
    ((1 : Matrix (S.outer.X false × S.outer.X true) (S.outer.X false × S.outer.X true) ℂ) ⊗ₖ
      ((slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length)ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ℂ))) *
    ofEquiv ((Equiv.prodAssoc (S.outer.X false × S.outer.X true) (Fine.wordTy (YB) ((CBaseY) (Sw t)))
        ((Fin ts.length → S.outer.X false × S.outer.X true) ×
          Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))).trans
      ((Equiv.refl (S.outer.X false × S.outer.X true)).prodCongr
        (Equiv.prodAssoc (Fine.wordTy (YB) ((CBaseY) (Sw t))) (Fin ts.length → S.outer.X false × S.outer.X true)
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))).symm))

/-- The regrouping of `t :: ts` is the regrouping step after the identification of `t` beside the regrouping of
`ts`. -/
theorem regroupMat_cons (t : N.τ) (ts : List N.τ) :
    regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI (t :: ts) =
      regroupStep Y N Sw t ts * (ofEquiv (eI t) ⊗ₖ regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts) :=
  rfl

/-- **The opened passage through `t :: ts` is the regrouping step of the successive passage through `ts`, then
through `t`** (Lemma 13.19: the passage through a word is the successive passage through its letters). -/
theorem strandListOpenedPass_cons (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t) (I t × (Fine.wordTy (YB) ((CBaseY)
        A))) ℂ) (t : N.τ) (ts : List N.τ) :
    strandListOpenedPass Y N Sw eI A Q (t :: ts) =
      ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
          A)) ℂ) ⊗ₖ regroupStep Y N Sw t ts) *
        successiveCablePassage (strandOpenedCodePass Y N Sw eI A Q t) (strandListOpenedPass Y N Sw eI A Q ts) *
        (regroupStep Y N Sw t ts ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A))
          (Fine.wordTy (YB) ((CBaseY) A)) ℂ))ᴴ := by
  have h := cablePass_compress_conj (Yx := Fine.wordTy (YB) ((CBaseY) A)) (ofEquiv (eI t))
    (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts) (Q t) (FrameChain.listPass Q ts)
  exact cons_conj_algebra _ _ _ _ h

/-- **The opened passage through `t :: ts` is the regrouping step of the successive passage through `ts`, then
through `t`** (Lemma 13.19: the passage through a word is the successive passage through its letters). -/
theorem listOpenedPass_cons (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t) (I t × (Fine.wordTy (YB) ((CBaseY)
        (cellLiftLetter Y x)))) ℂ) (t : N.τ) (ts : List N.τ) :
    listOpenedPass Y N Sw eI x Q (t :: ts) =
      ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) (Fine.wordTy (YB) ((CBaseY)
          (cellLiftLetter Y x))) ℂ) ⊗ₖ regroupStep Y N Sw t ts) *
        successiveCablePassage (openedCodePass Y N Sw eI x Q t) (listOpenedPass Y N Sw eI x Q ts) *
        (regroupStep Y N Sw t ts ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
          (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ))ᴴ :=
  strandListOpenedPass_cons Y N Sw eI (cellLiftLetter Y x) Q t ts

open scoped Notation.ONEX Notation.ONEW

set_option hygiene false in
local notation "PASSA" => adjoinedPass S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) A)) ts.length

set_option hygiene false in
local notation "ONEA" => (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ)

/-- **The cut from its star form** (Lemma 15.17): the merge after the presented passage is the passage of the old
frame beside the cell word after the merge after the presented passage read relative to the frame with the pairs
(`adjoinedPass_adjoint_merge`); so the cell-level cut at `ts`, `cs` follows from the star form
`((m ⊗ 1)ᴴ ⊗ 1) (Aᴴ Pr) V = K ((m ⊗ 1)ᴴ ⊗ 1) V`, `A` the passage of the strand through the frame with the pairs,
for a cut strand. -/
theorem strandCutCell_of_star {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (κ : ∀ U : Detectors.Alpha.AWords (FObjY), U ⊗ Z ⟶ Z ⊗ U)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O)
    (H : (((mergeCoordOn S.outer Y.O ts.length cs)ᴴ ⊗ₖ ONEA) ⊗ₖ ONEW).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((besideW (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) PASSA)ᴴ *
          strandListPresentedPass Y N Sw eI A Q ts) *
        (strandListPresentProj Y N Sw e ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA)) =
      (copyTransport Y (κ (copyCellWord Y Sw (codesAtPairs Y N ts cs)))).submatrix
          (copyRowsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N ts cs)) eZ
            (pairsEquiv Y N Sw ts cs))
          (copyColsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N ts cs)) eZ
            (pairsEquiv Y N Sw ts cs)) *
        (((mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ ONEW)ᴴ ⊗ₖ ONEA) *
          (strandListPresentProj Y N Sw e ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA)))) :
    (ONEA ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ ONEW)ᴴ) * strandListPresentedPass Y N Sw eI A Q ts *
        (strandListPresentProj Y N Sw e ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA)) =
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) *
        (copyTransport Y (κ (copyCellWord Y Sw (codesAtPairs Y N ts cs)))).submatrix
          (copyRowsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N ts cs)) eZ
            (pairsEquiv Y N Sw ts cs))
          (copyColsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N ts cs)) eZ
            (pairsEquiv Y N Sw ts cs)) *
        (strandListOldConj Y N Sw e ts * (listCopyJ Y N Sw eI emb ts cs ⊗ₖ ONEA)) := by
  have hadj := adjoinedPass_adjoint_merge S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) A))
    ts.length cs
  have hA : (ONEA ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs)ᴴ) * PASSA =
      S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι *
        ((mergeCoordOn S.outer Y.O ts.length cs)ᴴ ⊗ₖ ONEA) := by
    have h := congrArg Matrix.conjTranspose hadj
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose] using h
  have hs := cutStar_left (W := Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) _ _ _ hA
  have hu := (adjoinedPass_unitary S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) A))
    ts.length).2
  have hbu := besideW_mul_adjoint (W := Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) _ hu
    (strandListPresentedPass Y N Sw eI A Q ts)
  have hM := strandListMerge_presentProj Y N Sw e ts cs
  have hJ : listCopyJ Y N Sw eI emb ts cs ⊗ₖ ONEA =
      ((mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ ONEW)ᴴ ⊗ₖ ONEA) * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  exact star_assemble _ _ _ _ _ _ _ _ _ _ _ _ hs hbu rfl H hM hJ

set_option hygiene false in
local notation "PASSX" => adjoinedPass S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) ts.length

/-- **The cut from its star form** (Lemma 15.17): the merge after the presented passage is the passage of the old
frame beside the cell word after the merge after the presented passage read relative to the frame with the pairs
(`adjoinedPass_adjoint_merge`); so the cell-level cut at `ts`, `cs` follows from the star form
`((m ⊗ 1)ᴴ ⊗ 1) (Aᴴ Pr) V = K ((m ⊗ 1)ᴴ ⊗ 1) V`, `A` the passage of the lift through the frame with the pairs. -/
theorem cutCell_of_star (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O)
    (H : (((mergeCoordOn S.outer Y.O ts.length cs)ᴴ ⊗ₖ ONEX) ⊗ₖ ONEW).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((besideW (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) PASSX)ᴴ *
          listPresentedPass Y N Sw eI x Q ts) *
        (listPresentProj Y N Sw x ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEX)) =
      (copyTransport Y (copyStrandPassFAdj Y x (copyCellWord Y Sw (codesAtPairs Y N ts cs)))).submatrix
          (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N ts cs)) (liftBaseEquiv Y x)
            (pairsEquiv Y N Sw ts cs))
          (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N ts cs)) (liftBaseEquiv Y x)
            (pairsEquiv Y N Sw ts cs)) *
        (((mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ ONEW)ᴴ ⊗ₖ ONEX) *
          (listPresentProj Y N Sw x ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEX)))) :
    (ONEX ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ ONEW)ᴴ) * listPresentedPass Y N Sw eI x Q ts *
        (listPresentProj Y N Sw x ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEX)) =
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) *
        (copyTransport Y (copyStrandPassFAdj Y x (copyCellWord Y Sw (codesAtPairs Y N ts cs)))).submatrix
          (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N ts cs)) (liftBaseEquiv Y x)
            (pairsEquiv Y N Sw ts cs))
          (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N ts cs)) (liftBaseEquiv Y x)
            (pairsEquiv Y N Sw ts cs)) *
        (listOldConj Y N Sw x ts * (listCopyJ Y N Sw eI emb ts cs ⊗ₖ ONEX)) := by
  kernel_exact strandCutCell_of_star Y N Sw eI emb (𝟙 (cellLiftLetter Y x)) (copyLiftLetter Y x) (liftBaseEquiv Y x)
    (copyStrandPassFAdj Y x) Q ts cs H

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
