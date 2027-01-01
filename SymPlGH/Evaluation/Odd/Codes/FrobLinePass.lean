module

public import SymPlGH.Evaluation.Odd.Codes.FrobMergedLines
public import SymPlGH.Evaluation.Frames.MergedFrameLaws

/-!
# A code line passes the frame word

Lemma 13.19 (moving `γ_i(d)` from the left to the right of `Y` by `c_Y` equals passing `d` through `Y`
and merging it into that same slot there; a code line passes the frame word by the code crossings).

* `FrobCodeFamily.crossOver`: the crossing of a code line over a word, letter by letter; `Coords.read_crossOver`: it
  reads as the literal move of the line to the back (`moveFront`).
* `Coords.idRightCons_frameEmb_wordMul`: the slotwise product of the frame word with a slot embedding in front is the
  product with the line crossed over the frame word and embedded behind (read on the regular points).
* `Coords.lineCableMat`, `Coords.m_mul_gmat_kronecker_one`: the same on the frame code.
* `Coords.linePass`, `FrameResolution.image_pass`: the passage of a merged line through the frame in the coordinates of
  a resolution (the field `image_pass` of `Frames.MergedFrame`); `FrameResolution.mergeRight_image_mk`,
  `FrameResolution.mergeRight_image_ne`: the right merges of the images are the slot readers `z`, zero between sorts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.Record.Direct (copyProduct)
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)
open SymPlGH.Evaluation.Frames (frameColOf frameStateCol mergeRight)
open SymPlGH.Evaluation.Frames.MergedFrame (ext_cols)
open scoped Matrix Kronecker

section Words

variable {σ : Type} (X : σ → Type)

/-- The coordinates of a word with a first letter, split off. -/
def wordCons (s : σ) (w : List σ) : wordOf X (s :: w) ≃ X s × wordOf X w := Equiv.refl _

/-- **The literal move of the first letter of a word to its back.** -/
def moveFront (s : σ) (w : List σ) : wordOf X (s :: w) ≃ wordOf X (w ++ [s]) :=
  (wordCons X s w).trans ((Equiv.prodComm _ _).trans (wordSnoc X w s).symm)

variable {X} {w : List σ}

/-- The identity of a word beside a map of a one-letter word, read on the coordinates of the letter. -/
theorem wordKron_one_submatrix_wordOne {s : σ} (B : Matrix (wordOf X w) (X s) ℂ) [∀ s, DecidableEq (X s)] :
    wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ) (B.submatrix id (wordOne X s)) =
      ((1 : Matrix (wordOf X w) (wordOf X w) ℂ) ⊗ₖ B).submatrix (wordAppend X w w) (wordSnoc X w s) := by
  ext u y
  simp only [wordKron, wordSnoc, submatrix_apply, kroneckerMap_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map, id, Equiv.coe_refl]

/-- A map of words beside a map of a word into a one-letter word, read on the coordinates of the letter. -/
theorem wordKron_eq_submatrix_wordSnoc_right {u v : List σ} {s : σ} (A : Matrix (wordOf X u) (wordOf X v) ℂ)
    (B : Matrix (wordOf X w) (wordOf X [s]) ℂ) :
    wordKron A B = (A ⊗ₖ B.submatrix id (wordOne X s).symm).submatrix (wordAppend X u w) (wordSnoc X v s) := by
  ext a b
  simp only [wordKron, wordSnoc, submatrix_apply, kroneckerMap_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map, id, Equiv.coe_refl, Equiv.symm_apply_apply]

end Words

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The crossing of a code line over a word** (Lemma 13.19): the line in front crosses the letters of the word one by
one to the back. -/
def crossOver (s : σ) : ∀ w : List σ, (⟨s :: w⟩ : F.Diag) ⟶ ⟨w ++ [s]⟩
  | [] => 𝟙 _
  | a :: w => F.onFirstTwo w (F.sym s a) ≫ F.onRest a (crossOver s w)

variable {F}

/-- A map of a one-letter word beside the identity of a word, from the word with the letter in front. -/
def idRightCons {w : List σ} {s : σ} (f : (⟨[s]⟩ : F.Diag) ⟶ ⟨w⟩) (v : List σ) :
    (⟨s :: v⟩ : F.Diag) ⟶ ⟨w ++ v⟩ :=
  F.idRight f v

namespace Coords

variable (C : F.Coords)

/-- **The crossing of a line over a word reads as the literal move of the line to the back.** -/
theorem read_crossOver (s : σ) : ∀ w : List σ,
    C.read (s :: w) (w ++ [s]) (F.crossOver s w) = ofEquiv (moveFront C.X s w)
  | [] => (C.read_id [s]).trans (by
      rw [← SymPlGH.OrderedCoordinateMatrix.ofEquiv_refl]
      exact congrArg ofEquiv (Equiv.ext fun _ => rfl))
  | a :: w => by
      show C.read (s :: a :: w) (a :: (w ++ [s]))
        (F.onFirstTwo w (F.sym s a) ≫ F.onRest a (F.crossOver s w)) = _
      rw [C.read_comp, read_sym_first, read_onRest, read_crossOver s w, wordKron_one_ofEquiv,
        SymPlGH.OrderedCoordinateMatrix.ofEquiv_trans]
      exact congrArg ofEquiv (Equiv.ext fun _ => rfl)

/-- The reading of a one-letter diagram extended by the identity on the right is the Kronecker
    product of its reading with the identity, reindexed by word coordinates. -/
theorem read_idRightCons {w : List σ} {s : σ} (f : (⟨[s]⟩ : F.Diag) ⟶ ⟨w⟩) (v : List σ) :
    C.read (s :: v) (w ++ v) (F.idRightCons f v) =
      ((C.read [s] w f).submatrix id (wordOne C.X s).symm ⊗ₖ (1 : Matrix (wordOf C.X v) (wordOf C.X v) ℂ)).submatrix
        (wordAppend C.X w v) (wordCons C.X s v) := by
  ext a b
  exact (congrFun (congrFun (C.read_idRight f v) a) b).trans rfl

/-- **A slot embedding passes the frame word** (Lemma 13.19): the slotwise product of the frame word with the embedded
line in front is the product with the line crossed over the word and embedded behind. -/
theorem idRightCons_frameEmb_wordMul (s : σ) (x : C.X s) :
    F.idRightCons (C.frameEmb s x) C.frameWord ≫ F.wordMul C.frameWord =
      F.crossOver s C.frameWord ≫ F.idLeft C.frameWord (C.frameEmb s x) ≫ F.wordMul C.frameWord :=
  C.read_injective _ _ (by
    rw [C.read_comp, C.read_comp, C.read_comp, read_idRightCons, C.read_idLeft, read_crossOver, frameEmb,
      read_slotEmb, C.read_wordMul, submatrix_submatrix, Equiv.self_comp_symm, Function.comp_id, submatrix_id_id,
      wordKron_one_submatrix_wordOne, submatrix_mul_equiv, submatrix_mul_equiv,
      SymPlGH.OrderedCoordinateMatrix.mul_ofEquiv, submatrix_submatrix, copyProduct_mul_kronecker,
      copyProduct_mul_kronecker]
    ext v b
    simp only [submatrix_apply, of_apply, Function.comp_apply, id_eq, moveFront, Equiv.trans_apply,
      Equiv.apply_symm_apply, Equiv.prodComm_apply, Prod.snd_swap]
    exact mul_comm _ _)

/-- The matrix of a one-letter diagram extended by the identity on the right is the Kronecker
    product of its matrix with the word projection of `v`, reindexed by word coordinates. -/
theorem mat_idRightCons {w : List σ} {s : σ} (f : (⟨[s]⟩ : F.Diag) ⟶ ⟨w⟩) (v : List σ) :
    mat (F.idRightCons f v) =
      ((mat f).submatrix id (wordOne (fun t => (F.code t).H) s).symm ⊗ₖ F.wordProj v).submatrix
        (wordAppend (fun t => (F.code t).H) w v) (wordCons (fun t => (F.code t).H) s v) := by
  ext a b
  rfl

/-- The matrix of `f` extended by the identity of `v` on the left is the word Kronecker product
    with the word projection. -/
theorem mat_idLeft (v : List σ) {u u' : List σ} (f : (⟨u⟩ : F.Diag) ⟶ ⟨u'⟩) :
    mat (F.idLeft v f) = wordKron (F.wordProj v) (mat f) := rfl

/-- The matrix of the regular word multiplication is its own pair multiplication form, reindexed by
    the word append equivalence. -/
theorem mat_regMul (w : List σ) :
    mat (F.wordMul w ≫ F.injProj w) =
      (wordPairMul (mat (F.wordMul w ≫ F.injProj w))).submatrix id (wordAppend (fun t => (F.code t).H) w w) := by
  rw [wordPairMul, submatrix_submatrix, Equiv.symm_comp_self, Function.comp_id, submatrix_id_id]

/-- The slotwise product of the regular frame absorbs the projection onto the codes of its second factor. -/
theorem wordPairMul_mul_kronecker_wordProj {w : List σ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (A : Matrix (F.word w) Z ℂ) :
    wordPairMul (mat (F.wordMul w ≫ F.injProj w)) * (A ⊗ₖ F.wordProj w) =
      wordPairMul (mat (F.wordMul w ≫ F.injProj w)) * (A ⊗ₖ (1 : Matrix (F.word w) (F.word w) ℂ)) := by
  have hm : mat (F.wordMul w ≫ F.injProj w) * wordKron (1 : Matrix (F.word w) (F.word w) ℂ) (F.wordProj w) =
      mat (F.wordMul w ≫ F.injProj w) := by
    conv_lhs => rw [← F.mul_wordProj (mat_isDiagram (F.wordMul w ≫ F.injProj w)), F.wordProj_append,
      Matrix.mul_assoc, wordKron_mul, Matrix.mul_one, F.wordProj_mul (F.isDiagram_wordProj w)]
    rw [← F.wordProj_append, F.mul_wordProj (mat_isDiagram _)]
  have hP : wordPairMul (mat (F.wordMul w ≫ F.injProj w)) *
      ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ F.wordProj w) = wordPairMul (mat (F.wordMul w ≫ F.injProj w)) := by
    rw [wordPairMul_mul_kronecker, hm]
  rw [show A ⊗ₖ F.wordProj w = ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ F.wordProj w) *
      (A ⊗ₖ (1 : Matrix (F.word w) (F.word w) ℂ)) by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
    ← Matrix.mul_assoc, hP]

/-- The slotwise product of the regular frame absorbs the projection onto the codes of its first factor. -/
theorem wordPairMul_mul_wordProj_kronecker {w : List σ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (A : Matrix (F.word w) Z ℂ) :
    wordPairMul (mat (F.wordMul w ≫ F.injProj w)) * (F.wordProj w ⊗ₖ A) =
      wordPairMul (mat (F.wordMul w ≫ F.injProj w)) * ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ A) := by
  have hm : mat (F.wordMul w ≫ F.injProj w) * wordKron (F.wordProj w) (1 : Matrix (F.word w) (F.word w) ℂ) =
      mat (F.wordMul w ≫ F.injProj w) := by
    conv_lhs => rw [← F.mul_wordProj (mat_isDiagram (F.wordMul w ≫ F.injProj w)), F.wordProj_append,
      Matrix.mul_assoc, wordKron_mul, Matrix.mul_one, F.wordProj_mul (F.isDiagram_wordProj w)]
    rw [← F.wordProj_append, F.mul_wordProj (mat_isDiagram _)]
  have hP : wordPairMul (mat (F.wordMul w ≫ F.injProj w)) *
      (F.wordProj w ⊗ₖ (1 : Matrix (F.word w) (F.word w) ℂ)) = wordPairMul (mat (F.wordMul w ≫ F.injProj w)) := by
    rw [wordPairMul_mul_kronecker, hm]
  rw [show F.wordProj w ⊗ₖ A = (F.wordProj w ⊗ₖ (1 : Matrix (F.word w) (F.word w) ℂ)) *
      ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ A) by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
    ← Matrix.mul_assoc, hP]

/-- **The cable of a code line over the frame word** (Lemma 13.19), on the coordinates of the frame code and of the
line: the passage of the line from the left of the frame to its right. -/
def lineCableMat (s : σ) : Matrix (C.frameCode.H × (F.code s).H) ((F.code s).H × C.frameCode.H) ℂ :=
  (mat (F.crossOver s C.frameWord)).submatrix (wordSnoc (fun t => (F.code t).H) C.frameWord s).symm
    (wordCons (fun t => (F.code t).H) s C.frameWord).symm

/-- The regular multiplication after the slot embedding on the first factor equals the regular
    multiplication after the slot embedding on the second factor, composed with the reindexed
    matrix of the crossing over the frame word. -/
theorem m_mul_gmat_kronecker_one_aux (s : σ) (x : C.X s) :
    wordPairMul (mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord)) *
        ((mat (C.frameEmb s x)).submatrix id (wordOne (fun t => (F.code t).H) s).symm ⊗ₖ
          (1 : Matrix (F.word C.frameWord) (F.word C.frameWord) ℂ)) =
      wordPairMul (mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord)) *
          ((1 : Matrix (F.word C.frameWord) (F.word C.frameWord) ℂ) ⊗ₖ
            (mat (C.frameEmb s x)).submatrix id (wordOne (fun t => (F.code t).H) s).symm) *
        (mat (F.crossOver s C.frameWord)).submatrix (wordSnoc (fun t => (F.code t).H) C.frameWord s).symm
          (wordCons (fun t => (F.code t).H) s C.frameWord).symm := by
  have hd : F.idRightCons (C.frameEmb s x) C.frameWord ≫ (F.wordMul C.frameWord ≫ F.injProj C.frameWord) =
      F.crossOver s C.frameWord ≫ (F.idLeft C.frameWord (C.frameEmb s x) ≫
        (F.wordMul C.frameWord ≫ F.injProj C.frameWord)) := by
    rw [← Category.assoc, C.idRightCons_frameEmb_wordMul, Category.assoc, Category.assoc]
  have e : mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord) * mat (F.idRightCons (C.frameEmb s x) C.frameWord) =
      mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord) * mat (F.idLeft C.frameWord (C.frameEmb s x)) *
        mat (F.crossOver s C.frameWord) :=
    congrArg mat hd
  have hX : mat (F.crossOver s C.frameWord) =
      ((mat (F.crossOver s C.frameWord)).submatrix (wordSnoc (fun t => (F.code t).H) C.frameWord s).symm
        (wordCons (fun t => (F.code t).H) s C.frameWord).symm).submatrix
          (wordSnoc (fun t => (F.code t).H) C.frameWord s) (wordCons (fun t => (F.code t).H) s C.frameWord) := by
    rw [submatrix_submatrix, Equiv.symm_comp_self, Equiv.symm_comp_self, submatrix_id_id]
  rw [mat_idRightCons, mat_idLeft, wordKron_eq_submatrix_wordSnoc_right, mat_regMul, submatrix_mul_equiv,
    submatrix_mul_equiv, wordPairMul_mul_kronecker_wordProj, wordPairMul_mul_wordProj_kronecker, hX,
    submatrix_mul_equiv] at e
  have e2 := congrArg (fun N => N.submatrix id (wordCons (fun t => (F.code t).H) s C.frameWord).symm) e
  simp only [submatrix_submatrix, Equiv.self_comp_symm, Function.comp_id, submatrix_id_id] at e2
  exact e2

/-- **A slot embedding passes the frame word, on the frame code** (Lemma 13.19): the product of the frame code with the
embedded line on the left is the product with the line on the right, after the cable of the line over the frame
word. -/
theorem m_mul_gmat_kronecker_one (s : σ) (x : C.X s) :
    C.frameCode.m * (C.gmat s x ⊗ₖ (1 : Matrix C.frameCode.H C.frameCode.H ℂ)) =
      C.frameCode.m * ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ C.gmat s x) * C.lineCableMat s :=
  C.m_mul_gmat_kronecker_one_aux s x

/-- **The passage of a code line through the frame** (Lemma 13.19): the cable of the line over the frame word, between
line coordinates of one sort, zero between sorts. -/
def linePass (c' : F.LineP) (t' : C.frameCode.H) (c : F.LineP) (t : C.frameCode.H) : ℂ :=
  if h : c'.1 = c.1 then C.lineCableMat c.1 (t', h ▸ c'.2) (c.2, t) else 0

/-- The line passage on places of sort `s` is the line cable matrix of `s`. -/
theorem linePass_mk (s : σ) (h' : (F.code s).H) (t' : C.frameCode.H) (h : (F.code s).H) (t : C.frameCode.H) :
    C.linePass ⟨s, h'⟩ t' ⟨s, h⟩ t = C.lineCableMat s (t', h') (h, t) := by
  simp [linePass]

/-- The right multiplication by `a` applied to `y` is the multiplication of `y ⊗ a`. -/
theorem _root_.SymPlGH.Evaluation.Odd.Codes.FrobCode.rmul_mul (K : FrobCode) (a y : Matrix K.H Unit ℂ) :
    K.rmul a * y = K.m * columnTensor y a := by
  ext i ⟨⟩
  simp only [Matrix.mul_apply, FrobCode.rmul_apply, columnTensor_apply, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- The column tensor of two columns of matrices is the column of their Kronecker product. -/
theorem columnTensor_colAt {I J I' J' : Type} (A : Matrix I I' ℂ) (B : Matrix J J' ℂ) (i : I') (j : J') :
    columnTensor (colAt A i) (colAt B j) = colAt (A ⊗ₖ B) (i, j) := by
  ext ⟨a, b⟩ ⟨⟩
  rfl

namespace FrameResolution

variable {C} {k : ℕ} (R : C.FrameResolution k)

/-- The product of the frame on compressed vectors is the compression of the product of the frame code. -/
theorem compMul_mul_columnTensor (a b : Matrix C.frameCode.H Unit ℂ) :
    C.compMul R.ι * columnTensor (R.ιᴴ * a) (R.ιᴴ * b) = R.ιᴴ * (C.frameCode.m * columnTensor a b) := by
  have h : (R.ι ⊗ₖ R.ι) * columnTensor (R.ιᴴ * a) (R.ιᴴ * b) =
      (C.frameCode.P ⊗ₖ C.frameCode.P) * columnTensor a b := by
    rw [kronecker_mul_columnTensor, kronecker_mul_columnTensor, ← Matrix.mul_assoc, ← Matrix.mul_assoc, R.range]
  rw [compMul, Matrix.mul_assoc, h, Matrix.mul_assoc R.ιᴴ, ← Matrix.mul_assoc C.frameCode.m, C.frameCode.mul_input]

/-- The frame column of a point is the compressed basis column. -/
theorem frameColOf_eq (t : C.frameCode.H) :
    frameColOf R.ι t = R.ιᴴ * colAt (1 : Matrix C.frameCode.H C.frameCode.H ℂ) t := by
  rw [mul_colAt, Matrix.mul_one]
  ext r ⟨⟩
  rfl

/-- **A merged line passes the frame** (Lemma 13.19): `m(γ_j(c) ⊗ ι_t) = Σ linePass c' t' c t · m(ι_(t') ⊗ γ_j(c'))`. -/
theorem image_pass (c : F.LineP) (j : C.PlaceQ) (t : C.frameCode.H) :
    C.compMul R.ι * columnTensor (R.image c j) (frameColOf R.ι t) =
      ∑ c', ∑ t', C.linePass c' t' c t • (C.compMul R.ι * columnTensor (frameColOf R.ι t') (R.image c' j)) := by
  obtain ⟨s, h⟩ := c
  obtain ⟨s', x⟩ := j
  by_cases hs : s = s'
  · subst hs
    have hterm : ∀ (h' : (F.code s).H) (t' : C.frameCode.H),
        C.compMul R.ι * columnTensor (frameColOf R.ι t') (R.image ⟨s, h'⟩ ⟨s, x⟩) =
          R.ιᴴ * colAt (C.frameCode.m * ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ C.gmat s x)) (t', h') := by
      intro h' t'
      rw [image_mk, frameColOf_eq, compMul_mul_columnTensor, columnTensor_colAt, mul_colAt]
    rw [image_mk, frameColOf_eq, compMul_mul_columnTensor, columnTensor_colAt, mul_colAt,
      C.m_mul_gmat_kronecker_one, ← sum_smul_colAt, Matrix.mul_sum, Fintype.sum_sigma,
      Finset.sum_eq_single s]
    · simp only [Matrix.mul_smul, Fintype.sum_prod_type, C.linePass_mk, hterm]
      exact Finset.sum_comm
    · intro s'' _ hs''
      refine Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun t' _ => ?_
      simp [linePass, hs'']
    · intro hs''
      exact absurd (Finset.mem_univ s) hs''
  · have h0 : ∀ c : F.LineP, c.1 = s → R.image c ⟨s', x⟩ = 0 := by
      intro c hc
      rw [image, C.slotState_eq_zero c ⟨s', x⟩ (hc.trans_ne hs)]
      ext r ⟨⟩
      simp [frameStateCol, Matrix.mul_apply]
    have hct : ∀ u : Matrix (Fin k) Unit ℂ, columnTensor (0 : Matrix (Fin k) Unit ℂ) u = 0 := fun u => by
      ext ⟨a, b⟩ ⟨⟩
      simp
    have hct' : ∀ u : Matrix (Fin k) Unit ℂ, columnTensor u (0 : Matrix (Fin k) Unit ℂ) = 0 := fun u => by
      ext ⟨a, b⟩ ⟨⟩
      simp
    rw [h0 ⟨s, h⟩ rfl, hct, Matrix.mul_zero]
    symm
    refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun t' _ => ?_
    by_cases hc : c'.1 = s
    · rw [h0 c' hc, hct', Matrix.mul_zero, smul_zero]
    · simp [linePass, hc]

/-- **The right merge of a compressed vector is the right multiplication by the vector**, in the coordinates of the
resolution. -/
theorem compMul_mul_insertRightUnit (a : Matrix C.frameCode.H Unit ℂ) :
    C.compMul R.ι * insertRightUnit (R.ιᴴ * a) = R.zv a := by
  refine ext_cols fun v => ?_
  have hv : v = R.ιᴴ * (R.ι * v) := by rw [← Matrix.mul_assoc, R.iso, Matrix.one_mul]
  calc C.compMul R.ι * insertRightUnit (R.ιᴴ * a) * v =
        C.compMul R.ι * columnTensor (R.ιᴴ * (R.ι * v)) (R.ιᴴ * a) := by
          rw [Matrix.mul_assoc, insertRightUnit_mul_column, ← hv]
    _ = R.zv a * v := by
          rw [compMul_mul_columnTensor, zv, Matrix.mul_assoc, Matrix.mul_assoc, FrobCode.rmul_mul]

/-- **The right merge of the image of a line coordinate at a place of its sort is the slot reader** (Lemma 13.19). -/
theorem mergeRight_image_mk (s : σ) (h : (F.code s).H) (x : C.X s) :
    mergeRight (C.compMul R.ι) R.image ⟨s, h⟩ ⟨s, x⟩ = R.z s h x := by
  rw [mergeRight, image_mk, compMul_mul_insertRightUnit, R.z_eq_zv]

/-- The right merges vanish between sorts. -/
theorem mergeRight_image_ne (c : F.LineP) (j : C.PlaceQ) (h : c.1 ≠ j.1) :
    mergeRight (C.compMul R.ι) R.image c j = 0 := by
  have h0 : R.image c j = 0 := by
    rw [image, C.slotState_eq_zero c j h]
    ext r ⟨⟩
    simp [frameStateCol, Matrix.mul_apply]
  rw [mergeRight, h0]
  simp [insertRightUnit]

end FrameResolution

end Coords

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
