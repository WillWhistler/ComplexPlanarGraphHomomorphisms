module

public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedMerges
public import SymPlGH.Evaluation.Frames.FrobeniusCompress

/-!
# The slot readers of the codes on the regular frame (Lemma 13.19, opened points)

Lemma 13.19 (on `F(D_s)` the merges `β_i = m(I ⊗ γ_i)` together identify it unitarily with `n_s` copies
of `K`, intertwining both actions, product, unit and dagger, and turning every code crossing into exchange of
copies) and Lemma 13.27 (the opened point is `β_i^* 1`).

* For a code: the right multiplication by a vector (`FrobCode.rmul`); the unit acts as the support (`rmul_unit`), and
  the right multiplications compose as the product (`rmul_mul_rmul`).
* For coordinates `C` of a family of Frobenius codes, with `K` the regular frame on the frame word (`C.frameCode`): the
  slot embedding `γ_x` of the code of a sort at the place of a point `x` (`gmat`) and the merge `β_x = m(I ⊗ γ_x)`
  (`merge`, `merge_eq`). The slot embedding is a unital algebra map (`gmat_mul_unit`, `gmat_mul_mul`), and the slot
  embeddings at two places commute through the crossing of their codes (`mul_kronecker_gmat_mul_T`). The merges into
  two places are orthogonal (`merge_mul_conjTranspose`) and complete (`sum_conjTranspose_merge_mul`). The frame product
  respects the support (`mulIn`).
* For a resolution `R` of the frame: the frame is a special dagger Frobenius algebra in its coordinates
  (`FrameResolution.frobenius`, `FrameResolution.supported`). The slot readers `R.z s h x` are the merge of `x` read at
  the point `h` of the code. Their laws: orthonormality in the places (`sum_z_mul_conjTranspose`), completeness at the
  points of the code (`sum_conjTranspose_z_mul`), the unit (`sum_unit_smul_z`), the product (`sum_mul_smul_z`) and the
  crossing (`sum_cross_smul_z`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

namespace FrobCode

variable (K : FrobCode)

/-- **The right multiplication by a vector of a code.** -/
def rmul (a : Matrix K.H Unit ℂ) : Matrix K.H K.H ℂ :=
  (K.m * ((1 : Matrix K.H K.H ℂ) ⊗ₖ a)).submatrix id fun x => (x, ())

/-- Entries of the right multiplication matrix of a column vector of a code. -/
theorem rmul_apply (a : Matrix K.H Unit ℂ) (x y : K.H) : K.rmul a x y = ∑ q, K.m x (y, q) * a q () := by
  simp only [rmul, submatrix_apply, id, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single y]
  · simp
  · intro p _ hp
    simp [hp]
  · simp

/-- The unit acts as the support. -/
theorem rmul_unit : K.rmul K.η = K.P := K.frob.rightUnit

/-- The code projection fixes right multiplications. -/
theorem P_mul_rmul (a : Matrix K.H Unit ℂ) : K.P * K.rmul a = K.rmul a := by
  show (K.P * (K.m * ((1 : Matrix K.H K.H ℂ) ⊗ₖ a))).submatrix id _ = _
  rw [← Matrix.mul_assoc, K.supp.output]
  rfl

/-- Associativity of a code at points. -/
theorem assoc_apply (x y q' q : K.H) :
    ∑ z, K.m x (z, q) * K.m z (y, q') = ∑ t, K.m x (y, t) * K.m t (q', q) := by
  have e := congrFun (congrFun K.supp.assoc x) (y, (q', q))
  simp only [Matrix.mul_apply, multiplyFirstPair, submatrix_apply, id, Equiv.prodAssoc_symm_apply, kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at e
  simpa [mul_comm] using e

/-- Two vectors of a code side by side. -/
def prodVec (a b : Matrix K.H Unit ℂ) : Matrix (K.H × K.H) Unit ℂ := (a ⊗ₖ b).submatrix id fun _ => ((), ())

/-- **The right multiplications compose as the product.** -/
theorem rmul_mul_rmul (a b : Matrix K.H Unit ℂ) : K.rmul b * K.rmul a = K.rmul (K.m * K.prodVec a b) := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [rmul_apply]
  have hL : (∑ z, (∑ q, K.m x (z, q) * b q ()) * ∑ q', K.m z (y, q') * a q' ()) =
      ∑ q, ∑ q', (∑ z, K.m x (z, q) * K.m z (y, q')) * (a q' () * b q ()) := by
    calc _ = ∑ z, ∑ q, ∑ q', K.m x (z, q) * K.m z (y, q') * (a q' () * b q ()) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
          ring
      _ = ∑ q, ∑ z, ∑ q', K.m x (z, q) * K.m z (y, q') * (a q' () * b q ()) := Finset.sum_comm
      _ = ∑ q, ∑ q', ∑ z, K.m x (z, q) * K.m z (y, q') * (a q' () * b q ()) :=
          Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => (Finset.sum_mul _ _ _).symm
  have hR : ∑ t, K.m x (y, t) * (K.m * K.prodVec a b) t () =
      ∑ q, ∑ q', (∑ t, K.m x (y, t) * K.m t (q', q)) * (a q' () * b q ()) := by
    simp only [prodVec, Matrix.mul_apply, submatrix_apply, kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum]
    calc _ = ∑ q', ∑ t, ∑ q, K.m x (y, t) * (K.m t (q', q) * (a q' () * b q ())) := Finset.sum_comm
      _ = ∑ q', ∑ q, ∑ t, K.m x (y, t) * (K.m t (q', q) * (a q' () * b q ())) :=
          Finset.sum_congr rfl fun q' _ => Finset.sum_comm
      _ = ∑ q, ∑ q', ∑ t, K.m x (y, t) * (K.m t (q', q) * (a q' () * b q ())) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
  rw [hL, hR]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => by rw [K.assoc_apply]

end FrobCode

/-! ### Columns and slices -/

section Columns

variable {I J : Type}

/-- The column of a matrix at an index. -/
def colAt (N : Matrix I J ℂ) (j : J) : Matrix I Unit ℂ := N.submatrix id fun _ => j

/-- The single column of a column matrix is the matrix. -/
theorem colAt_unit (N : Matrix I Unit ℂ) : colAt N () = N := by
  ext i ⟨⟩
  rfl

/-- A matrix times a column of `N` is the column of the product. -/
theorem mul_colAt {I' : Type} [Fintype I] (M : Matrix I' I ℂ) (N : Matrix I J ℂ) (j : J) :
    M * colAt N j = colAt (M * N) j := rfl

/-- A linear combination of columns of `N` is a column of `N * V`. -/
theorem sum_smul_colAt [Fintype J] {J' : Type} (N : Matrix I J ℂ) (V : Matrix J J' ℂ) (j' : J') :
    ∑ j, V j j' • colAt N j = colAt (N * V) j' := by
  ext i ⟨⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, colAt, submatrix_apply, id, Matrix.mul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Summing the products of slices with adjoint slices gives `A * A'ᴴ`. -/
theorem sum_slice_mul_conjTranspose [Fintype J] {Z : Type} [Fintype Z] (A A' : Matrix I (J × Z) ℂ) :
    ∑ h, (Matrix.of fun a b => A a (b, h)) * (Matrix.of fun a b => A' a (b, h))ᴴ = A * A'ᴴ := by
  ext a a'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The Gram of two slices is a block of the Gram. -/
theorem slice_conjTranspose_mul [Fintype I] {Z : Type} (A : Matrix I (J × Z) ℂ) (h h' : Z) :
    (Matrix.of fun a b => A a (b, h))ᴴ * (Matrix.of fun a b => A a (b, h')) =
      Matrix.of fun b b' => (Aᴴ * A) (b, h) (b', h') := by
  ext b b'
  simp only [Matrix.mul_apply, conjTranspose_apply, of_apply]

/-- Entries of `A * (ι ⊗ₖ 1)` through the slice of `A`. -/
theorem mul_kronecker_one_apply [Fintype J] {J' Z : Type} [Fintype Z] [DecidableEq Z] (A : Matrix I (J × Z) ℂ)
    (ι : Matrix J J' ℂ) (a : I) (b : J') (h : Z) :
    (A * (ι ⊗ₖ (1 : Matrix Z Z ℂ))) a (b, h) = (A.submatrix id (fun c => (c, h)) * ι) a b := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

end Columns

namespace FrobCode

variable (K : FrobCode)

/-- Right multiplication is linear in the vector. -/
theorem sum_smul_rmul {ι' : Type} [Fintype ι'] (c : ι' → ℂ) (a : ι' → Matrix K.H Unit ℂ) :
    ∑ i, c i • K.rmul (a i) = K.rmul (∑ i, c i • a i) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rmul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by ring

/-- The right multiplication by the column `j` of `N` is the column `j` block of `m * (1 ⊗ₖ N)`. -/
theorem rmul_colAt {J : Type} (N : Matrix K.H J ℂ) (j : J) :
    K.rmul (colAt N j) = (K.m * ((1 : Matrix K.H K.H ℂ) ⊗ₖ N)).submatrix id fun c => (c, j) := rfl

/-- The product vector of two columns is a column of the Kronecker product. -/
theorem prodVec_colAt {J J' : Type} (A : Matrix K.H J ℂ) (B : Matrix K.H J' ℂ) (j : J) (j' : J') :
    K.prodVec (colAt A j) (colAt B j') = colAt (A ⊗ₖ B) (j, j') := by
  ext ⟨a, b⟩ ⟨⟩
  rfl

end FrobCode

/-! ### Word columns -/

section WordColumns

variable {σ : Type} {X : σ → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] {w : List σ}

/-- The pair multiplication after `1 ⊗ₖ B` for a one-letter `B` is `m * wordKron 1 B`, reindexed by
    the snoc equivalence. -/
theorem wordPairMul_mul_one_kronecker_wordOne (m : Matrix (wordOf X w) (wordOf X (w ++ w)) ℂ) {s : σ}
    (B : Matrix (wordOf X w) (wordOf X [s]) ℂ) :
    wordPairMul m * ((1 : Matrix (wordOf X w) (wordOf X w) ℂ) ⊗ₖ B.submatrix id (wordOne X s).symm) =
      (m * wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ) B).submatrix id (wordSnoc X w s).symm := by
  have h : (1 : Matrix (wordOf X w) (wordOf X w) ℂ) ⊗ₖ B.submatrix id (wordOne X s).symm =
      (wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ) B).submatrix (wordAppend X w w).symm
        (wordSnoc X w s).symm := by
    ext ⟨a, b⟩ ⟨c, y⟩
    simp [wordKron, wordSnoc]
  rw [h, wordPairMul, submatrix_mul_equiv]

/-- The pair multiplication after `A ⊗ₖ B` for one-letter `A` and `B` is `m * wordKron A B`,
    reindexed by two-letter coordinates. -/
theorem wordPairMul_mul_kronecker_wordOne (m : Matrix (wordOf X w) (wordOf X (w ++ w)) ℂ) {s t : σ}
    (A : Matrix (wordOf X w) (wordOf X [s]) ℂ) (B : Matrix (wordOf X w) (wordOf X [t]) ℂ) :
    wordPairMul m * (A.submatrix id (wordOne X s).symm ⊗ₖ B.submatrix id (wordOne X t).symm) =
      (m * wordKron A B).submatrix id (wordTwo X s t).symm := by
  have h : A.submatrix id (wordOne X s).symm ⊗ₖ B.submatrix id (wordOne X t).symm =
      (wordKron A B).submatrix (wordAppend X w w).symm (wordTwo X s t).symm := by
    ext ⟨a, b⟩ ⟨c, y⟩
    simp only [wordKron, submatrix_apply, kroneckerMap_apply, Equiv.apply_symm_apply, id]
    rfl
  rw [h, wordPairMul, submatrix_mul_equiv]

end WordColumns

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords)

/-- The matrix of a finite sum of code diagrams. -/
theorem mat_sum {ι : Type} (s : Finset ι) {u u' : List σ} (f : ι → ((⟨u⟩ : F.Diag) ⟶ ⟨u'⟩)) :
    mat (∑ i ∈ s, f i) = ∑ i ∈ s, mat (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl

namespace Coords

/-! ### The slot embeddings and the merges of the points -/

/-- The slot embedding of the code of a sort at the place of a point in the frame word. -/
def frameEmb (s : σ) (x : C.X s) : (⟨[s]⟩ : F.Diag) ⟶ ⟨C.frameWord⟩ :=
  F.slotEmb C.frameWord (C.framePos ⟨s, x⟩) s (C.frameWord_get ⟨s, x⟩)

/-- The merge of the code of a sort into the place of a point in the frame word. -/
def frameMerge (s : σ) (x : C.X s) : (⟨C.frameWord ++ [s]⟩ : F.Diag) ⟶ ⟨C.frameWord⟩ :=
  F.mergeAt C.frameWord (C.framePos ⟨s, x⟩) s (C.frameWord_get ⟨s, x⟩)

/-- **The slot embedding of a point** (Lemma 13.19, `γ_x`), on the points of the code of its sort. -/
def gmat (s : σ) (x : C.X s) : Matrix C.frameCode.H (F.code s).H ℂ :=
  (mat (C.frameEmb s x)).submatrix id (wordOne (fun t => (F.code t).H) s).symm

/-- **The merge of a point** (Lemma 13.19, `β_x = m(I ⊗ γ_x)`), on the pairs of a point of the frame and a point of the
code of its sort. -/
def merge (s : σ) (x : C.X s) : Matrix C.frameCode.H (C.frameCode.H × (F.code s).H) ℂ :=
  (mat (C.frameMerge s x)).submatrix id (wordSnoc (fun t => (F.code t).H) C.frameWord s).symm

/-- The matrix of the frame merge is the matrix of the regular word multiplication times the word
    Kronecker product of the identity with the slot embedding. -/
theorem mat_frameMerge (s : σ) (x : C.X s) :
    mat (C.frameMerge s x) = mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord) *
      wordKron (1 : Matrix (F.word C.frameWord) (F.word C.frameWord) ℂ) (mat (C.frameEmb s x)) :=
  (F.regularFrob C.frameWord).word_frob.mul_wordKron_left (mat (C.frameEmb s x))

/-- **The merge is the product with the slot embedding** (Lemma 13.19, `β_x = m(I ⊗ γ_x)`). -/
theorem merge_eq (s : σ) (x : C.X s) :
    C.merge s x = C.frameCode.m * ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ C.gmat s x) := by
  have e := wordPairMul_mul_one_kronecker_wordOne (mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord))
    (mat (C.frameEmb s x))
  rw [← C.mat_frameMerge s x] at e
  exact e.symm

/-- The frame embedding absorbs the projection generator. -/
theorem frameEmb_mul_projGen (s : σ) (x : C.X s) : mat (C.frameEmb s x) * F.projGen s = mat (C.frameEmb s x) := by
  rw [← F.wordProj_single]
  exact F.mul_wordProj (mat_isDiagram _)

/-- The product of the regular frame after two slot embeddings side by side. -/
theorem wordPairMul_mul_kronecker_mat {s t : σ} (f : (⟨[s]⟩ : F.Diag) ⟶ ⟨C.frameWord⟩)
    (g : (⟨[t]⟩ : F.Diag) ⟶ ⟨C.frameWord⟩) :
    wordPairMul (mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord)) *
      ((mat f).submatrix id (wordOne (fun u => (F.code u).H) s).symm ⊗ₖ
        (mat g).submatrix id (wordOne (fun u => (F.code u).H) t).symm) =
      (mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord) * mat (F.pairOf f g)).submatrix id
        (wordTwo (fun u => (F.code u).H) s t).symm :=
  wordPairMul_mul_kronecker_wordOne _ (mat f) (mat g)

/-- The slot embedding of a point reads the code on its support. -/
theorem gmat_mul_P (s : σ) (x : C.X s) : C.gmat s x * (F.code s).P = C.gmat s x := by
  have hP : (F.code s).P = (F.projGen s).submatrix (wordOne (fun t => (F.code t).H) s).symm
      (wordOne (fun t => (F.code t).H) s).symm := by
    rw [projGen, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  show (mat (C.frameEmb s x)).submatrix id (wordOne (fun t => (F.code t).H) s).symm * (F.code s).P =
    (mat (C.frameEmb s x)).submatrix id (wordOne (fun t => (F.code t).H) s).symm
  rw [hP, submatrix_mul_equiv, C.frameEmb_mul_projGen s x]

/-- **The slot embedding of a point is unital** (Lemma 13.19). -/
theorem gmat_mul_unit (s : σ) (x : C.X s) : C.gmat s x * (F.code s).η = C.frameCode.η := by
  have e : mat (C.frameEmb s x) * F.unitGen s = mat (F.wordUnit C.frameWord ≫ F.injProj C.frameWord) :=
    congrArg mat (F.unit_slotEmb C.frameWord (C.framePos ⟨s, x⟩) s (C.frameWord_get ⟨s, x⟩))
  rw [F.unitGen_eq] at e
  have hη : (F.code s).η = ((F.code s).η.submatrix (wordOne (fun t => (F.code t).H) s) id).submatrix
      (wordOne (fun t => (F.code t).H) s).symm id := by
    rw [submatrix_submatrix, Equiv.self_comp_symm, Function.comp_id, submatrix_id_id]
  show (mat (C.frameEmb s x)).submatrix id (wordOne (fun t => (F.code t).H) s).symm * (F.code s).η =
    mat (F.wordUnit C.frameWord ≫ F.injProj C.frameWord)
  rw [hη, submatrix_mul_equiv]
  exact e

/-- **The slot embedding of a point is multiplicative** (Lemma 13.19). -/
theorem gmat_mul_mul (s : σ) (x : C.X s) :
    C.gmat s x * (F.code s).m = C.frameCode.m * (C.gmat s x ⊗ₖ C.gmat s x) := by
  have e : mat (C.frameEmb s x) * mat (F.mulS s) =
      mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord) * mat (F.pairOf (C.frameEmb s x) (C.frameEmb s x)) :=
    congrArg mat (F.mulS_slotEmb C.frameWord (C.framePos ⟨s, x⟩) s (C.frameWord_get ⟨s, x⟩))
  have hmul : mat (F.mulS s) = (F.code s).m.submatrix (wordOne (fun t => (F.code t).H) s)
      (wordTwo (fun t => (F.code t).H) s s) := F.mulGen_eq s
  rw [hmul] at e
  have hm : (F.code s).m = ((F.code s).m.submatrix (wordOne (fun t => (F.code t).H) s)
      (wordTwo (fun t => (F.code t).H) s s)).submatrix (wordOne (fun t => (F.code t).H) s).symm
        (wordTwo (fun t => (F.code t).H) s s).symm := by
    rw [submatrix_submatrix, Equiv.self_comp_symm, Equiv.self_comp_symm, submatrix_id_id]
  show (mat (C.frameEmb s x)).submatrix id (wordOne (fun t => (F.code t).H) s).symm * (F.code s).m = _
  rw [hm, submatrix_mul_equiv, e]
  exact (C.wordPairMul_mul_kronecker_mat (C.frameEmb s x) (C.frameEmb s x)).symm

/-- **The slot embeddings at two places commute through the crossing of their codes** (Lemma 13.19: the merges
turn every code crossing into exchange of copies). -/
theorem mul_kronecker_gmat_mul_T (s t : σ) (x : C.X s) (y : C.X t) :
    C.frameCode.m * (C.gmat t y ⊗ₖ C.gmat s x) * F.T s t = C.frameCode.m * (C.gmat s x ⊗ₖ C.gmat t y) := by
  have e : mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord) * mat (F.pairOf (C.frameEmb t y) (C.frameEmb s x)) *
      mat (F.symS s t) =
      mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord) * mat (F.pairOf (C.frameEmb s x) (C.frameEmb t y)) :=
    congrArg mat (F.symS_slotEmb C.frameWord (C.framePos ⟨s, x⟩) (C.framePos ⟨t, y⟩) s t
      (C.frameWord_get ⟨s, x⟩) (C.frameWord_get ⟨t, y⟩))
  have hX : F.T s t * ((F.code s).P ⊗ₖ (F.code t).P) = (mat (F.symS s t)).submatrix
      (wordTwo (fun u => (F.code u).H) t s).symm (wordTwo (fun u => (F.code u).H) s t).symm := by
    show _ = (F.crossGen s t).submatrix _ _
    rw [crossGen, submatrix_submatrix, Equiv.self_comp_symm, Equiv.self_comp_symm, submatrix_id_id]
  have hT : (C.gmat t y ⊗ₖ C.gmat s x) * (F.T s t * ((F.code s).P ⊗ₖ (F.code t).P)) =
      (C.gmat t y ⊗ₖ C.gmat s x) * F.T s t := by
    rw [F.T_support, ← Matrix.mul_assoc, ← mul_kronecker_mul, C.gmat_mul_P, C.gmat_mul_P]
  rw [Matrix.mul_assoc, ← hT, ← Matrix.mul_assoc]
  show wordPairMul (mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord)) *
      ((mat (C.frameEmb t y)).submatrix id (wordOne (fun u => (F.code u).H) t).symm ⊗ₖ
        (mat (C.frameEmb s x)).submatrix id (wordOne (fun u => (F.code u).H) s).symm) *
      (F.T s t * ((F.code s).P ⊗ₖ (F.code t).P)) =
    wordPairMul (mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord)) *
      ((mat (C.frameEmb s x)).submatrix id (wordOne (fun u => (F.code u).H) s).symm ⊗ₖ
        (mat (C.frameEmb t y)).submatrix id (wordOne (fun u => (F.code u).H) t).symm)
  rw [C.wordPairMul_mul_kronecker_mat, C.wordPairMul_mul_kronecker_mat, hX, submatrix_mul_equiv, e]

/-- **The merges into two places are orthogonal** (Lemma 13.19). -/
theorem merge_mul_conjTranspose (s : σ) (x x' : C.X s) :
    C.merge s x * (C.merge s x')ᴴ = if x = x' then C.frameCode.P else 0 := by
  have e := congrArg mat (F.mergeAt_orth C.frameWord s (C.framePos ⟨s, x⟩) (C.framePos ⟨s, x'⟩)
    (C.frameWord_get ⟨s, x⟩) (C.frameWord_get ⟨s, x'⟩))
  have hm : C.merge s x * (C.merge s x')ᴴ = mat (C.frameMerge s x) * (mat (C.frameMerge s x'))ᴴ := by
    show (mat (C.frameMerge s x)).submatrix id (wordSnoc (fun t => (F.code t).H) C.frameWord s).symm *
        ((mat (C.frameMerge s x')).submatrix id (wordSnoc (fun t => (F.code t).H) C.frameWord s).symm)ᴴ = _
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  rw [hm]
  refine e.trans ?_
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (eq_of_heq (Sigma.mk.inj (C.framePos.injective h1)).2) h2
  · exact absurd (by rw [h2]) h1
  · rfl

/-- **The merges into the places of a sort are complete** (Lemma 13.19: the opened code is `n_s`
copies of the frame). -/
theorem sum_conjTranspose_merge_mul (s : σ) :
    ∑ x, (C.merge s x)ᴴ * C.merge s x = C.frameCode.P ⊗ₖ (F.code s).P := by
  have e : ∑ x, (mat (C.frameMerge s x))ᴴ * mat (C.frameMerge s x) =
      wordKron (mat (F.injProj C.frameWord)) (F.wordProj [s]) := by
    have e0 := congrArg mat (F.mergeAt_complete C s)
    rw [mat_sum] at e0
    exact e0
  rw [F.wordProj_single] at e
  show ∑ x, ((mat (C.frameMerge s x)).submatrix id (wordSnoc (fun t => (F.code t).H) C.frameWord s).symm)ᴴ *
      (mat (C.frameMerge s x)).submatrix id (wordSnoc (fun t => (F.code t).H) C.frameWord s).symm =
    mat (F.injProj C.frameWord) ⊗ₖ (F.code s).P
  simp only [submatrix_conjTranspose_mul]
  rw [sum_submatrix, e]
  ext ⟨b, y⟩ ⟨b', y'⟩
  simp only [wordKron, wordSnoc, projGen, submatrix_apply, kroneckerMap_apply, Equiv.symm_trans_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.apply_symm_apply, Prod.map, Equiv.refl_symm,
    Equiv.refl_apply]

/-- **The frame product respects the support.** -/
theorem mulIn : C.frameCode.m * (C.frameCode.P ⊗ₖ C.frameCode.P) = C.frameCode.P * C.frameCode.m := by
  rw [C.frameCode.mul_input, C.frameCode.supp.output]

/-- The frame projection fixes the merges. -/
theorem P_mul_merge (s : σ) (x : C.X s) : C.frameCode.P * C.merge s x = C.merge s x := by
  rw [C.merge_eq, ← Matrix.mul_assoc, C.frameCode.supp.output]

/-- The merges absorb the frame projection on the first factor. -/
theorem merge_mul_P_kron (s : σ) (x : C.X s) :
    C.merge s x * (C.frameCode.P ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) = C.merge s x := by
  rw [C.merge_eq, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [show C.frameCode.P ⊗ₖ C.gmat s x = (C.frameCode.P ⊗ₖ (1 : Matrix C.frameCode.H C.frameCode.H ℂ)) *
      ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ C.gmat s x) by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], ← Matrix.mul_assoc, C.frameCode.supp.left_input]

/-- The slice of a merge at `h` is a right multiplication. -/
theorem merge_submatrix (s : σ) (h : (F.code s).H) (x : C.X s) :
    (C.merge s x).submatrix id (fun c => (c, h)) = C.frameCode.rmul (colAt (C.gmat s x) h) := by
  rw [FrobCode.rmul_colAt, C.merge_eq]

/-! ### The frame in the coordinates of a resolution -/

/-- **The product of the regular frame in coordinates of its support.** -/
def compMul {k : ℕ} (ι : Matrix C.frameCode.H (Fin k) ℂ) : Matrix (Fin k) (Fin k × Fin k) ℂ :=
  ιᴴ * C.frameCode.m * (ι ⊗ₖ ι)

/-- **The unit of the regular frame in coordinates of its support.** -/
def compUnit {k : ℕ} (ι : Matrix C.frameCode.H (Fin k) ℂ) : Matrix (Fin k) Unit ℂ := ιᴴ * C.frameCode.η

namespace FrameResolution

variable {C} {k : ℕ} (R : C.FrameResolution k)

/-- **The regular frame is a special dagger Frobenius algebra in the coordinates of a resolution** (Section 13). -/
theorem frobenius : SpecialDaggerFrobeniusMatrix (C.compMul R.ι) (C.compUnit R.ι) 1 :=
  SymPlGH.Evaluation.Frames.specialDaggerFrobeniusMatrix_compress _ _ _ C.frameCode.frob C.frameCode.supp.output
    C.frameCode.mul_input C.frameCode.supp.unitSupport R.ι R.iso R.range

/-- The compressed multiplication and unit of the resolution form a supported unital product. -/
theorem supported : SupportedUnitalProduct 1 (C.compMul R.ι) (C.compUnit R.ι) where
  output := Matrix.one_mul _
  left_input := by rw [Matrix.one_kronecker_one, Matrix.mul_one]
  right_input := by rw [Matrix.one_kronecker_one, Matrix.mul_one]
  unitSupport := Matrix.one_mul _
  leftUnit := R.frobenius.leftUnit
  rightUnit := R.frobenius.rightUnit
  assoc := R.frobenius.assoc

/-- **The slot reader of a point at a point of its code** (Lemma 13.19): the merge of the point, read in the
coordinates of the resolution at the point of the code. -/
def z (s : σ) (h : (F.code s).H) (x : C.X s) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun a b => (R.ιᴴ * C.merge s x * (R.ι ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ))) a (b, h)

/-- The right multiplication by a vector of the frame, in the coordinates of the resolution. -/
def zv (a : Matrix C.frameCode.H Unit ℂ) : Matrix (Fin k) (Fin k) ℂ := R.ιᴴ * C.frameCode.rmul a * R.ι

/-- The slot reader at `(s, h, x)` is the vector reader of the corresponding column. -/
theorem z_eq_zv (s : σ) (h : (F.code s).H) (x : C.X s) : R.z s h x = R.zv (colAt (C.gmat s x) h) := by
  ext a b
  rw [z, of_apply, mul_kronecker_one_apply, zv, ← C.merge_submatrix s h x]
  rfl

/-- The vector reader of the frame unit is the identity. -/
theorem zv_unit : R.zv C.frameCode.η = 1 := by
  rw [zv, FrobCode.rmul_unit, ← R.range, ← Matrix.mul_assoc, R.iso, Matrix.one_mul, R.iso]

/-- The vector readers multiply through the frame product. -/
theorem zv_mul_zv (a b : Matrix C.frameCode.H Unit ℂ) :
    R.zv a * R.zv b = R.zv (C.frameCode.m * C.frameCode.prodVec b a) := by
  rw [zv, zv, zv, ← C.frameCode.rmul_mul_rmul b a]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R.ι R.ιᴴ, R.range, ← Matrix.mul_assoc C.frameCode.P, C.frameCode.P_mul_rmul]

/-- The vector reader is linear. -/
theorem sum_smul_zv {ι' : Type} [Fintype ι'] (c : ι' → ℂ) (a : ι' → Matrix C.frameCode.H Unit ℂ) :
    ∑ i, c i • R.zv (a i) = R.zv (∑ i, c i • a i) := by
  simp only [zv, ← C.frameCode.sum_smul_rmul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **The unit law of the slot readers** (Lemma 13.19: the merges intertwine the units). -/
theorem sum_unit_smul_z (s : σ) (x : C.X s) : ∑ h, (F.code s).η h () • R.z s h x = 1 := by
  simp only [R.z_eq_zv]
  rw [R.sum_smul_zv, sum_smul_colAt, C.gmat_mul_unit, colAt_unit, R.zv_unit]

/-- **The product law of the slot readers** (Lemma 13.19: the merges intertwine the products). -/
theorem sum_mul_smul_z (s : σ) (h h' : (F.code s).H) (x : C.X s) :
    ∑ g, (F.code s).m g (h, h') • R.z s g x = R.z s h' x * R.z s h x := by
  simp only [R.z_eq_zv]
  rw [R.sum_smul_zv, sum_smul_colAt, C.gmat_mul_mul, ← mul_colAt, ← C.frameCode.prodVec_colAt, R.zv_mul_zv]

/-- **The crossing law of the slot readers** (Lemma 13.19: the merges turn every code crossing into exchange of
copies). -/
theorem sum_cross_smul_z (s t : σ) (h : (F.code s).H) (h' : (F.code t).H) (x : C.X s) (y : C.X t) :
    ∑ g : (F.code t).H × (F.code s).H, F.T s t g (h, h') • (R.z s g.2 x * R.z t g.1 y) =
      R.z t h' y * R.z s h x := by
  simp only [R.z_eq_zv, R.zv_mul_zv, C.frameCode.prodVec_colAt, Prod.mk.eta, mul_colAt]
  rw [R.sum_smul_zv, sum_smul_colAt, C.mul_kronecker_gmat_mul_T]

/-- **The slot readers of two places are orthogonal** (Lemma 13.19). -/
theorem sum_z_mul_conjTranspose (s : σ) (x x' : C.X s) :
    ∑ h, R.z s h x * (R.z s h x')ᴴ = if x = x' then 1 else 0 := by
  have hz : ∀ x₀ h, R.z s h x₀ = Matrix.of fun a b =>
      (R.ιᴴ * C.merge s x₀ * (R.ι ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ))) a (b, h) := fun _ _ => rfl
  simp only [hz]
  rw [sum_slice_mul_conjTranspose]
  have hk : (R.ι ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) *
      (R.ι ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ))ᴴ =
      C.frameCode.P ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, R.range, Matrix.mul_one]
  calc R.ιᴴ * C.merge s x * (R.ι ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) *
        (R.ιᴴ * C.merge s x' * (R.ι ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)))ᴴ
      = R.ιᴴ * (C.merge s x * ((R.ι ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) *
          (R.ι ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ))ᴴ)) * (C.merge s x')ᴴ * R.ι := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = R.ιᴴ * (C.merge s x * (C.merge s x')ᴴ) * R.ι := by
        rw [hk, C.merge_mul_P_kron]
        simp only [Matrix.mul_assoc]
    _ = if x = x' then 1 else 0 := by
        rw [C.merge_mul_conjTranspose]
        split_ifs
        · rw [← R.range, ← Matrix.mul_assoc, R.iso, Matrix.one_mul, R.iso]
        · rw [Matrix.mul_zero, Matrix.zero_mul]

/-- **The slot readers of a point of the code are complete over the places** (Lemma 13.19). -/
theorem sum_conjTranspose_z_mul (s : σ) (h h' : (F.code s).H) :
    ∑ x, (R.z s h x)ᴴ * R.z s h' x = (F.code s).P h h' • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  have h1 : ∀ x, (R.ιᴴ * C.merge s x * (R.ι ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)))ᴴ *
      (R.ιᴴ * C.merge s x * (R.ι ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ))) =
      (R.ι ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ))ᴴ * ((C.merge s x)ᴴ * C.merge s x) *
        (R.ι ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) := by
    intro x
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    calc _ = (R.ι ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ))ᴴ *
          ((C.merge s x)ᴴ * ((R.ι * R.ιᴴ) * C.merge s x)) *
            (R.ι ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [R.range, C.P_mul_merge]
  have hA : ∑ x, (R.ιᴴ * C.merge s x * (R.ι ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)))ᴴ *
      (R.ιᴴ * C.merge s x * (R.ι ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ))) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (F.code s).P := by
    simp only [h1]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, C.sum_conjTranspose_merge_mul, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← R.range,
      ← Matrix.mul_assoc, R.iso, Matrix.one_mul, R.iso]
  have hz : ∀ x₀ (h₀ : (F.code s).H), R.z s h₀ x₀ = Matrix.of fun a b =>
      (R.ιᴴ * C.merge s x₀ * (R.ι ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ))) a (b, h₀) := fun _ _ => rfl
  simp only [hz, slice_conjTranspose_mul]
  ext b b'
  have key := congrFun (congrFun hA (b, h)) (b', h')
  rw [Matrix.sum_apply] at key
  rw [Matrix.sum_apply]
  simp only [of_apply]
  rw [key]
  simp [Matrix.smul_apply, mul_comm]

end FrameResolution

end Coords

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
