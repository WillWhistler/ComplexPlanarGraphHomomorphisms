module

public import SymPlGH.Paper.Section15PiecesLiftCrossWords

/-!
# The passages of two words of lifts are symmetric, at the family of Lemma 15.67(a)

The passages of two words of bundles through one another are inverse, `c_{V,U} c_{U,V} = 1`, and the opposite
passage is the adjoint. The passage of a concatenation through a word is the passage of the two words, one after the
other (`wordCross_append_zPass`, the hexagon in the second argument), and the passage of a bundle back through a word
undoes its passage (`wordCross_single_bundleWordCross`, from `R̲_{Y,X} R̲_{X,Y} = 1`).

* `bundleWordCross_append_zPass`, `wordCross_append_zPass`: the hexagons in the second argument;
* `wordCross_symm`: `c_{V,U} c_{U,V} = 1` for the bundles of two words;
* `liftWordCross_symm`, `liftWordCross_conjTranspose`: **the passages of two words of lifts are symmetric**,
  `c_{V,U} c_{U,V} = 1`, and `c_{U,V}^* = c_{V,U}`.

Paper: Lemmas 15.57, 15.67 and 15.75 (eq. 15.liftsymm).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15Steps.StrandPass
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "wC" => wordCross M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bWC" => bundleWordCross M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "wA" => wordAppend M xfer roots conj keep positive d hpc

/-! ### The passage of a concatenation through a word -/

section Hexagon

/-- The passage of a bundle through a word with a first letter: through the letter, then through the rest. -/
theorem bundleWordCross_cons_zPass (B Cc : LiftObj M xfer roots conj keep positive d hpc)
    (V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    bWC B (Cc :: V) = zPass (bundleCross M xfer roots conj keep positive d B Cc) (bWC B V) := rfl

/-- **The passage of a concatenation through a bundle** is the passage of the two words, one after the other. -/
theorem bundleWordCross_append_zPass (Cc : LiftObj M xfer roots conj keep positive d hpc) :
    ∀ U W : List (LiftObj M xfer roots conj keep positive d hpc),
      bWC Cc (U ++ W) = reindexZ (wA U W) (zPass (bWC Cc U) (bWC Cc W))
  | [], W => by
    ext ⟨w, c⟩ ⟨c', w'⟩
    rw [reindexZ_apply]
    change bWC Cc W (w, c) (c', w') = zPass (bWC Cc []) (bWC Cc W) (((), w), c) (c', ((), w'))
    rw [zPass_apply]
    simp [bundleWordCross, Matrix.of_apply, mul_ite, Finset.sum_ite_eq']
  | B :: U, W => by
    change bWC Cc (B :: (U ++ W)) = _
    rw [bundleWordCross_cons_zPass M xfer roots conj keep positive d hpc Cc B (U ++ W),
      bundleWordCross_append_zPass Cc U W, zPass_reindex_right,
      bundleWordCross_cons_zPass M xfer roots conj keep positive d hpc Cc B U, zPass_assoc, reindexZ_trans]
    congr 1

/-- The passage of the empty word through a word. -/
theorem wordCross_nil_right : ∀ V : List (LiftObj M xfer roots conj keep positive d hpc),
    wC V [] = Matrix.of fun p r => if p.2 = r.1 then 1 else 0
  | [] => by
    ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    rfl
  | Cc :: V => by
    ext ⟨⟨⟩, c, v⟩ ⟨⟨c', v'⟩, ⟨⟩⟩
    rw [wordCross_cons_prodPass, prodPass_apply, wordCross_nil_right V]
    simp only [bundleWordCross, Matrix.of_apply, sum_wordL_nil,
      wordL_cons_mk_eq M xfer roots conj keep positive d hpc Cc V c c' v v', ite_mul, one_mul, zero_mul, ite_and]

/-- **The hexagon in the second argument**: the passage of a concatenation through a word is the passage of the two
words, one after the other. -/
theorem wordCross_append_zPass : ∀ V U W : List (LiftObj M xfer roots conj keep positive d hpc),
    wC V (U ++ W) = reindexZ (wA U W) (zPass (wC V U) (wC V W))
  | [], U, W => by
    ext ⟨x, ⟨⟩⟩ ⟨⟨⟩, x'⟩
    obtain ⟨⟨u, w⟩, rfl⟩ := (wA U W).symm.surjective x
    obtain ⟨⟨u', w'⟩, rfl⟩ := (wA U W).symm.surjective x'
    rw [reindexZ_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, zPass_apply]
    simp only [wordCross, Matrix.of_apply, sum_wordL_nil, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, mul_ite,
      mul_one, mul_zero]
    by_cases hu : u = u' <;> by_cases hw : w = w' <;> simp [hu, hw]
  | Cc :: V, U, W => by
    rw [wordCross_cons_prodPass M xfer roots conj keep positive d hpc Cc V (U ++ W),
      bundleWordCross_append_zPass M xfer roots conj keep positive d hpc Cc U W, wordCross_append_zPass V U W,
      prodPass_reindexZ, prodPass_zPass]
    rfl

end Hexagon

/-! ### The passages of two words are inverse -/

section Symm

theorem card_wordL_nil : Fintype.card (wordL M xfer roots conj keep positive d hpc []) = 1 := rfl

/-- The coordinates of a bundle as those of its one-letter word. -/
def wordLetterEquiv (B : LiftObj M xfer roots conj keep positive d hpc) :
    B.L ≃ wordL M xfer roots conj keep positive d hpc [B] where
  toFun x := (x, ())
  invFun p := p.1
  left_inv _ := rfl
  right_inv := fun ⟨_, ⟨⟩⟩ => rfl

/-- The passage of a bundle through a one-letter word is the passage of the two bundles. -/
theorem reindexZ_bundleWordCross_single (B Cc : LiftObj M xfer roots conj keep positive d hpc) :
    reindexZ (wordLetterEquiv M xfer roots conj keep positive d hpc B) (bWC Cc [B]) =
      bundleCross M xfer roots conj keep positive d Cc B := by
  ext ⟨x, c⟩ ⟨c', x'⟩
  exact bundleWordCross_single_apply M xfer roots conj keep positive d hpc B Cc x c c' x'

include lxfer in
/-- **The passage of a one-letter word back through a word undoes the passage of the bundle through it.** -/
theorem wordCross_single_bundleWordCross (B : LiftObj M xfer roots conj keep positive d hpc) :
    ∀ V : List (LiftObj M xfer roots conj keep positive d hpc),
      reindexZ (wordLetterEquiv M xfer roots conj keep positive d hpc B) (wC V [B]) * bWC B V = 1
  | [] => by
    ext ⟨x, ⟨⟩⟩ ⟨x', ⟨⟩⟩
    simp [Matrix.mul_apply, Fintype.sum_prod_type, reindexZ_apply, wordCross, bundleWordCross, Matrix.of_apply,
      sum_wordL_nil, Matrix.one_apply, card_wordL_nil]
  | Cc :: V => by
    rw [wordCross_cons_prodPass, ← prodPass_reindexZ, reindexZ_bundleWordCross_single,
      bundleWordCross_cons_zPass]
    exact prodPass_mul_zPass (Corner.bundleCross_inverse M xfer roots conj keep positive d B Cc lxfer)
      (wordCross_single_bundleWordCross B V)

include lxfer in
/-- **The passages of two words of bundles are inverse**: `c_{V,U} c_{U,V} = 1`. -/
theorem wordCross_symm : ∀ U V : List (LiftObj M xfer roots conj keep positive d hpc), wC V U * wC U V = 1
  | [], V => by
    rw [wordCross_nil_right]
    ext ⟨⟨⟩, v⟩ ⟨⟨⟩, v'⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, wordCross, Matrix.of_apply, sum_wordL_nil, Matrix.one_apply,
      Prod.mk.injEq, true_and, and_true, mul_ite, mul_one, mul_zero]
    by_cases hv : v = v' <;> simp [hv]
  | B :: U, V => by
    have h := wordCross_append_zPass M xfer roots conj keep positive d hpc V [B] U
    have e : wA [B] U = Equiv.prodCongr (wordLetterEquiv M xfer roots conj keep positive d hpc B) (Equiv.refl _) := by
      ext ⟨x, u⟩ <;> rfl
    rw [e, ← zPass_reindex_left] at h
    have h' : wC V (B :: U) = zPass (reindexZ (wordLetterEquiv M xfer roots conj keep positive d hpc B) (wC V [B]))
        (wC V U) := h
    rw [h']
    exact zPass_mul_prodPass (wordCross_single_bundleWordCross M xfer roots conj keep positive d lxfer hpc B V)
      (wordCross_symm U V)

end Symm

/-! ### The passages of two words of lifts -/

section Lift

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}

include lxfer in
/-- **The passages of two words of lifts are symmetric** (eq. 15.liftsymm): `c_{V,U} c_{U,V} = 1`. -/
theorem liftWordCross_symm (U V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    liftWordCross M xfer roots conj keep positive d hpc (k := k) V U *
        liftWordCross M xfer roots conj keep positive d hpc (k := k) U V = 1 := by
  rw [liftWordCross_eq, liftWordCross_eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.submatrix_mul_equiv,
    wordCross_symm M xfer roots conj keep positive d lxfer hpc U V, Matrix.submatrix_one_equiv,
    Matrix.one_kronecker_one]

include lxfer in
/-- **The opposite passage of two words of lifts is the adjoint**: `c_{U,V}^* = c_{V,U}`. -/
theorem liftWordCross_conjTranspose (U V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    (liftWordCross M xfer roots conj keep positive d hpc (k := k) U V)ᴴ =
      liftWordCross M xfer roots conj keep positive d hpc (k := k) V U := by
  have hu := (liftWordCross_unitary M xfer roots conj keep positive d lxfer hpc (k := k) U V).2
  calc (liftWordCross M xfer roots conj keep positive d hpc (k := k) U V)ᴴ
      = (liftWordCross M xfer roots conj keep positive d hpc (k := k) V U *
          liftWordCross M xfer roots conj keep positive d hpc (k := k) U V) *
          (liftWordCross M xfer roots conj keep positive d hpc (k := k) U V)ᴴ := by
        rw [liftWordCross_symm M xfer roots conj keep positive d lxfer hpc U V, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, hu, Matrix.mul_one]

end Lift

end SymPlGH.Paper.Section15Steps
