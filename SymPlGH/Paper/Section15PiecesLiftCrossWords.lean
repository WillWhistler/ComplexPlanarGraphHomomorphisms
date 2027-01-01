module

public import SymPlGH.Paper.Section15PiecesLiftCross
public import SymPlGH.Paper.Section15PiecesLiftCrossPass

/-!
# The passages of two words of lifts are maps of the lifts, at the family of Lemma 15.67(a)

The passage `c_{U,V}` of the lifts of two words of bundles is passed by the lift of every object `Z` of grade zero:
`c_{V U, Z} (c_{U,V} ⊗_𝒩 1_Z) = (1_Z ⊗_𝒩 c_{U,V}) c_{U V, Z}`. The passage of `Z` through a word is the passage through
its letters one after the other (`wordCross_append_prodPass`, the hexagon); the passages of two bundles are passed by
it (the Yang–Baxter relation of three bundles, Lemma 15.57), hence so are the passages of a bundle through a word
and of two words (`wordCross_passed`).

* `wordCross_append_prodPass`: the passage through a concatenation is the passage through the two words;
* `bundleCross_passed`, `bundleWordCross_passed`, `wordCross_passed`, `wordCross_append_passed`: the passages of
  bundles and of words are passed by the passage of every bundle;
* `liftWordCross_pass_of_passed`: a map passed by the bundle of `Z` is passed by the lift of `Z`;
* `liftWordCross_passed`, `isWordLiftMap_liftWordCross`: **the passage of two words of lifts is a map of the lifts.**

Paper: Lemmas 15.57, 15.67, 15.71 and 15.75.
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

/-! ### The passage through a concatenation -/

section Hexagon

/-- The passage of a word with a first letter is the passage of the letter, then of the rest. -/
theorem wordCross_cons_prodPass (B : LiftObj M xfer roots conj keep positive d hpc)
    (U V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    wC (B :: U) V = prodPass (bWC B V) (wC U V) := rfl

/-- **The hexagon**: the passage of a word through a concatenation is the passage through the two words, one after
the other. -/
theorem wordCross_append_prodPass (V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    ∀ U W : List (LiftObj M xfer roots conj keep positive d hpc),
      wC (U ++ W) V = reindexPass (wA U W) (prodPass (wC U V) (wC W V))
  | [], W => by
    ext ⟨v, w⟩ ⟨w', v'⟩
    rw [reindexPass_apply]
    change wC W V (v, w) (w', v') = prodPass (wC [] V) (wC W V) (v, (), w) (((), w'), v')
    rw [prodPass_apply]
    simp [wordCross, Matrix.of_apply, ite_mul, Finset.sum_ite_eq]
  | B :: U, W => by
    change wC (B :: (U ++ W)) V = _
    rw [wordCross_cons_prodPass, wordCross_append_prodPass V U W, prodPass_reindex_right, wordCross_cons_prodPass,
      prodPass_assoc, reindexPass_trans]
    congr 1

end Hexagon

/-! ### The passages of bundles and of words are passed by every bundle -/

section Passed

variable (Z : LiftObj M xfer roots conj keep positive d hpc)

/-- The entries of the passage of a bundle through a one-letter word. -/
theorem bundleWordCross_single_apply (B : LiftObj M xfer roots conj keep positive d hpc) (z : Z.L) (x x' : B.L)
    (z' : Z.L) :
    bWC B [Z] ((z, ()), x) (x', (z', ())) = bundleCross M xfer roots conj keep positive d B Z (z, x) (x', z') := by
  simp [bundleWordCross, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

include lxfer in
/-- **The passage of two bundles is passed by the passage of a third** (the Yang–Baxter relation of three bundles,
Lemma 15.57). -/
theorem bundleCross_passed (B C : LiftObj M xfer roots conj keep positive d hpc) :
    Passed (prodPass (bWC B [Z]) (bWC C [Z])) (prodPass (bWC C [Z]) (bWC B [Z]))
      (bundleCross M xfer roots conj keep positive d B C) := by
  have h := bundle_yb_three M xfer roots conj keep positive d B C Z lxfer
  rintro ⟨z, ⟨⟩⟩ ⟨y, x⟩ ⟨x', y'⟩ ⟨z', ⟨⟩⟩
  have e := congrFun (congrFun h (z, y, x)) (x', y', z')
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, mul_one, one_mul, mul_zero, zero_mul,
    mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero,
    Finset.sum_mul, Finset.mul_sum, Finset.sum_ite_irrel] at e
  simp only [Fintype.sum_prod_type, prodPass_apply, sum_wordL_cons, sum_wordL_nil, bundleWordCross_single_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [e]
  conv_lhs => enter [2, r]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, p]; rw [Finset.sum_comm]
  simp only [mul_assoc]

include lxfer in
/-- **The passage of a bundle through a word is passed by the passage of a bundle.** -/
theorem bundleWordCross_passed (B : LiftObj M xfer roots conj keep positive d hpc) :
    ∀ V : List (LiftObj M xfer roots conj keep positive d hpc),
      Passed (prodPass (bWC B [Z]) (wC V [Z])) (prodPass (wC V [Z]) (bWC B [Z])) (bWC B V)
  | [] => by
    rintro ⟨z, ⟨⟩⟩ ⟨⟨⟩, x⟩ ⟨x', ⟨⟩⟩ ⟨z', ⟨⟩⟩
    simp [Fintype.sum_prod_type, prodPass_apply, sum_wordL_cons, sum_wordL_nil, bundleWordCross, wordCross,
      Matrix.of_apply, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  | Cc :: V => by
    rw [bundleWordCross]
    have h2 := ((bundleCross_passed M xfer roots conj keep positive d lxfer hpc Z B Cc).kron_one_passed (wC V [Z])).reindex
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
    rw [prodPass_assoc_symm, prodPass_assoc_symm] at h2
    have h1 := ((bundleWordCross_passed B V).one_kron_passed (bWC Cc [Z])).reindex (Equiv.refl _) (Equiv.prodAssoc _ _ _)
    rw [reindexPass_refl, ← prodPass_assoc, Equiv.coe_refl] at h1
    exact h2.mul_passed h1


include lxfer in
/-- **The passage of two words is passed by the passage of a bundle.** -/
theorem wordCross_passed : ∀ U V : List (LiftObj M xfer roots conj keep positive d hpc),
    Passed (prodPass (wC U [Z]) (wC V [Z])) (prodPass (wC V [Z]) (wC U [Z])) (wC U V)
  | [], V => by
    rintro z ⟨v', ⟨⟩⟩ ⟨⟨⟩, v⟩ z'
    simp [Fintype.sum_prod_type, prodPass_apply, sum_wordL_nil, wordCross, Matrix.of_apply, ite_mul, mul_ite,
      Finset.sum_ite_eq, Finset.sum_ite_eq']
  | B :: U, V => by
    rw [wordCross_cons_prodPass M xfer roots conj keep positive d hpc B U [Z], wordCross]
    have h2 := ((wordCross_passed U V).one_kron_passed (bWC B [Z])).reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
    rw [← prodPass_assoc, ← prodPass_assoc] at h2
    have h1 := ((bundleWordCross_passed M xfer roots conj keep positive d lxfer hpc Z B V).kron_one_passed
      (wC U [Z])).reindex (Equiv.refl _) (Equiv.prodAssoc _ _ _).symm
    rw [reindexPass_refl, prodPass_assoc_symm, Equiv.coe_refl] at h1
    exact h2.mul_passed h1

include lxfer in
/-- **The passage of two words, on the concatenations, is passed by the passage of a bundle.** -/
theorem wordCross_append_passed (U V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    Passed (wC (U ++ V) [Z]) (wC (V ++ U) [Z]) ((wC U V).submatrix (wA V U) (wA U V)) := by
  have h := (wordCross_passed M xfer roots conj keep positive d lxfer hpc Z U V).reindex (wA U V) (wA V U)
  rwa [← wordCross_append_prodPass, ← wordCross_append_prodPass] at h

end Passed

/-! ### Maps passed by a bundle are passed by its lift -/

section Lift

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k) (Z : LiftObj M xfer roots conj keep positive d hpc)

/-- `1_Z ⊗_𝒩 (1 ⊗ X)` on the coordinates of the concatenation. -/
theorem liftWordProd_single_left_one_kron' {W W' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (X : Matrix (wordL M xfer roots conj keep positive d hpc W') (wordL M xfer roots conj keep positive d hpc W) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ)
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
        ((1 : Matrix (wordL M xfer roots conj keep positive d hpc [Z]) (wordL M xfer roots conj keep positive d hpc [Z]) ℂ) ⊗ₖ
          X).submatrix (wA [Z] W') (wA [Z] W) := by
  rw [liftWordProd_single_left_one_kron]
  ext ⟨i, z, w⟩ ⟨j, z', w'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply]
  erw [wordAppend_single_apply M xfer roots conj keep positive d hpc Z W' z w,
    wordAppend_single_apply M xfer roots conj keep positive d hpc Z W z' w']
  simp only [Matrix.one_apply, wordL_cons_mk_eq M xfer roots conj keep positive d hpc Z [], wordL_nil_eq, and_true]

/-- **A map passed by the bundle of `Z` is passed by the lift of `Z`**:
`c_{W′,Z} ((1 ⊗ X) ⊗_𝒩 1_Z) = (1_Z ⊗_𝒩 (1 ⊗ X)) c_{W,Z}`. -/
theorem liftWordCross_pass_of_passed {W W' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (X : Matrix (wordL M xfer roots conj keep positive d hpc W') (wordL M xfer roots conj keep positive d hpc W) ℂ)
    (h : Passed (wC W [Z]) (wC W' [Z]) X) :
    liftWordCross M xfer roots conj keep positive d hpc (k := k) W' [Z] *
        liftWordProd M xfer roots conj keep positive d lxfer hpc R ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X)
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ)
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X) *
        liftWordCross M xfer roots conj keep positive d hpc (k := k) W [Z] := by
  rw [passed_iff] at h
  rw [liftWordCross_eq, liftWordCross_eq, liftWordProd_one_kron_one,
    liftWordProd_single_left_one_kron' M xfer roots conj keep positive d lxfer hpc R Z X,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, h]

/-- **The passage of two words of lifts is passed by the lift of every object of grade zero**:
`c_{V U, Z} (c_{U,V} ⊗_𝒩 1_Z) = (1_Z ⊗_𝒩 c_{U,V}) c_{U V, Z}`. -/
theorem liftWordCross_passed (U V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    liftWordCross M xfer roots conj keep positive d hpc (k := k) (V ++ U) [Z] *
        liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (liftWordCross M xfer roots conj keep positive d hpc (k := k) U V)
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ)
          (liftWordCross M xfer roots conj keep positive d hpc (k := k) U V) *
        liftWordCross M xfer roots conj keep positive d hpc (k := k) (U ++ V) [Z] := by
  rw [liftWordCross_eq M xfer roots conj keep positive d hpc U V]
  exact liftWordCross_pass_of_passed M xfer roots conj keep positive d lxfer hpc R Z _
    (wordCross_append_passed M xfer roots conj keep positive d lxfer hpc Z U V)

end Lift

/-- **The passage of two words of lifts is a map of the lifts** (the proof of Lemma 15.72; Lemma 15.75):
realisable, commuting with the two actions of `𝒩`, and passed by the lift of every object of grade zero. -/
theorem isWordLiftMap_liftWordCross {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
    {k : ℕ} (R : Cs.FrameResolution k) (U V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      (liftWordCross M xfer roots conj keep positive d hpc (k := k) U V) :=
  ⟨wordRealisable_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R U V,
    fun z => liftWordCross_wordLeft M xfer roots conj keep positive d lxfer hpc R U V z,
    fun w => liftWordCross_wordRight M xfer roots conj keep positive d lxfer hpc R U V w,
    fun Z => liftWordCross_passed M xfer roots conj keep positive d lxfer hpc R Z U V⟩

end SymPlGH.Paper.Section15Steps
