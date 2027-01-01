module

public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd

/-!
# The passages of two lifts are maps of the lifts, at the family of Lemma 15.67(a)

For two bundles `X̲`, `Y̲` of objects of grade zero, the passage `c_{X,Y}` of their lifts (the passage of the bundles
beside the identity of `𝒩`) is a map of the lifts: it is realisable, commutes with the two actions of `𝒩`, and is
passed by the lift of every object of grade zero (the Yang–Baxter relation of three bundles). The passages are
symmetric, `c_{Y,X} c_{X,Y} = 1`, with the opposite passage as adjoint.

* `wordCross_single_apply`, `liftWordCross_single_eq`: the passage of two one-letter words is the passage of the two
  bundles.
* `liftWordCross_single_pass`: the passage of two lifts is passed by every lift.
* `isWordLiftMap_liftWordCross_single`: **the passage of two lifts is a map of the lifts.**
* `liftWordCross_single_symm`, `liftWordCross_single_conjTranspose`: `c_{Y,X} c_{X,Y} = 1`, `c_{X,Y}^* = c_{Y,X}`.

Paper: Lemmas 15.57, 15.67, 15.71 and 15.75 (eq. 15.liftsymm).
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
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

local notation "Ls" => KindCharts.legString (shoreKindCharts M)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)


/-! ### Coordinates of short concatenations -/

section Coords

variable (B C : LiftObj M xfer roots conj keep positive d hpc) (W : List (LiftObj M xfer roots conj keep positive d hpc))

theorem wordAppend_two_apply (z : B.L) (y : C.L) (w : wordL M xfer roots conj keep positive d hpc W) :
    wordAppend M xfer roots conj keep positive d hpc ([B] ++ [C]) W (z, y, w) = ((z, y, ()), w) := rfl

theorem sum_wordL_single_append {β : Type} [AddCommMonoid β]
    (f : wordL M xfer roots conj keep positive d hpc ([B] ++ W) → β) :
    ∑ x, f x = ∑ z : B.L, ∑ u : wordL M xfer roots conj keep positive d hpc W, f (z, u) :=
  Fintype.sum_prod_type f

theorem sum_wordL_pair_append {β : Type} [AddCommMonoid β]
    (f : wordL M xfer roots conj keep positive d hpc ([B] ++ [C] ++ W) → β) :
    ∑ x, f x = ∑ z : B.L, ∑ y : C.L, ∑ u : wordL M xfer roots conj keep positive d hpc W, f (z, y, u) :=
  (Fintype.sum_prod_type f).trans (Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _)

theorem coe_wordAppend_cons (U V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    ⇑(wordAppend M xfer roots conj keep positive d hpc (B :: U) V) = fun x =>
      ((x.1, (wordAppend M xfer roots conj keep positive d hpc U V x.2).1),
        (wordAppend M xfer roots conj keep positive d hpc U V x.2).2) := rfl

theorem coe_wordAppend_single_append (U V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    ⇑(wordAppend M xfer roots conj keep positive d hpc ([B] ++ U) V) = fun x =>
      ((x.1, (wordAppend M xfer roots conj keep positive d hpc U V x.2).1),
        (wordAppend M xfer roots conj keep positive d hpc U V x.2).2) := rfl

theorem wordL_cons_mk_eq (U : List (LiftObj M xfer roots conj keep positive d hpc)) (x x' : B.L)
    (u u' : wordL M xfer roots conj keep positive d hpc U) :
    (@Eq (wordL M xfer roots conj keep positive d hpc (B :: U)) (x, u) (x', u')) = (x = x' ∧ u = u') :=
  Prod.mk.injEq _ _ _ _

theorem wordL_single_append_mk_eq (U : List (LiftObj M xfer roots conj keep positive d hpc)) (x x' : B.L)
    (u u' : wordL M xfer roots conj keep positive d hpc U) :
    (@Eq (wordL M xfer roots conj keep positive d hpc ([B] ++ U)) (x, u) (x', u')) = (x = x' ∧ u = u') :=
  Prod.mk.injEq _ _ _ _

theorem wordL_nil_append_eq (U : List (LiftObj M xfer roots conj keep positive d hpc))
    (u u' : wordL M xfer roots conj keep positive d hpc U) :
    (@Eq (wordL M xfer roots conj keep positive d hpc ([] ++ U)) u u') = (u = u') := rfl

theorem wordL_nil_eq (u v : wordL M xfer roots conj keep positive d hpc []) : (u = v) = True :=
  propext ⟨fun _ => trivial, fun _ => rfl⟩

theorem coe_wordAppend_nil (V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    ⇑(wordAppend M xfer roots conj keep positive d hpc [] V) = fun x => ((), x) := rfl

end Coords

/-! ### The passage of two one-letter words -/

section Single

variable (a b : LiftObj M xfer roots conj keep positive d hpc)

/-- **The entries of the passage of two one-letter words** are the entries of the passage of the two bundles. -/
theorem wordCross_single_apply (y : b.L) (x : a.L) (x' : a.L) (y' : b.L) :
    wordCross M xfer roots conj keep positive d hpc [a] [b] ((y, ()), (x, ())) ((x', ()), (y', ())) =
      bundleCross M xfer roots conj keep positive d a b (y, x) (x', y') := by
  simp [wordCross, bundleWordCross, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]

/-- **The passage of two one-letter words, on the concatenations**, is the passage of the two bundles beside the unit
string. -/
theorem wordCross_single_eq :
    (wordCross M xfer roots conj keep positive d hpc [a] [b]).submatrix
        (wordAppend M xfer roots conj keep positive d hpc [b] [a]) (wordAppend M xfer roots conj keep positive d hpc [a] [b]) =
      (bundleCross M xfer roots conj keep positive d a b ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
  ext ⟨y, x, ⟨⟩⟩ ⟨x', y', ⟨⟩⟩
  change wordCross M xfer roots conj keep positive d hpc [a] [b] ((y, ()), (x, ())) ((x', ()), (y', ())) = _
  rw [wordCross_single_apply]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- **The passage of two lifts of single bundles** is the passage of the bundles beside the identity of `𝒩`. -/
theorem liftWordCross_single_eq :
    liftWordCross M xfer roots conj keep positive d hpc (k := k) [a] [b] =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
        (bundleCross M xfer roots conj keep positive d a b ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
  rw [liftWordCross_eq, wordCross_single_eq]

set_option maxHeartbeats 4000000 in
/-- **The passage of two lifts is passed by the lift of every object of grade zero** (the Yang–Baxter relation of
three bundles, Lemma 15.57): `c_{Y X, Z} (c_{X,Y} ⊗_𝒩 1_Z) = (1_Z ⊗_𝒩 c_{X,Y}) c_{X Y, Z}`. -/
theorem liftWordCross_single_pass (Z : LiftObj M xfer roots conj keep positive d hpc) :
    liftWordCross M xfer roots conj keep positive d hpc (k := k) ([b] ++ [a]) [Z] *
        liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (liftWordCross M xfer roots conj keep positive d hpc (k := k) [a] [b])
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ) =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [Z]) (liftL M xfer roots conj keep positive d hpc k [Z]) ℂ)
          (liftWordCross M xfer roots conj keep positive d hpc (k := k) [a] [b]) *
        liftWordCross M xfer roots conj keep positive d hpc (k := k) ([a] ++ [b]) [Z] := by
  erw [liftWordCross_cons M xfer roots conj keep positive d lxfer hpc R b Z [a],
    liftWordCross_cons M xfer roots conj keep positive d lxfer hpc R a Z [b]]
  simp only [id]
  rw [liftWordCross_single_eq M xfer roots conj keep positive d hpc b Z,
    liftWordCross_single_eq M xfer roots conj keep positive d hpc a Z,
    liftWordCross_single_eq M xfer roots conj keep positive d hpc a b,
    liftWordProd_one_kron_one, liftWordProd_one_kron_one, liftWordProd_one_kron_one,
    liftWordProd_single_left_one_kron, liftWordProd_single_left_one_kron, liftWordProd_single_left_one_kron]
  have h := bundle_yb_three M xfer roots conj keep positive d a b Z lxfer
  ext ⟨i, z, y, x, ⟨⟩⟩ ⟨j, x', y', z', ⟨⟩⟩
  have e := congrFun (congrFun h (z, y, x)) (x', y', z')
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply] at e
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, coe_wordAppend_single_append,
    coe_wordAppend_cons, coe_wordAppend_nil, sum_wordL_pair_append, sum_wordL_single_append, sum_wordL_cons,
    sum_wordL_nil, wordL_nil_append_eq, wordL_cons_mk_eq, wordL_single_append_mk_eq, wordL_nil_eq, Prod.mk.injEq,
    and_true, true_and, ite_true, mul_one, one_mul, mul_zero, zero_mul, mul_ite, ite_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum, Finset.sum_ite_irrel]
  simp only [mul_one, one_mul, mul_zero, zero_mul, mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum, Finset.sum_ite_irrel] at e
  by_cases hij : i = j
  · subst hij
    simp only [wordL_cons_mk_eq M xfer roots conj keep positive d hpc a [], and_true, ite_true,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
    rw [e]
    conv_lhs => enter [2, r]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2, p]; rw [Finset.sum_comm]
    simp only [mul_assoc]
  · simp [hij]

/-- **The passage of two lifts is a map of the lifts** (the proof of Lemma 15.72; Lemma 15.75): realisable,
commuting with the two actions of `𝒩`, and passed by the lift of every object of grade zero. -/
theorem isWordLiftMap_liftWordCross_single :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R (U := [a] ++ [b]) (U' := [b] ++ [a])
      (liftWordCross M xfer roots conj keep positive d hpc (k := k) [a] [b]) :=
  ⟨wordRealisable_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R [a] [b],
    fun z => liftWordCross_wordLeft M xfer roots conj keep positive d lxfer hpc R [a] [b] z,
    fun w => liftWordCross_wordRight M xfer roots conj keep positive d lxfer hpc R [a] [b] w,
    fun Z => liftWordCross_single_pass M xfer roots conj keep positive d lxfer hpc R a b Z⟩

include lxfer in
/-- **The passages of two one-letter words are inverse**, on the concatenations. -/
theorem wordCross_single_symm :
    (wordCross M xfer roots conj keep positive d hpc [b] [a]).submatrix
        (wordAppend M xfer roots conj keep positive d hpc [a] [b]) (wordAppend M xfer roots conj keep positive d hpc [b] [a]) *
      (wordCross M xfer roots conj keep positive d hpc [a] [b]).submatrix
        (wordAppend M xfer roots conj keep positive d hpc [b] [a]) (wordAppend M xfer roots conj keep positive d hpc [a] [b]) =
      1 := by
  rw [wordCross_single_eq, wordCross_single_eq, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Corner.bundleCross_inverse M xfer roots conj keep positive d a b lxfer, Matrix.one_mul, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

include lxfer in
/-- **The passages of two lifts are symmetric** (eq. 15.liftsymm): `c_{Y,X} c_{X,Y} = 1`. -/
theorem liftWordCross_single_symm :
    liftWordCross M xfer roots conj keep positive d hpc (k := k) [b] [a] *
        liftWordCross M xfer roots conj keep positive d hpc (k := k) [a] [b] = 1 := by
  rw [liftWordCross_eq, liftWordCross_eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    wordCross_single_symm M xfer roots conj keep positive d lxfer hpc a b, Matrix.one_kronecker_one]

include lxfer in
/-- **The opposite passage is the adjoint**: `c_{X,Y}^* = c_{Y,X}`. -/
theorem liftWordCross_single_conjTranspose :
    (liftWordCross M xfer roots conj keep positive d hpc (k := k) [a] [b])ᴴ =
      liftWordCross M xfer roots conj keep positive d hpc (k := k) [b] [a] := by
  have hu := (liftWordCross_unitary M xfer roots conj keep positive d lxfer hpc (k := k) [a] [b]).2
  calc (liftWordCross M xfer roots conj keep positive d hpc (k := k) [a] [b])ᴴ
      = (liftWordCross M xfer roots conj keep positive d hpc (k := k) [b] [a] *
          liftWordCross M xfer roots conj keep positive d hpc (k := k) [a] [b]) *
          (liftWordCross M xfer roots conj keep positive d hpc (k := k) [a] [b])ᴴ := by
        rw [liftWordCross_single_symm M xfer roots conj keep positive d lxfer hpc a b, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, hu, Matrix.mul_one]

end Single

end SymPlGH.Paper.Section15Steps
