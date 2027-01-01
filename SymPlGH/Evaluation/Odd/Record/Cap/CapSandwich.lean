module

public import SymPlGH.Evaluation.Odd.Record.CupStates
public import SymPlGH.Evaluation.Odd.Record.ReaderAt
public import SymPlGH.Evaluation.Odd.Record.RootTermLinear
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjoint
public import SymPlGH.Evaluation.Odd.Record.Cap.CapRootGram

@[expose] public section

attribute [local simp] Function.swap

/-!
# Record maps between identities of words

Lemma 13.25 (the tensor rule), Lemma 15.23. A map `X : F(u) → F(v)` placed between
the identities of the words `l` and `r` (`sandwich l r X = 1_l ⊗ X ⊗ 1_r`, the loop of `X ⊗ 1_r` through the passage
of `l`) is multiplicative (`sandwich_mul`) and commutes with adjoints (`adj_sandwich`). The value at the unit of a
term placed between identities is the term of the expression `id l ⊗ (e ⊗ id r)` at the identity labels `1`
(`termX_sandwich`), so the composites of record terms, root insertions and adjoints are closed under placing a term
between identities.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **A map placed between the identities of two words**, `1_l ⊗ X ⊗ 1_r`. -/
def sandwich (l r : List (Fin R.letters)) {u v : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim (l ++ (v ++ r))) (R.Reg × WordIdx R.letterDim (l ++ (u ++ r))) L.K :=
  (R.loopMap (wordPassage (R.refPassage laws) l)
    ((R.extendRight X (WordIdx R.letterDim r)).submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim v r))
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u r)))).submatrix
    (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim l (v ++ r)))
    (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim l (u ++ r)))

variable {R laws}

/-- The reindexed right extension of a product is the product of the reindexed right extensions. -/
theorem submatrix_extendRight_mul {u v w r : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim v) L.K)
    (Y : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    (R.extendRight X (WordIdx R.letterDim r)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim w r))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim v r)) *
      (R.extendRight Y (WordIdx R.letterDim r)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim v r))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u r)) =
      (R.extendRight (X * Y) (WordIdx R.letterDim r)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim w r))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u r)) := by
  rw [Matrix.submatrix_mul_equiv, R.extendRight_mul]

/-- **Placing between identities is multiplicative.** -/
theorem sandwich_mul (l r : List (Fin R.letters)) {u v w : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim v) L.K)
    (Y : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    R.sandwich laws l r X * R.sandwich laws l r Y = R.sandwich laws l r (X * Y) := by
  unfold sandwich
  rw [Matrix.submatrix_mul_equiv, R.loopMap_mul, submatrix_extendRight_mul]

/-- **Placing between identities commutes with adjoints.** -/
theorem adj_sandwich (l r : List (Fin R.letters)) {u v : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    R.adj (R.sandwich laws l r X) = R.sandwich laws l r (R.adj X) := by
  unfold sandwich
  rw [R.adj_submatrix, R.adj_loopMap laws _ (R.wordPassage_cinv_eq_adj laws l), R.adj_submatrix,
    R.adj_extendRight]

/-- **A term placed between identities is the term of the expression between the identities**, at the identity
labels `1`. -/
theorem termX_sandwich (l r : List (Fin R.letters)) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    R.termX laws (Expr.tensor (Expr.id l) (Expr.tensor e (Expr.id r)))
        (R.topLabel e ℓ, (1 : R.Perms), (R.topLabel e ℓ, ℓ, (1 : R.Perms))) =
      R.sandwich laws l r (R.termX laws e ℓ) := by
  rw [R.atUnit_term_tensor laws, R.atUnit_term_tensor laws]
  simp only [topLabel, one_mul, mul_one, ↓reduceIte, R.atUnit_term_id laws, R.extendRight_one, R.loopMap_one,
    Matrix.one_mul, Matrix.mul_one]
  rfl

/-- **The root between two words is the root placed between their identities.** -/
theorem sandwich_rootMat (l r : List (Fin R.letters)) :
    R.sandwich laws l r R.rootMat = R.rootBetween laws l r := by
  ext ⟨r₀, x⟩ ⟨b, y⟩
  simp only [sandwich, rootBetween, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
    id, R.loopMap_apply, extendRight, Matrix.of_apply, rootMat, rootInsert, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  split_ifs with h1 h2 h2
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
