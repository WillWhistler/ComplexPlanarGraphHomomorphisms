module

public import SymPlGH.Evaluation.Odd.Record.CupWordTerm
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLayerTest

@[expose] public section

attribute [local simp] Function.swap

/-!
# A map between the identities of the outer words of a cap layer

Lemma 15.23 (the kernel of the reduced operators). A map `N` on `F(u₀)` placed between the
identities of `l` and `r` in the words `(l u₀) r` of a cap layer (`between l r N = (1_l ⊗ N) ⊗ 1_r`, the shape of the
cap layer itself) is multiplicative, commutes with adjoints, sends terms to terms of `(id l ⊗ e) ⊗ id r`, and its
expectation in a state is the trace of `N` against the reduced operator of the passed state (`inner_between`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **A map between the identities of the outer words**, `(1_l ⊗ X) ⊗ 1_r`. -/
def between (l r : List (Fin R.letters)) {u v : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim ((l ++ v) ++ r)) (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) L.K :=
  (R.extendRight ((R.loopMap (wordPassage (R.refPassage laws) l) X).submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim l v))
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim l u))) (WordIdx R.letterDim r)).submatrix
    (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim (l ++ v) r))
    (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim (l ++ u) r))

variable {R laws}

/-- Placing maps between the identities of `l` and `r` is multiplicative. -/
theorem between_mul (l r : List (Fin R.letters)) {u v w : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim v) L.K)
    (Y : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    R.between laws l r X * R.between laws l r Y = R.between laws l r (X * Y) := by
  unfold between
  rw [Matrix.submatrix_mul_equiv, R.extendRight_mul, Matrix.submatrix_mul_equiv, R.loopMap_mul]

/-- The adjoint of a map placed between identities is the adjoint placed between them. -/
theorem adj_between (l r : List (Fin R.letters)) {u v : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    R.adj (R.between laws l r X) = R.between laws l r (R.adj X) := by
  unfold between
  rw [R.adj_submatrix, R.adj_extendRight, R.adj_submatrix, R.adj_loopMap laws _ (R.wordPassage_cinv_eq_adj laws l)]

/-- The term matrix of an expression placed between identities. -/
theorem termX_between (l r : List (Fin R.letters)) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    R.termX laws (Expr.tensor (Expr.tensor (Expr.id l) e) (Expr.id r))
        (R.topLabel e ℓ, (R.topLabel e ℓ, (1 : R.Perms), ℓ), (1 : R.Perms)) =
      R.between laws l r (R.termX laws e ℓ) := by
  rw [R.atUnit_term_tensor laws, R.atUnit_term_tensor laws]
  simp only [topLabel, one_mul, mul_one, ↓reduceIte, R.atUnit_term_id laws, R.extendRight_one, R.loopMap_one,
    Matrix.one_mul, Matrix.mul_one]
  rfl

/-- A record term placed between identities is a record term. -/
theorem TermR.between (l r : List (Fin R.letters)) {u v : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} (h : TermR laws X) :
    TermR laws (R.between laws l r X) := by
  induction h with
  | term e ℓ =>
    rw [← termX_between l r e ℓ]
    exact TermR.term _ _
  | mul _ _ ihX ihY =>
    rw [← between_mul]
    exact TermR.mul ihX ihY
  | cast hu hv _ ih => subst hu hv; exact ih
  | adj _ ih =>
    rw [← adj_between]
    exact TermR.adj ih

/-- **The expectation of a loop is the expectation of the passed state.** -/
theorem inner_loopMap {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    (P : RefPassage R.Reg Y L.K) (hP : R.Unitary P) (N : Matrix (R.Reg × U) (R.Reg × U) L.K)
    (x : R.Reg × (Y × U) → L.K) :
    ∑ q, R.conj (x q) * (R.loopMap P N *ᵥ x) q =
      ∑ a, ∑ b, ∑ b', R.conj ((passFirst P U *ᵥ x) (a, b)) * N b b' * (passFirst P U *ᵥ x) (a, b') := by
  classical
  rw [loopMap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← R.adj_passFirst P hP]
  set T := passFirst P U *ᵥ x with hT
  have h1 : ∀ y : Y × (R.Reg × U) → L.K,
      ∑ q, R.conj (x q) * (R.adj (passFirst P U) *ᵥ y) q = ∑ p, R.conj (T p) * y p := by
    intro y
    simp only [hT, Matrix.mulVec, dotProduct, RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, map_sum,
      map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.mulVec, dotProduct, onSecond, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    Finset.mul_sum, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The splitting of the coordinates of a cap layer. -/
def layerEquiv (l u r : List (Fin R.letters)) :
    R.Reg × WordIdx R.letterDim ((l ++ u) ++ r) ≃ R.Reg × ((WordIdx R.letterDim l × WordIdx R.letterDim u) ×
      WordIdx R.letterDim r) :=
  Equiv.prodCongr (Equiv.refl _) ((appendEquiv R.letterDim (l ++ u) r).trans
    (Equiv.prodCongr (appendEquiv R.letterDim l u) (Equiv.refl _)))

/-- **The expectation of a map between the outer identities is its trace against the reduced operator of the passed
state.** -/
theorem inner_between (l u r : List (Fin R.letters))
    (N : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K)
    (v : R.Reg × WordIdx R.letterDim ((l ++ u) ++ r) → L.K) :
    L.complexEmbedding (∑ p, R.conj (v p) * (R.between laws l r N *ᵥ v) p) =
      ∑ b, ∑ b', L.complexEmbedding (N b b') * reducedOperator (R.passedState laws l u r v) b' b := by
  classical
  set E := layerEquiv (R := R) l u r
  set P := wordPassage (R.refPassage laws) l
  set vc : WordIdx R.letterDim r → R.Reg × (WordIdx R.letterDim l × WordIdx R.letterDim u) → L.K :=
    fun c q => v (E.symm (q.1, (q.2, c))) with hvc
  have hbe : ∀ g xy c g' xy' c', R.between laws l r N (E.symm (g, (xy, c))) (E.symm (g', (xy', c'))) =
      R.loopMap P N (g, xy) (g', xy') * if c = c' then 1 else 0 := by
    intro g xy c g' xy' c'
    simp only [between, E, layerEquiv, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
      id, Equiv.prodCongr_symm, Equiv.symm_trans_apply, Equiv.apply_symm_apply, extendRight, Matrix.of_apply,
      Equiv.refl_symm]
    rfl
  have hmv : ∀ g xy c, (R.between laws l r N *ᵥ v) (E.symm (g, (xy, c))) = (R.loopMap P N *ᵥ vc c) (g, xy) := by
    intro g xy c
    simp only [Matrix.mulVec, dotProduct]
    rw [← E.symm.sum_comp]
    simp only [Fintype.sum_prod_type, hbe, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, hvc]
  have h0 : ∑ p, R.conj (v p) * (R.between laws l r N *ᵥ v) p =
      ∑ c, ∑ q, R.conj (vc c q) * (R.loopMap P N *ᵥ vc c) q := by
    rw [← E.symm.sum_comp]
    simp only [Fintype.sum_prod_type, hmv, hvc]
    conv_rhs =>
      rw [Finset.sum_comm]
      enter [2, g]
      rw [Finset.sum_comm]
      enter [2, x]
      rw [Finset.sum_comm]
  rw [h0, map_sum]
  simp only [inner_loopMap P (R.unitary_word laws l), map_sum, map_mul, laws.conj_embedding]
  simp only [reducedOperator, Matrix.of_apply, passedState, Finset.mul_sum, starRingEnd_apply]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, a]
    rw [Finset.sum_comm]
    enter [2, b]
    rw [Finset.sum_comm]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, b]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun c _ => ?_
  simp only [hvc, E, layerEquiv, Equiv.prodCongr_symm, Equiv.symm_trans_apply, Equiv.prodCongr_apply,
    Equiv.refl_symm, Equiv.coe_refl, Prod.map, id]
  ring

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
