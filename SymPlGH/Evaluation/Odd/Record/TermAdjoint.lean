module

public import SymPlGH.Evaluation.Odd.Record.CupStates
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeVPrime
public import SymPlGH.Evaluation.Odd.Record.TermRules

@[expose] public section

attribute [local simp] Function.swap

/-!
# The adjoint of the value of a term as the value of the adjoint expression

Theorem 15.20 and Lemma 15.23 (the norms are tensor-tree calculations with the mirror tree; a
slot edge reversed by the new gap uses its inverse twist), Lemmas 13.25 and 13.27. Given, for every coupon, an
expression on the reversed direction whose value at the unit at given labels is the adjoint of the value at
the unit of the coupon (`TermAdjoints`, with top label the inverse), every expression has an adjoint
expression (`adjExpr`) with adjoint labels (`adjLabels`) such that

    Σ_w termX (adjExpr e) (adjLabels e ℓ w) = (termX e ℓ)†              (`termX_adjExpr`).

The adjoint expression of a coupon carries free inner labels (those of the nodes of its bending), and the value
at the unit of the coupon at a label is the adjoint of the sum over the inner labels: the twisted component
`P_g` of a map is taken by the resolution `Π_g`, and `P_g(X)† = P_{g⁻¹}(X†)`. So the statement is for the sum
over the inner labels of the adjoint expression.

* identities and readers are their own adjoints, the label inverted (readers are self-adjoint);
* the adjoint of a composite is the composite of the adjoints in the reversed order, the label inverted:
  the value at the unit is `[top g · top f = ℓ] X_g X_f` and the adjoint of a `g`-twisted map is
  `g⁻¹`-twisted (`twisted_adj`);
* the adjoint of a tensor product `f ⊗ g` is `(f† ⊗ 1_{v'}) ; (1_u ⊗ g†)`: the value at the unit of `f ⊗ g` is
  `(X_f ⊗ I)(c_u^{-1}(I ⊗ X_g)c_u)`, whose adjoint `(c_u^{-1}(I ⊗ X_g†)c_u)(X_f† ⊗ I)` is the value of that
  composite (`adj_extendRight`, `adj_loopMap`, the passages being unitary). The two new tensor nodes carry
  the inverse top labels of `f` and `g`, the identities the label `1`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **Adjoint expressions of the coupons**: for every coupon an expression on the reversed words, with inner
labels `Inner k` and labels for every label of the coupon and every inner label, of inverse top label, whose
values at the unit summed over the inner labels give the adjoint of the value at the unit of the coupon. -/
structure TermAdjoints where
  good : Fin R.signature.coupons → Prop
  expr : ∀ k : Fin R.signature.coupons, good k → Expr R.signature (R.signature.output k) (R.signature.input k)
  Inner : ∀ k, good k → Type
  innerFintype : ∀ k hk, Fintype (Inner k hk)
  labels : ∀ k (hk : good k), R.Perms → Inner k hk → Expr.Labels R.Perms R.readerCount (expr k hk)
  top : ∀ k hk g w, R.topLabel (expr k hk) (labels k hk g w) = g⁻¹
  termX_eq : ∀ k hk g, ∑ w, R.termX laws (expr k hk) (labels k hk g w) = R.adj (R.termX laws (Expr.coupon k) g)

attribute [instance] TermAdjoints.innerFintype

variable {R laws} (A : R.TermAdjoints laws)

/-- The expressions all of whose coupons have adjoint expressions. -/
def TermAdjoints.Good : ∀ {u v : List (Fin R.letters)}, Expr R.signature u v → Prop
  | _, _, .coupon k => A.good k
  | _, _, .id _ => True
  | _, _, .read _ => True
  | _, _, .comp f g => TermAdjoints.Good f ∧ TermAdjoints.Good g
  | _, _, .tensor f g => TermAdjoints.Good f ∧ TermAdjoints.Good g

/-- **The adjoint expression**: coupons replaced by their adjoint expressions, composites reversed, a tensor
product `f ⊗ g` replaced by `(f† ⊗ 1) ; (1 ⊗ g†)`. -/
def adjExpr : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), A.Good e → Expr R.signature v u
  | _, _, .coupon k, h => A.expr k h
  | _, _, .id w, _ => .id w
  | _, _, .read a, _ => .read a
  | _, _, .comp f g, h => .comp (adjExpr g h.2) (adjExpr f h.1)
  | _, _, .tensor (u := u) (v' := v') f g, h =>
      .comp (.tensor (adjExpr f h.1) (.id v')) (.tensor (.id u) (adjExpr g h.2))

/-- The inner labels of the adjoint expression: those of the adjoint expressions of its coupons. -/
def adjInner : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), A.Good e → Type
  | _, _, .coupon k, h => A.Inner k h
  | _, _, .id _, _ => Unit
  | _, _, .read _, _ => Unit
  | _, _, .comp f g, h => adjInner f h.1 × adjInner g h.2
  | _, _, .tensor f g, h => adjInner f h.1 × adjInner g h.2

/-- The inner labels are finite. -/
@[instance_reducible]
def adjInnerFintype : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (h : A.Good e),
    Fintype (adjInner A e h)
  | _, _, .coupon k, h => A.innerFintype k h
  | _, _, .id _, _ => inferInstanceAs (Fintype Unit)
  | _, _, .read _, _ => inferInstanceAs (Fintype Unit)
  | _, _, .comp f g, h => @instFintypeProd _ _ (adjInnerFintype f h.1) (adjInnerFintype g h.2)
  | _, _, .tensor f g, h => @instFintypeProd _ _ (adjInnerFintype f h.1) (adjInnerFintype g h.2)

instance {u v : List (Fin R.letters)} (e : Expr R.signature u v) (h : A.Good e) : Fintype (adjInner A e h) :=
  adjInnerFintype A e h

/-- **The adjoint labels**: every label inverted, the new tensor nodes labelled by the inverse top labels of
the factors, the new identities by `1`, the inner labels of the coupons free. -/
def adjLabels : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (h : A.Good e),
    Expr.Labels R.Perms R.readerCount e → adjInner A e h → Expr.Labels R.Perms R.readerCount (adjExpr A e h)
  | _, _, .coupon k, h, g, w => A.labels k h g w
  | _, _, .id _, _, g, _ => show R.Perms from g⁻¹
  | _, _, .read _, _, ℓ, _ => (ℓ.1⁻¹, ℓ.2)
  | _, _, .comp f g, h, ℓ, w => (ℓ.1⁻¹, adjLabels g h.2 ℓ.2.2 w.2, adjLabels f h.1 ℓ.2.1 w.1)
  | _, _, .tensor f g, h, ℓ, w => (ℓ.1⁻¹, ((R.topLabel f ℓ.2.1)⁻¹, adjLabels f h.1 ℓ.2.1 w.1, (1 : R.Perms)),
      ((R.topLabel g ℓ.2.2)⁻¹, (1 : R.Perms), adjLabels g h.2 ℓ.2.2 w.2))

/-- The top label of the adjoint is the inverse. -/
theorem topLabel_adjExpr : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (h : A.Good e)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (w : adjInner A e h),
    R.topLabel (adjExpr A e h) (adjLabels A e h ℓ w) = (R.topLabel e ℓ)⁻¹
  | _, _, .coupon k, h, g, w => A.top k h g w
  | _, _, .id _, _, _, _ => rfl
  | _, _, .read _, _, _, _ => rfl
  | _, _, .comp _ _, _, _, _ => rfl
  | _, _, .tensor _ _, _, _, _ => rfl

/-- The record adjoint of a guarded matrix is the guarded adjoint. -/
theorem adj_ite_zero {m n : Type} (c : Prop) [Decidable c] (X : Matrix m n L.K) :
    R.adj (if c then X else 0) = if c then R.adj X else 0 := by
  split_ifs
  · rfl
  · ext i j; simp [RecordDatum.adj]

/-- The right extension commutes with finite sums. -/
theorem extendRight_sum {ι Y V W : Type} [DecidableEq W] (s : Finset ι)
    (X : ι → Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    R.extendRight (∑ i ∈ s, X i) W = ∑ i ∈ s, R.extendRight (X i) W := by
  ext p q
  simp only [extendRight, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]

/-- The loop map commutes with finite sums. -/
theorem loopMap_sum {ι Y W W' : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    [Fintype W'] [DecidableEq W'] (P : RefPassage R.Reg Y L.K) (s : Finset ι)
    (Z : ι → Matrix (R.Reg × W') (R.Reg × W) L.K) :
    R.loopMap P (∑ i ∈ s, Z i) = ∑ i ∈ s, R.loopMap P (Z i) := by
  have h : onSecond Y (∑ i ∈ s, Z i) = ∑ i ∈ s, onSecond Y (Z i) := by
    ext p q
    simp only [onSecond, Matrix.of_apply, Matrix.sum_apply]
    split_ifs <;> simp
  unfold loopMap
  rw [h, Matrix.mul_sum, Matrix.sum_mul]

/-- Reindexing commutes with finite sums. -/
theorem submatrix_sum {ι m n m' n' : Type} (s : Finset ι) (X : ι → Matrix m n L.K) (r : m' → m) (c : n' → n) :
    (∑ i ∈ s, X i : Matrix m n L.K).submatrix r c = ∑ i ∈ s, (X i).submatrix r c := by
  ext i j
  simp [Matrix.sum_apply]

include laws in
/-- **The identity rule.** -/
theorem termX_adjExpr_id (w : List (Fin R.letters)) (h : A.Good (Expr.id w)) (g : R.Perms) :
    ∑ x : adjInner A (Expr.id w) h, R.termX laws (adjExpr A (Expr.id w) h) (adjLabels A (Expr.id w) h g x) =
      R.adj (R.termX laws (Expr.id w) g) := by
  change ∑ _x : Unit, R.termX laws (Expr.id w) g⁻¹ = _
  rw [Fintype.sum_unique, R.atUnit_term_id laws, R.atUnit_term_id laws, adj_ite_zero, R.adj_one]
  simp only [eq_comm (a := (1 : R.Perms)), inv_eq_one]

include laws in
/-- **The reader rule.** -/
theorem termX_adjExpr_read (a : Fin R.letters) (h : A.Good (Expr.read a)) (ℓ : R.Perms × Fin (R.readerCount a)) :
    ∑ x : adjInner A (Expr.read a) h, R.termX laws (adjExpr A (Expr.read a) h) (adjLabels A (Expr.read a) h ℓ x) =
      R.adj (R.termX laws (Expr.read a) ℓ) := by
  change ∑ _x : Unit, R.termX laws (Expr.read a) (ℓ.1⁻¹, ℓ.2) = _
  rw [Fintype.sum_unique, R.atUnit_term_read laws, R.atUnit_term_read laws, adj_ite_zero,
    R.adj_wordReader laws]
  simp only [eq_comm (a := (1 : R.Perms)), inv_eq_one]

open Classical in
/-- **The composite rule**: given the rule for the two parts. -/
theorem termX_adjExpr_comp {u v w : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature v w)
    (h : A.Good (Expr.comp f g)) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp f g))
    (hf : ∑ x, R.termX laws (adjExpr A f h.1) (adjLabels A f h.1 ℓ.2.1 x) = R.adj (R.termX laws f ℓ.2.1))
    (hg : ∑ x, R.termX laws (adjExpr A g h.2) (adjLabels A g h.2 ℓ.2.2 x) = R.adj (R.termX laws g ℓ.2.2)) :
    ∑ x : adjInner A (Expr.comp f g) h,
      R.termX laws (adjExpr A (Expr.comp f g) h) (adjLabels A (Expr.comp f g) h ℓ x) =
        R.adj (R.termX laws (Expr.comp f g) ℓ) := by
  have key : ∀ x : adjInner A f h.1 × adjInner A g h.2,
      R.termX laws (adjExpr A (Expr.comp f g) h) (adjLabels A (Expr.comp f g) h ℓ x) =
        if R.topLabel g ℓ.2.2 * R.topLabel f ℓ.2.1 = ℓ.1 then
          R.termX laws (adjExpr A f h.1) (adjLabels A f h.1 ℓ.2.1 x.1) *
            R.termX laws (adjExpr A g h.2) (adjLabels A g h.2 ℓ.2.2 x.2) else 0 := by
    intro x
    change R.termX laws (Expr.comp (adjExpr A g h.2) (adjExpr A f h.1))
      (ℓ.1⁻¹, adjLabels A g h.2 ℓ.2.2 x.2, adjLabels A f h.1 ℓ.2.1 x.1) = _
    rw [R.atUnit_term_comp laws]
    simp only [topLabel_adjExpr]
    congr 1
    apply propext
    rw [← _root_.mul_inv_rev, _root_.inv_inj]
  change ∑ x : adjInner A f h.1 × adjInner A g h.2, _ = _
  simp only [key]
  rw [R.atUnit_term_comp laws, adj_ite_zero, R.adj_mul, ← hf, ← hg]
  split_ifs
  · rw [Matrix.sum_mul, Fintype.sum_prod_type]
    simp_rw [Matrix.mul_sum]
  · simp

open Classical in
include laws in
/-- **The tensor rule**: given the rule for the two factors. -/
theorem termX_adjExpr_tensor {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v)
    (g : Expr R.signature u' v') (h : A.Good (Expr.tensor f g)) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g))
    (hf : ∑ x, R.termX laws (adjExpr A f h.1) (adjLabels A f h.1 ℓ.2.1 x) = R.adj (R.termX laws f ℓ.2.1))
    (hg : ∑ x, R.termX laws (adjExpr A g h.2) (adjLabels A g h.2 ℓ.2.2 x) = R.adj (R.termX laws g ℓ.2.2)) :
    ∑ x : adjInner A (Expr.tensor f g) h,
      R.termX laws (adjExpr A (Expr.tensor f g) h) (adjLabels A (Expr.tensor f g) h ℓ x) =
        R.adj (R.termX laws (Expr.tensor f g) ℓ) := by
  have key : ∀ x : adjInner A f h.1 × adjInner A g h.2,
      R.termX laws (adjExpr A (Expr.tensor f g) h) (adjLabels A (Expr.tensor f g) h ℓ x) =
        if R.topLabel f ℓ.2.1 * R.topLabel g ℓ.2.2 = ℓ.1 then
          (R.loopMap (wordPassage (R.refPassage laws) u)
              (R.termX laws (adjExpr A g h.2) (adjLabels A g h.2 ℓ.2.2 x.2))).submatrix
            (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u'))
            (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u v')) *
          (R.extendRight (R.termX laws (adjExpr A f h.1) (adjLabels A f h.1 ℓ.2.1 x.1)) (WordIdx R.letterDim v')).submatrix
            (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u v'))
            (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim v v'))
        else 0 := by
    intro x
    change R.termX laws (Expr.comp (Expr.tensor (adjExpr A f h.1) (Expr.id v'))
        (Expr.tensor (Expr.id u) (adjExpr A g h.2)))
      (ℓ.1⁻¹, ((R.topLabel f ℓ.2.1)⁻¹, adjLabels A f h.1 ℓ.2.1 x.1, (1 : R.Perms)),
        ((R.topLabel g ℓ.2.2)⁻¹, (1 : R.Perms), adjLabels A g h.2 ℓ.2.2 x.2)) = _
    rw [R.atUnit_term_comp laws, R.atUnit_term_tensor laws, R.atUnit_term_tensor laws]
    simp only [topLabel_adjExpr, R.atUnit_term_id laws]
    rw [show R.topLabel (Expr.tensor (Expr.id u) (adjExpr A g h.2)) ((R.topLabel g ℓ.2.2)⁻¹, (1 : R.Perms),
        adjLabels A g h.2 ℓ.2.2 x.2) = (R.topLabel g ℓ.2.2)⁻¹ from rfl,
      show R.topLabel (Expr.tensor (adjExpr A f h.1) (Expr.id v')) ((R.topLabel f ℓ.2.1)⁻¹, adjLabels A f h.1 ℓ.2.1 x.1,
        (1 : R.Perms)) = (R.topLabel f ℓ.2.1)⁻¹ from rfl,
      show R.topLabel (Expr.id (S := R.signature) u) (1 : R.Perms) = 1 from rfl,
      show R.topLabel (Expr.id (S := R.signature) v') (1 : R.Perms) = 1 from rfl]
    simp only [one_mul, mul_one, ite_true, R.extendRight_one, R.loopMap_one, Matrix.one_mul, Matrix.mul_one]
    have hc : (R.topLabel g ℓ.2.2)⁻¹ * (R.topLabel f ℓ.2.1)⁻¹ = ℓ.1⁻¹ ↔
        R.topLabel f ℓ.2.1 * R.topLabel g ℓ.2.2 = ℓ.1 := by
      rw [← _root_.mul_inv_rev, _root_.inv_inj]
    simp only [hc]
  change ∑ x : adjInner A f h.1 × adjInner A g h.2, _ = _
  simp only [key]
  rw [R.atUnit_term_tensor laws, adj_ite_zero]
  split_ifs
  · rw [RecordDatum.adj_submatrix, R.adj_mul, R.adj_loopMap laws _ (R.wordPassage_cinv_adj laws u),
      R.adj_extendRight, ← hf, ← hg, R.loopMap_sum, R.extendRight_sum, Matrix.sum_mul, submatrix_sum,
      Fintype.sum_prod_type]
    simp_rw [Matrix.mul_sum, submatrix_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.submatrix_mul_equiv]
  · simp

/-- **The values at the unit of the adjoint expression at the adjoint labels, summed over the inner labels,
give the adjoint of the value at the unit** (Theorem 15.20 and Lemma 15.23: the mirror tree). -/
theorem termX_adjExpr : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (h : A.Good e)
    (ℓ : Expr.Labels R.Perms R.readerCount e),
    ∑ x : adjInner A e h, R.termX laws (adjExpr A e h) (adjLabels A e h ℓ x) = R.adj (R.termX laws e ℓ)
  | _, _, .coupon k, h, g => A.termX_eq k h g
  | _, _, .id w, h, g => termX_adjExpr_id A w h g
  | _, _, .read a, h, ℓ => termX_adjExpr_read A a h ℓ
  | _, _, .comp f g, h, ℓ => termX_adjExpr_comp A f g h ℓ (termX_adjExpr f h.1 ℓ.2.1) (termX_adjExpr g h.2 ℓ.2.2)
  | _, _, .tensor f g, h, ℓ =>
      termX_adjExpr_tensor A f g h ℓ (termX_adjExpr f h.1 ℓ.2.1) (termX_adjExpr g h.2 ℓ.2.2)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
