module

public import SymPlGH.Evaluation.Odd.Record.Expression

/-!
# Scaling coupons of a plane expression

The reference tree, the labelled term and the record of a plane expression are multilinear in the coupon matrices:
scaling the matrices of the coupons of a set `K` by `c` scales the term and the record at every labelling by
`c ^ m`, with `m` the number of coupons of `K` in the expression (`Expr.couponCountOf`). This is the homogeneity used
for the edge coupons in Lemma 15.18: an edge `C̃ = C/√n` in place of `C` multiplies the table by `√n^{-1}` for each
edge coupon.

* `Expr.couponCountOf`, `Expr.scaleCoupons`;
* `Expr.term_scaleCoupons`, `Expr.record_scaleCoupons`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped BigOperators Kronecker

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable {Y V W Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

/-- The completion is linear in the matrix: scaling. -/
theorem completion_smul (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜) (c : 𝕜)
    (f : Matrix V Y 𝕜) : completion A PY PV (c • f) = c • completion A PY PV f := by
  ext p q
  simp only [completion, conjugate, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.smul_kronecker,
    Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype V] [DecidableEq V] in
/-- Resolving commutes with scaling. -/
theorem resolve_smul (Pi' : Matrix (Λ × Λ) (Λ × Λ) 𝕜) (c : 𝕜) (M : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) :
    Expr.resolve Pi' (c • M) = c • Expr.resolve Pi' M := by
  simp only [Expr.resolve, Matrix.smul_mul]

omit [Fintype Y] [DecidableEq Y] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- The composition node scales in both arguments. -/
theorem compNode_smul (A : RegAlgebra Λ 𝕜) (a b : 𝕜) (Z : Matrix (Λ × W) ((Λ × Λ) × V) 𝕜)
    (X : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) : compNode A (a • Z) (b • X) = (a * b) • compNode A Z X := by
  ext p q
  simp only [compNode, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V'] in
/-- The tensor node scales in both arguments. -/
theorem tensorNode_smul (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (a b : 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    tensorNode A PY (a • Z) (b • X) = (a * b) • tensorNode A PY Z X := by
  ext p q
  simp only [tensorNode, tensorConj, leftExtend, atUnit, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  ring

namespace Expr

variable {n : ℕ} {S : CouponSignature n}

/-- **The number of coupons of an expression in a set `K`** of coupon types. -/
def couponCountOf (K : Fin S.coupons → Prop) [DecidablePred K] : ∀ {u v : List (Fin n)}, Expr S u v → ℕ
  | _, _, coupon k => if K k then 1 else 0
  | _, _, id _ => 0
  | _, _, read _ => 0
  | _, _, comp f g => couponCountOf K f + couponCountOf K g
  | _, _, tensor f g => couponCountOf K f + couponCountOf K g

/-- **The coupon matrices with those of `K` scaled by `c`.** -/
def scaleCoupons {dim : Fin n → ℕ} (K : Fin S.coupons → Prop) [DecidablePred K] (c : 𝕜)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜) :
    ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜 :=
  fun k => if K k then c • mat k else mat k

variable {G : Type} [Fintype G]

/-- **The labelled term is homogeneous in the coupons of `K`**: scaling their matrices by `c` scales the term at
every labelling by `c ^ m`, `m` the number of coupons of `K` in the expression. -/
theorem term_scaleCoupons (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (Pi : G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
    (Θ : ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
    (K : Fin S.coupons → Prop) [DecidablePred K] (c : 𝕜) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Labels G readers e),
      term A dim P (scaleCoupons K c mat) Pi readers Θ e ℓ = c ^ couponCountOf K e • term A dim P mat Pi readers Θ e ℓ
  | _, _, coupon k, g => by
    simp only [term, refValue, scaleCoupons, couponCountOf]
    split_ifs
    · rw [completion_smul, resolve_smul, pow_one]
    · rw [pow_zero, one_smul]
  | _, _, id _, g => by simp only [term, refValue, couponCountOf, pow_zero, one_smul]
  | _, _, read _, ℓ => by simp only [term, couponCountOf, pow_zero, one_smul]
  | _, _, comp f g, ℓ => by
    simp only [term, couponCountOf]
    rw [term_scaleCoupons A dim P mat Pi readers Θ K c f, term_scaleCoupons A dim P mat Pi readers Θ K c g,
      compNode_smul, resolve_smul, pow_add, mul_comm]
  | _, _, tensor f g, ℓ => by
    simp only [term, couponCountOf]
    rw [term_scaleCoupons A dim P mat Pi readers Θ K c f, term_scaleCoupons A dim P mat Pi readers Θ K c g,
      tensorNode_smul, pow_add, ← resolve_smul]
    rfl

/-- **The record is homogeneous in the coupons of `K`** (Lemma 15.18, the normalised edge): scaling their matrices
by `c` scales the record at every labelling by `c ^ m`, `m` the number of coupons of `K` in the expression. -/
theorem record_scaleCoupons (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (Pi : G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
    (Θ : ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
    (comul : Matrix (Λ × Λ) Λ 𝕜) (h ζ : Λ → 𝕜) (K : Fin S.coupons → Prop) [DecidablePred K] (c : 𝕜)
    (e : Expr S [] []) (ℓ : Labels G readers e) :
    record A dim P (scaleCoupons K c mat) Pi readers Θ comul h ζ e ℓ =
      c ^ couponCountOf K e * record A dim P mat Pi readers Θ comul h ζ e ℓ := by
  simp only [record, term_scaleCoupons, map_smul, smul_eq_mul]

end Expr

end SymPlGH.Evaluation.Odd.Record
