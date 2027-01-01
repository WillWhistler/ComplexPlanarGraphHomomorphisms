module

public import SymPlGH.Evaluation.Odd.Record.DatumMirrorExpr
public import SymPlGH.Evaluation.Odd.Record.BendingValue

/-!
# The reflection datum of a signature with rotations

Lemmas 13.27 and 15.23. Let `S'` carry the coupons of `S`, the
rotations `[] → [aᵛ] ++ V` of its coupons `[a] → V` and the cups of `S'` (`BendSignature`, with
`BendMatrices`). A reflection datum of `S` gives one of `S'` (`bendExprMirror`):

* an embedded coupon has the embedded mirror expression;
* the rotation of `k : [a] → V`, the cup `[] → [aᵛ, a]` followed by `k` on its first letter, has the
  mirror of `k` bent the other way: the cup `[] → [aᵛ, a]` followed by `mirror k ⊗ id_a`.

The rotation reflects to the right while it bends to the left, so its mirror is an expression and not a
coupon. Its value at the reversed tuples is the conjugate because the cup is symmetric up to conjugation
(`cupSym`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.Bend

open Matrix

variable {n : ℕ} {S S' : CouponSignature n} {dual : Fin n → Fin n} (B : BendSignature S S' dual)
  {𝕜 : Type} [CommRing 𝕜] {dim : Fin n → ℕ} {conj : 𝕜 →+* 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {mat' : ∀ k, Matrix (WordIdx dim (S'.output k)) (WordIdx dim (S'.input k)) 𝕜}
  (E : ExprMirror S dim dual conj mat)

/-- The concatenation identification commutes with casting the second word. -/
theorem appendEquiv_cast_right (W : List (Fin n)) {v v' : List (Fin n)} (h : v = v')
    (r : WordIdx dim W) (t : WordIdx dim v) :
    appendEquiv dim W v' (cast (congrArg (WordIdx dim) (congrArg (W ++ ·) h))
      ((appendEquiv dim W v).symm (r, t))) = (r, cast (congrArg (WordIdx dim) h) t) := by
  subst h; simp

variable (hdd : ∀ a, dual (dual a) = a)

/-- The input of the mirror of a rotated coupon is empty. -/
theorem rot_in (k : Fin S.coupons) (a : Fin n) (h : S.input k = [a]) (j : Fin S'.coupons)
    (hj : B.bent k a h = j) : ([] : List (Fin n)) = dualRev dual (S'.input j) := by
  rw [← hj, B.bent_input]; rfl

variable (hM : BendMatrices B dim mat mat')
  (cupSym : ∀ (a : Fin n) (d : Fin (dim (dual a))) (x : Fin (dim a)),
    Expr.value dim mat' (cupE B a) (Fin.cast (E.dual_dim a).symm x, Fin.cast (E.dual_dim a) d, ()) () =
      conj (Expr.value dim mat' (cupE B a) (d, x, ()) ()))

end SymPlGH.Evaluation.Odd.Record.Bend
