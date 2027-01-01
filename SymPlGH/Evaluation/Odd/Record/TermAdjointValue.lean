module

public import SymPlGH.Evaluation.Odd.Record.TermAdjoint
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalForced
public import SymPlGH.Evaluation.Odd.Record.RootCoefficient

@[expose] public section

attribute [local simp] Function.swap

/-!
# Adjoint expressions of the coupons from expressions with the adjoint value

Theorem 15.20 and Lemmas 15.23, 13.25 and 13.27. The resolution `Π_g` on the reference edge of
a map `X` on `F(Y)`, read at the unit, is the `g`-twisted component `P_g(X)` (`twistPart`): it is twisted by
`g` (`twisted_twistPart`), it is `X` itself on a map twisted by `g` and zero on a map twisted by another label
(`twistPart_of_twisted`), and the components sum to `X` (`sum_twistPart`, the resolutions complete). So
`P_g(X)† = P_{g⁻¹}(X†)` (`adj_twistPart`).

The value at the unit of a coupon at the label `g` is the component `P_g` of its completion
(`termX_coupon`), and the values at the unit of a composite with top label `h`, summed over the other labels,
are the component `P_h` of the completion of its value (`sum_termX_comp`). Hence an expression with the
adjoint value, `value V_k = (mat k)†`, gives an adjoint expression of the coupon (`TermAdjoints.ofValue`):
`V_k ; 1` with the top label `g⁻¹` and the other labels free.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
variable {V Y : Type} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]

/-- **The `g`-twisted component** of a map on `F(Y)`: the resolution `Π_g` on its reference edge, read at
the unit. -/
def twistPart (g : R.Perms) (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) : Matrix (R.Reg × V) (R.Reg × Y) L.K :=
  atUnit (R.regAlgebra laws) (Expr.resolve (R.resolution g) (leftExtend (R.regAlgebra laws) X))

/-- The twist part of a matrix at `g` is twisted by `g`. -/
theorem twisted_twistPart (g : R.Perms) (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    R.Twisted laws g (twistPart laws g X) :=
  fun x => R.twistedLeft_resolve laws g (R.leftLinear_leftExtend laws _) x

/-- The twist part at `k` of a matrix twisted by `j` is the matrix when `j = k` and zero otherwise.
-/
theorem twistPart_of_twisted {j : R.Perms} {U : Matrix (R.Reg × V) (R.Reg × Y) L.K} (hU : R.Twisted laws j U)
    (k : R.Perms) : twistPart laws k U = if j = k then U else 0 :=
  R.atUnit_resolve_twisted hU k

omit [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y] in
/-- The unit reading commutes with finite sums. -/
theorem atUnit_sum {ι : Type} (s : Finset ι) (M : ι → Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) :
    atUnit (R.regAlgebra laws) (∑ i ∈ s, M i) = ∑ i ∈ s, atUnit (R.regAlgebra laws) (M i) := by
  ext p q
  simp only [atUnit, Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype V] [DecidableEq V] in
/-- The twist part commutes with finite sums. -/
theorem twistPart_sum {ι : Type} [Fintype ι] (g : R.Perms) (X : ι → Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    twistPart laws g (∑ i, X i) = ∑ i, twistPart laws g (X i) := by
  unfold twistPart
  rw [Expr.leftExtend_sum, Expr.resolve_sum, atUnit_sum]

omit [Fintype V] [DecidableEq V] in
/-- A matrix is the sum of its twist parts. -/
theorem sum_twistPart (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) : ∑ g, twistPart laws g X = X := by
  unfold twistPart
  rw [← atUnit_sum, Expr.sum_resolve R.resolution laws.pi_complete, atUnit_leftExtend]

/-- The record adjoint commutes with finite sums. -/
theorem adj_sum {ι m n : Type} [Fintype ι] (X : ι → Matrix m n L.K) : R.adj (∑ i, X i) = ∑ i, R.adj (X i) := by
  ext a b
  simp [RecordDatum.adj, Matrix.sum_apply]

/-- **`P_g(X)† = P_{g⁻¹}(X†)`.** -/
theorem adj_twistPart (g : R.Perms) (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    R.adj (twistPart laws g X) = twistPart laws g⁻¹ (R.adj X) := by
  conv_rhs => rw [← sum_twistPart laws X, adj_sum, twistPart_sum]
  have h : ∀ h : R.Perms, twistPart laws g⁻¹ (R.adj (twistPart laws h X)) =
      if h = g then R.adj (twistPart laws g X) else 0 := by
    intro h
    rw [twistPart_of_twisted laws (R.twisted_adj laws (twisted_twistPart laws h X))]
    by_cases hh : h = g
    · subst hh; simp
    · have : h⁻¹ ≠ g⁻¹ := fun e => hh (inv_injective e)
      simp [this, hh]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The value at the unit of a coupon is the twisted component of its completion.** -/
theorem termX_coupon (k : Fin R.signature.coupons) (g : R.Perms) :
    R.termX laws (Expr.coupon k) g = twistPart laws g (conjugate (wordPassage (R.refPassage laws) (R.signature.input k))
      (wordPassage (R.refPassage laws) (R.signature.output k)) (R.signatureMat k)) := rfl

include laws in
/-- **The completion through unitary passages commutes with the adjoint.** -/
theorem adj_conjugate_of_unitary {PY : RefPassage R.Reg Y L.K} {PV : RefPassage R.Reg V L.K}
    (hY : PY.cinv = R.adj PY.c) (hV : PV.cinv = R.adj PV.c) (M : Matrix V Y L.K) :
    R.adj (conjugate PY PV M) = conjugate PV PY (R.adj M) := by
  unfold conjugate
  rw [R.adj_mul, R.adj_mul, hV, R.adj_adj laws, ← hY, R.adj_kronecker, R.adj_one, Matrix.mul_assoc]

/-- **The completion of the adjoint is the adjoint of the completion** (the passages being unitary). -/
theorem adj_conjugate {u v : List (Fin R.letters)} (M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K) :
    R.adj (conjugate (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) M) =
      conjugate (wordPassage (R.refPassage laws) v) (wordPassage (R.refPassage laws) u) (R.adj M) :=
  adj_conjugate_of_unitary laws (wordPassage_cinv_eq_adj laws u) (wordPassage_cinv_eq_adj laws v) M

/-- **The values at the unit of a composite with a given top label, summed over its other labels**, are the
twisted component of the completion of its value. -/
theorem sum_termX_comp {u v w : List (Fin R.letters)} (X : Expr R.signature u v) (Z : Expr R.signature v w)
    (h : R.Perms) :
    ∑ x : Expr.Labels R.Perms R.readerCount X × Expr.Labels R.Perms R.readerCount Z,
      R.termX laws (Expr.comp X Z) (h, x) =
        twistPart laws h (conjugate (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) w)
          (Expr.value R.letterDim R.signatureMat (Expr.comp X Z))) := by
  have hall : ∑ ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp X Z), R.termX laws (Expr.comp X Z) ℓ =
      conjugate (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) w)
        (Expr.value R.letterDim R.signatureMat (Expr.comp X Z)) := by
    rw [← atUnit_refValue (laws := laws), ← Expr.sum_term (R.regAlgebra laws) R.letterDim (R.refPassage laws)
      R.signatureMat R.resolution laws.pi_complete R.readerCount R.wordReader ?_, atUnit_sum]
    · intro a
      have hs := laws.reader_sum a
      ext ⟨r, y, _⟩ ⟨r', y', _⟩
      have := congrFun (congrFun hs (r, y)) (r', y')
      simp only [Matrix.sum_apply] at this
      simp [wordReader, Matrix.sum_apply, this, Matrix.one_apply]
  calc _ = ∑ h' : R.Perms, ∑ x : Expr.Labels R.Perms R.readerCount X × Expr.Labels R.Perms R.readerCount Z,
          twistPart laws h (R.termX laws (Expr.comp X Z) (h', x)) := by
        rw [Finset.sum_eq_single h]
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [twistPart_of_twisted laws (fun y => R.term_twistedLeft laws (Expr.comp X Z) (h, x) y)]
          simp [RecordDatum.topLabel]
        · intro h' _ hh'
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [twistPart_of_twisted laws (fun y => R.term_twistedLeft laws (Expr.comp X Z) (h', x) y)]
          simp [RecordDatum.topLabel, hh']
        · simp
    _ = ∑ ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp X Z), twistPart laws h (R.termX laws (Expr.comp X Z) ℓ) :=
        (Fintype.sum_prod_type (fun p : R.Perms × (Expr.Labels R.Perms R.readerCount X ×
            Expr.Labels R.Perms R.readerCount Z) => twistPart laws h (R.termX laws (Expr.comp X Z) p))).symm.trans
          (Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl))
    _ = _ := by rw [← twistPart_sum, hall]

variable {laws} in
/-- **Expressions with the adjoint values of the coupons** give adjoint expressions of the coupons:
`V_k ; 1`, its top label `g⁻¹`, the other labels free. -/
def TermAdjoints.ofValue (good : Fin R.signature.coupons → Prop)
    (V : ∀ k : Fin R.signature.coupons, good k → Expr R.signature (R.signature.output k) (R.signature.input k))
    (hV : ∀ k hk, Expr.value R.letterDim R.signatureMat (V k hk) = R.adj (R.signatureMat k)) : R.TermAdjoints laws where
  good := good
  expr k hk := Expr.comp (V k hk) (Expr.id (R.signature.input k))
  Inner k hk := Expr.Labels R.Perms R.readerCount (V k hk) × R.Perms
  innerFintype _ _ := inferInstance
  labels _ _ g w := (g⁻¹, w.1, w.2)
  top _ _ _ _ := rfl
  termX_eq k hk g := by
    rw [termX_coupon, adj_twistPart, adj_conjugate]
    refine (sum_termX_comp laws (V k hk) (Expr.id _) g⁻¹).trans ?_
    congr 2
    simp only [Expr.value, Matrix.one_mul, hV]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
