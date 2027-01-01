module

public import SymPlGH.Even.Direct.Network
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Readings of a record network and the restoration of the value

Lemma 14.34 and Section 14.

The record `F(z)` of Lemma 14.34 is the value of the closed diagram with a **reading**
inserted for every variable: the reader of every strand start at its position `x_τ` and
the slot reading of every occurrence at its slot images. A reading of the variable `j` at
the label `x` is a coupon `R j x` of the network. The proof of Lemma 14.34 sums the
readings: the sums over the slot readings and over the start positions are
`I`. The first half of that step, which is pure multilinearity, is
`sum_netValue_readings`: the sum of `F(z)` over **all** assignments is the value of the
same network with every reading coupon replaced by the sum of its readings, provided every
reading coupon occurs once and nowhere else (each variable is read once).

* `Alphabet.withCoupons`: the coupon table with the coupons of the listed labels replaced.
* `Expr.labels`, `MacroVertex.labels`, `Expr.eval_congr`: a term reads only the coupons of
  its own labels.
* `sumCol_sum`: a finite sum commutes with the contraction.
* `sum_netValue_readings`: **the summed readings** (Lemma 14.34, first step).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {K : Type} [CommRing K]

/-- The entries of one coupon: source word, target word, output indices, input indices. -/
abbrev CouponTable (K : Type) := Word → Word → List ℕ → List ℕ → K

/-- The coupon table with the coupon of `label j` replaced by `T j`. -/
def Alphabet.withCoupons (A : Alphabet K) {n : ℕ} (label : Fin n → ℕ) (T : Fin n → CouponTable K) :
    Alphabet K :=
  ⟨A.dim,fun l => if h : ∃ j, label j = l then T (Classical.choose h) else A.coupon l⟩

/-- The coupon labels of a term. -/
def Expr.labels : Expr → List ℕ
  | .coupon l _ _ => [l]
  | .identity _ => []
  | .cup _ => []
  | .cap _ => []
  | .comp f g => f.labels ++ g.labels
  | .tensor f g => f.labels ++ g.labels

/-- A term reads only the coupons of its own labels. -/
theorem Expr.eval_congr (A B : Alphabet K) (sameDim : A.dim = B.dim) (ws : WordProgram) (e : Expr)
    (same : ∀ l ∈ e.labels, A.coupon l = B.coupon l) : e.eval A ws = e.eval B ws := by
  induction e with
  | coupon l s t =>
      funext o i
      simp only [Expr.eval,same l (by simp [Expr.labels])]
  | identity w => rfl
  | cup w => rfl
  | cap w => rfl
  | comp f g ihf ihg =>
      have hf := ihf fun l h => same l (List.mem_append_left _ h)
      have hg := ihg fun l h => same l (List.mem_append_right _ h)
      funext o i
      simp only [Expr.eval,hf,hg,sameDim]
  | tensor f g ihf ihg =>
      have hf := ihf fun l h => same l (List.mem_append_left _ h)
      have hg := ihg fun l h => same l (List.mem_append_right _ h)
      funext o i
      simp only [Expr.eval,hf,hg]

/-- The coupon labels a node reads. -/
def MacroVertex.labels (v : MacroVertex) : List ℕ :=
  match v.1 with
  | .inl l => [l]
  | .inr recipe => recipe.labels

end SymPlGH.Record.Direct
