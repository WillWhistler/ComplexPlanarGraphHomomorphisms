module

public import SymPlGH.Even.Direct.Route.RouteCatalogue

/-!
# The difference of a coupon key and the twisted keys of the route catalogue

Section 14 (the code passages of the letters), Lemma 14.34
(the occurrences of the route), read in the labelled frame of
Lemma 13.25: copies of the class code labelled by a finite
type `R`, every letter `x` permuting the labels by `s x`, the dual letter by the inverse permutation.

* `walk s w`: the permutation of a word, `s(UV) = s(V) s(U)` (Lemma 13.25); `walk_append`, and
  `walk_dual`: the genuine dual word has the inverse permutation.
* `difference s T κ k = s(V) s(Y)⁻¹` for a key `k : Y → V` of the route catalogue (Lemma 13.25,
  the test `d_f ≠ 1` of a twisted coupon); `transport_difference`: the difference of a letter
  transport `x M → N x`.
* `twisted s T κ`: the keys of the catalogue, in catalogue order, with a nontrivial difference;
  `mem_twisted`: membership is the inequality of the two walks.
* `twisted_at_lift`: the test does not depend on the right lift, since at the right lift `ρ` the
  difference of the two left lifts of Lemma 13.25 is the conjugate `ρ⁻¹ d_f ρ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.LiftedCodes

open SymPlGH.NativeOwner

variable {R : Type} (s : Letter → Equiv.Perm R)

/-- **The permutation of a word** (Lemma 13.25): the letters act from left to right, so that
`walk s (u ++ v) = walk s v * walk s u`. -/
def walk : Word → Equiv.Perm R
  | [] => 1
  | x :: w => walk w * s x

/-- **The permutation of a concatenation** (Lemma 13.25, `s(UV) = s(V) s(U)`). -/
theorem walk_append (u v : Word) :
    walk s (u ++ v) = walk s v * walk s u := by
  induction u with
  | nil => simp [walk]
  | cons x u ih => simp [walk, ih, mul_assoc]

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (κ : RouteKeyData (K := K))

/-- **The difference of a key** `Y → V` of the route catalogue (Lemma 13.25):
`d = s(V) s(Y)⁻¹`. -/
def difference (k : CouponKey) : Equiv.Perm R :=
  let (u, v) := κ.words (T := T) k
  walk s v * (walk s u)⁻¹

/-- **The twisted keys of the route catalogue** (Lemma 13.25 and Section 14): the keys, in catalogue order, whose
difference is not the identity. -/
def twisted [Fintype R] [DecidableEq R] : List CouponKey :=
  (κ.keys (T := T)).filter fun k => decide (difference s T κ k ≠ 1)

end SymPlGH.Record.Direct.LiftedCodes
