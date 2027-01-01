module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocks
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocksFacts
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocksFlat
public import SymPlGH.Evaluation.Odd.Record.Entry
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTwists
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSelection

/-!
# The parity as a second coordinate of the twist

See Section 15.

Put on every coupon of an expression, besides its slot permutation `g`, a value `ε` in a monoid `H`, and on every
other node `1`: the labels in `G × H` (`relab`, the coupons numbered in the order of the expression). The values are
the parities of the coupons (`H = Multiplicative (ZMod 2)`) or the codes of the members reached at their gaps. The
vertices of a tree state read with these labels and the slot action of the first coordinate are the vertices read
with the slot permutations, with their labels and twists extended by the values (`strip`). On a flat tree state the
vertices are the coupons in their order, so the label of the passer `k` is `(g_k, ε_k)`, and the twist of an output
read in `G × Multiplicative (ZMod 2)` is its twist with the sum of the parities of its passers (`outputTwist_relab`).

* `couponCount`, `relab`, `labelsFst`, `stripV`;
* `treeVertices_strip`, `treePassers_strip`: the vertices and the passers read with the extended labels;
* `vertexLabel_relab`: on a flat tree state the label of the vertex `k` is its label with the value `ε_k`;
* `outputTwist_relab`: the twist of an output with the parity of its passers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- The number of coupons of an expression. -/
def couponCount : ∀ {u v : List (Fin n)}, Expr S u v → ℕ
  | _, _, .coupon _ => 1
  | _, _, .id _ => 0
  | _, _, .read _ => 0
  | _, _, .comp f g => couponCount f + couponCount g
  | _, _, .tensor f g => couponCount f + couponCount g

/-- The labels with values on the coupons: the coupon numbered `c` (from `off`, in the order of the expression)
carries the value `eps c`, every other node the value `1`. -/
def relab {H : Type} [One H] (eps : ℕ → H) : ∀ {u v : List (Fin n)} (e : Expr S u v), ℕ →
    Expr.Labels G readers e → Expr.Labels (G × H) readers e
  | _, _, .coupon _, off, g => (g, eps off)
  | _, _, .id _, _, g => (g, 1)
  | _, _, .read _, _, ℓ => ((ℓ.1, 1), ℓ.2)
  | _, _, .comp f g, off, ℓ => ((ℓ.1, 1), relab eps f off ℓ.2.1, relab eps g (off + couponCount f) ℓ.2.2)
  | _, _, .tensor f g, off, ℓ => ((ℓ.1, 1), relab eps f off ℓ.2.1, relab eps g (off + couponCount f) ℓ.2.2)

/-- A vertex with its labels and twists projected to the first coordinate. -/
def stripV {H : Type} (x : TreeVertex S (G × H)) : TreeVertex S G :=
  ⟨x.coupon, x.labels.map Prod.fst, x.outputs, x.grownAt, x.twists.map fun tw => tw.map Prod.fst⟩

section Strip

variable {H : Type} (act : G → Fin n → ℕ → ℕ)

end Strip

section Flat

open Bend

variable [Monoid G] (act : G → Fin n → ℕ → ℕ) {H : Type} [One H] (eps : ℕ → H)

end Flat

section Sel

end Sel

section Caps

open Bend

/-- A cap with its labels and twists projected to the first coordinate. -/
def stripC {H : Type} (x : CapVertex S (G × H) × List (G × H)) : CapVertex S G × List G :=
  (⟨x.1.coupon, x.1.labels.map Prod.fst, x.1.positions⟩, x.2.map Prod.fst)

variable [Monoid G]

end Caps

end SymPlGH.Evaluation.Odd.Record
