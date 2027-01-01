module

public import SymPlGH.Evaluation.Frames.CarrierCoupons

/-!
# The reader of a carrier by a pointed code (Lemma 13.19)

Lemma 13.19 and Theorem 15.11: for a basis point `p` of a code `D` passing the codes by the point flips and
`c_Y` the passage of `D` through a carrier `Y`, the map `ρ = (I_Y ⊗ p^*) c_Y : D ⊗ Y → Y` is a natural dagger
action of `D` on `Y`; in particular `ρ := (I ⊗ p_0^*) c_0`, with `c_0` the passage of `O_R` through `A_L` and
`p_0` its copied point (opened points).

In blocks, `ρ(e_j ⊗ ·)` is the block of the passage at output `p` and input `j`. The blocks of
one row of a magic passage are orthogonal Hermitian projections summing to `1`; naturality for
the passage of every code `t` is the half-braid of `t`, `s` and the carrier, read at the output
point `p`, together with the point flip `cross t s (e_a ⊗ e_p) = e_p ⊗ e_a`.

* `CodeFamily.PointFlips F s p`: every code `t` crosses the code `s` literally at the point `p`.
* `CodeFamily.Carrier.pointReader`: the reader `ρ_j = passageBlock (pass s) p j`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition
open scoped Matrix

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **The point flips at `p`** (Lemma 13.19 and Theorem 15.11): the crossing of every code `t` through the code
`s` has the literal row at output `(p, a)`, i.e. it carries `e_a ⊗ e_p` to `e_p ⊗ e_a`. -/
def PointFlips (F : CodeFamily σ) (s : σ) (p : F.X s) : Prop :=
  ∀ (t : σ) (a : F.X t) (i : F.X t × F.X s), F.cross t s (p, a) i = if i = (a, p) then 1 else 0

/-- **The reader of a carrier by a pointed code** (Lemma 13.19 and Theorem 15.11): `ρ_j` is the block of the
passage of `s` through the carrier at output `p` and input `j`. -/
def Carrier.pointReader {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (s : σ)
    (p : F.X s) (flips : F.PointFlips s p) : F.Reader P s where
  proj j := passageBlock (P.pass s) p j
  herm j := (P.magic s).hermitian p j
  orth j j' := (P.magic s).rowProduct p j j'
  sum := (P.magic s).rowSum p
  natural t a c x := by
    have braid := P.braid t s c a x p
    have left : (∑ i : F.X t × F.X s, F.cross t s (p, a) i •
        (passageBlock (P.pass t) i.1 c * passageBlock (P.pass s) i.2 x)) =
        passageBlock (P.pass t) a c * passageBlock (P.pass s) p x := by
      rw [Finset.sum_eq_single (a, p)]
      · simp only [flips t a (a, p), ite_true, one_smul]
      · intro i _ hi
        simp only [flips t a i, hi, ite_false, zero_smul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [left] at braid
    rw [braid, Fintype.sum_prod_type, Finset.sum_comm]
    rfl

end CodeFamily

end SymPlGH.Evaluation.Frames
