module

public import SymPlGH.Even.Direct.Table.TableWordFolds
public import SymPlGH.Even.Direct.WordCupAppend
public import SymPlGH.Even.Direct.StripCat
public import SymPlGH.Even.Direct.Table.TableWordFoldReps

/-!
# The strip coupon as a bent fold of rail passages

Lemma 14.23 (the strip `p_W` of a strand on an old word), Section 14 (the
passage of a word is the ordered composite of the passages of its letters) and Lemma 14.37 (the mate of the
passage `r` through `L^v` has at `x^v (x) b -> j (x) z^v` the coefficient `conj(r[x, j; b, z])`, the entry of
`r^(-1)` from `b (x) z` to `x (x) j`, and the last move, an evaluation bend, takes no conjugation).
The strip coupon of the
table is the state on `[leg, Y, legᵛ, Yᵛ]` whose entry at `(i, y, j, yt)` is the block `h^Y_(j i)` at
`(y, reverse yt)` (`ReplayTable.stripEntry`: the output index on `Y`, the input index on the flagged `Yᵛ`). In the datum it is the genuine cup of `leg Y` followed, on the dual
half `Yᵛ legᵛ`, by the passage of the dual rail `legᵛ` from the right through the dual letters, the letter coupons of
that passage having the blocks of the letters of `Y`, read with the output index of the block on the letter of `Y`
(`bentStrip`).

* `rotEntry_wordBlock`: the passage of the dual rail through `Yᵛ`, entered at the right, read at reversed index
  lists, is the block of `Y`.
* `mapRep_bentStrip`: the bent strip represents the strip entry; the letter passages are read only on the
  letters of `Y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

section Entries

variable {n : ℕ} {K : Type} [CommRing K] (dim : Fin n → ℕ) (rr : Fin n)

end Entries

section Cup

variable {n : ℕ} {S : CouponSignature n} {dim : Fin n → ℕ} {K : Type} [CommRing K] {lo : Letter → Fin n}

end Cup

section Bent

variable {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n)
  (letterCup : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)])
  (rr : Fin n) (tp : Letter → ℕ → Fin S.coupons)
  (tin : ∀ x M, S.input (tp x M) = [lo x, rr]) (tout : ∀ x M, S.output (tp x M) = [rr, lo x])

/-- The middle word of the bent strip, regrouped. -/
theorem bentStrip_mid (leg : Letter) (hr : lo (dualLetter leg) = rr) (Y : Word) :
    ((leg :: Y) ++ WordNode.dualWord (leg :: Y)).map lo =
      (leg :: Y).map lo ++ ((WordNode.dualWord Y).map lo ++ [rr]) := by
  rw [dualWord_cons]
  simp [← hr, dualLetter]

/-- The output word of the bent strip, regrouped. -/
theorem bentStrip_out (leg : Letter) (hr : lo (dualLetter leg) = rr) (Y : Word) :
    (leg :: Y).map lo ++ (rr :: (WordNode.dualWord Y).map lo) =
      (leg :: Y ++ dualLetter leg :: WordNode.dualWord Y).map lo := by
  simp [hr]

variable {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}

end Bent

end SymPlGH.Record.Direct
