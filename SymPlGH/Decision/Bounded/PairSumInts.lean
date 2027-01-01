module

public import SymPlGH.Decision.Bounded.PairCorner

/-!
# The integers of the bounded pair theorem at a sum of corners (Section 44)

See Section 44. At a sum of at most `k` corners, each with the integers `(n, p, k)` of Theorem 43.9
(at most `n` generators, restricted words of length `ℓ` with at most `p^ℓ k` coordinates, restricted central letters
with at most `p³`), the letters and remainders of the sum are orthogonal sums of at most `k` letters and remainders of
the corners, and the decompositions of products of two remainders of the sum are the decompositions of the corners side
by side. The bounded pair theorem is applied at the integers `sumInts (n, p, k, …) = (n + k, k (p³ + 1), k, …)`:
`n + k` bounds the number of generators and, through `blockBound`, the number of blocks of a decomposition, and
`k (p³ + 1)` the dimensions of the letters and remainders of the sum.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Bounded

open SymPlGH.Decision.Compile.Bal

/-- **The integers of the bounded pair theorem at a sum of at most `k` corners**: `(n, p, k, …)` becomes
`(n + k, k (p³ + 1), k, …)`. -/
def sumInts (x : PairInts) : PairInts := (x.1 + x.2.2.1, x.2.2.1 * (x.2.1 ^ 3 + 1), x.2.2)

/-- **The size bound at a sum of corners**: `pairNorm` at `sumInts`. -/
def pairNormS (x : PairInts) : ℕ := pairNorm (sumInts x)

/-- **The index bound at a sum of corners**: `pairBnd` at `(n + k, k (p³ + 1), k, dG, cnt)`. -/
def pairBndS (x : SkelInts) : ℕ := pairBnd (x.1 + x.2.2.1, x.2.2.1 * (x.2.1 ^ 3 + 1), x.2.2)

/-- The function `sumInts` is primitive recursive. -/
theorem sumInts_primrec : Primrec sumInts := by
  have hk : Primrec fun x : PairInts => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp : Primrec fun x : PairInts => x.2.1 := Primrec.fst.comp Primrec.snd
  exact Primrec.pair (Primrec.nat_add.comp Primrec.fst hk)
    (Primrec.pair (Primrec.nat_mul.comp hk (Primrec.nat_add.comp
      (SymPlGH.Algorithm.primrec₂_natPow.comp hp (Primrec.const 3)) (Primrec.const 1)))
      (Primrec.snd.comp Primrec.snd))

/-- The shape-norm bound `pairNormS` of the bounded pair theorem at a sum of corners is computable. -/
theorem pairNormS_computable : Computable pairNormS :=
  (pairNorm_computable.comp sumInts_primrec.to_comp).of_eq fun _ => rfl

/-- The skeleton bound `pairBndS` of the bounded pair theorem at a sum of corners is computable. -/
theorem pairBndS_computable : Computable pairBndS := by
  have hk : Primrec fun x : SkelInts => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp : Primrec fun x : SkelInts => x.2.1 := Primrec.fst.comp Primrec.snd
  have h : Primrec fun x : SkelInts => ((x.1 + x.2.2.1, x.2.2.1 * (x.2.1 ^ 3 + 1), x.2.2) : SkelInts) :=
    Primrec.pair (Primrec.nat_add.comp Primrec.fst hk)
      (Primrec.pair (Primrec.nat_mul.comp hk (Primrec.nat_add.comp
        (SymPlGH.Algorithm.primrec₂_natPow.comp hp (Primrec.const 3)) (Primrec.const 1)))
        (Primrec.snd.comp Primrec.snd))
  exact (pairBnd_computable.comp h.to_comp).of_eq fun _ => rfl

end SymPlGH.Decision.Bounded
