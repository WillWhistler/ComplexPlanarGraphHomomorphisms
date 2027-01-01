module

public import SymPlGH.Decision.Compile.Bal.OddCol.SizeTL
public import SymPlGH.Decision.Compile.Bal.OddCol.GenCount
public import SymPlGH.Decision.Bounded.PairShapeB
public import SymPlGH.Decision.Loops.Cut.OddGraded

/-!
# The size integers of the odd column supply

Theorem 45.2 with Lemma 43.8 and Theorem 44.4: the integers that bound the completed skeletons of the sorted odd
branch, as functions of the
integers `x` of the code and of the bounds `B` of the skeleton and `N` of the summands of the graded realization.

* `oQ`, `oK`, `oP`, `oL`, `oA`, `oDA`, `oU`, `oTabN`, `oDm`: `q = q_in^4`, `k = q^(2q)`, `p`, the cutoff `ℓ`, the chain
  length `4q + 4`, the word length of the decoding, `u = 2^n w`, the table count and the realized sizes;
* `oTab`: the size parameters of the graded table at the cut letters (`cutTab_sizes`);
* `oN0`: the number of slots of the skeleton, the column part and the decoding slots (hypothesis `hN` of the
  completion);
* `oSlotX`, `oSlotLt`, `oGl`, `oTL`: the bounds of the entries of the appended slots (`tlNorm_le`);
* `oCD`, `oGP`: the sizes of the codes of the column table and of the grading part;
* `oExtN`: the size of the data of the extension, the third argument of `oddExtB` (hypothesis `hnorm` of the
  completion).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Decision.Bounded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut

/-! ### The integers of the code -/

/-- `q = q_in^4`. -/
def oQ (x : OddInts) : ℕ := oddTableQ x.1 x.2.1
/-- `k = q^(2q)`. -/
def oK (x : OddInts) : ℕ := oddTableK (oQ x)
/-- `p = max k (kq)^3`. -/
def oP (x : OddInts) : ℕ := oddDimP (oQ x)
/-- The cutoff `ℓ = max 4 ((wl + 2)(2k - 1))`. -/
def oL (x : OddInts) : ℕ := max 4 ((oddWordLen (oQ x) x.2.1 x.2.2.1 + 2) * (2 * oK x - 1))
/-- The chain length `4q + 4` of the alphabet letters. -/
def oA (x : OddInts) : ℕ := 4 * oQ x + 4
/-- The word length `wl + 2h` of the decoding. -/
def oDA (x : OddInts) : ℕ := oddWordLen (oQ x) x.2.1 x.2.2.1 + 2 * x.2.1
/-- The representative length `u = 2^n w`. -/
def oU (x : OddInts) : ℕ := oddTableU (oQ x) x.2.1 x.2.2.1
/-- The number of representatives of the table. -/
def oTabN (x : OddInts) : ℕ := oddTableN (oQ x) x.2.1
/-- The realized size of the letters of the sum of the corners. -/
def oDl (x : OddInts) : ℕ := max (pDl (2 * oQ x + oK x) (oK x * (oP x ^ 3 + 1)))
  (pRm (2 * oQ x + oK x) (oK x * (oP x ^ 3 + 1)) (oK x))
/-- **The realized sizes** of the letters and of the outer letters of the cut table. -/
def oDm (x : OddInts) : ℕ := max (oDl x) (oddDmS (oK x) (oL x) (oP x) (oK x))

/-! ### The size parameters of the cut table -/

/-- The number of factors: at most `k²` at each of at most `k` corners. -/
def oNF (x : OddInts) : ℕ := oK x * oK x ^ 2
/-- The orders of the factors. -/
def oFB (x : OddInts) : ℕ := LoopGraph.facBound (oK x) (oL x)
/-- The letters of the presented objects: at least four. -/
def oW (x : OddInts) : ℕ := max 4 (oddW (oK x) (oL x) (oA x))
/-- The letters of the strings and the exponents. -/
def oS (x : OddInts) : ℕ := max (inStrLen (oK x) (oL x)) (max (oNF x) (oFB x))

/-- **The size parameters of the cut table**, at the bound `N` of the summands and input letters of the realization:
`2 + 2^(2q + 1)` letters of the shape, the outer letters, the sizes `oDm`, the factors, `N + 3k² + k` summands, input
letters and bridges, `oW` leaves and `oS` letters. -/
def oTab (x : OddInts) (N : ℕ) : TabSz :=
  ⟨2 + 2 ^ (2 * oQ x + 1), 2 + (4 * oNF x + rulesB (oNF x) + 2 * (N + 3 * oK x ^ 2 + oK x)) + 2 * oK x, oDm x,
    oNF x, oFB x, N + 3 * oK x ^ 2 + oK x, oW x, oS x⟩

/-! ### The slots -/

/-- The leaves of the answer summands of the decoding. -/
def oWa (x : OddInts) (N : ℕ) : ℕ :=
  (oDA x + 4) * (2 + redB ((oDA x + 4) * ((oTab x N).S + 2))) *
    ((oTab x N).W + 2) ^ ((oDA x + 4) * ((oTab x N).S + 2) + 2)

/-- **The number of slots of the skeleton, the column part and the decoding slots** (hypothesis `hN` of the completion)
at the skeleton bound `B`. -/
def oN0 (x : OddInts) (B N : ℕ) : ℕ :=
  B + colPreB (oK x) (oTabN x + 1) (2 * oddGensN x.1 x.2.1 + 2 * x.2.1) (oddLeafN x + 1) +
    decPartB (oTabN x + 1) (oK x) (oDA x + 4) (GradTab.ansCardB (oTab x N).N (oTab x N).W (oTab x N).S (oDA x))
      (oWa x N) B

/-- **The bound on the rows and columns of the appended slots**: the column part, the decoding slots and the slots of
the graded table. -/
def oSlotX (x : OddInts) (B N : ℕ) : ℕ :=
  (B + 1 + oQ x * oQ x + oQ x + (oDm x + 1) ^ (2 * oU x + 2 * x.2.1 + 3)) +
    (oQ x * oQ x + (oDm x + 1) * ((B + 1) ^ (2 + oWa x N * (B + 2)) *
      (oDm x + 1) ^ ((oTab x N).S * (oDA x + 4) + 2))) +
    (oDm x + 1) ^ ((oTab x N).W + (oTab x N).S + (oTab x N).fB + 4)

/-- The bound on the literal entries of the appended slots. -/
def oSlotLt (x : OddInts) (B : ℕ) : ℕ := (B + oDm x) * (numC01 + 3)

/-- The number of slots of the graded table. -/
def oGl (x : OddInts) (N : ℕ) : ℕ := offSB (oTab x N)

/-- **The size of the entries of the appended slots.** -/
def oTL (x : OddInts) (B N : ℕ) : ℕ :=
  (oN0 x B N + oGl x N) * (2 * oSlotX x B N + oSlotLt x B + 2)

/-! ### The codes and the data of the extension -/

/-- The size of the codes of the column table. -/
def oCD (x : OddInts) : ℕ :=
  colDataB (2 + 2 ^ (2 * oQ x + 1) + 2) (oTabN x + 1) (oU x) (oddLeafN x + 1) (2 * oddGensN x.1 x.2.1 + 2 * x.2.1)

/-- The size of the grading part. -/
def oGP (x : OddInts) (B N : ℕ) : ℕ := gpB (oTab x N) (oN0 x B N)

/-- **The size of the data of the extension** of a completed skeleton, the third argument of `oddExtB`
(hypothesis `hnorm` of the completion). -/
def oExtN (x : OddInts) (B N : ℕ) : ℕ :=
  oTL x B N + oGP x B N + oCD x + oddCycN x.1 x.2.1 + oN0 x B N

end SymPlGH.Decision.Compile.Bal.OddCol
