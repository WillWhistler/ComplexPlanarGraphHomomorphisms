module

public import SymPlGH.Decision.Loops.Cut.OddArith
public import SymPlGH.Decision.Bounded.PairShapeB
public import SymPlGH.Decision.Bounded.SharpB
public import SymPlGH.Decision.Bounds.TreeHeight
public import SymPlGH.Decision.Spaces.Graded.SharpPairG
public import SymPlGH.Decision.Spaces.Graded.GenNSharpAll
public import SymPlGH.Decision.Spaces.Graded.SymHsymUnits
public import SymPlGH.Decision.Bounded.ExtBound

/-!
# The integers of the odd column supply at the sum of the corners (Section 44)

Theorem 44.4 with Theorem 43.9; Lemmas 43.1 and 43.2, as integers only:

* `oddD0`: the largest total word length of the memberships of the graded realization (`oddD0_primrec'`);
* `sumGl`, `sumA`, `sumM`: the length function, the index bound and the stable length of the sharp data at a sum of
  corners;
* `oddD0W`, `detDF`: the word length of the memberships with one bound on the summands of the presented objects, and
  the word length at the generators of a stable length together with a fixed bound `dF` of the prescribed pairs;
* `detE`, `detC`, `detM`, `detMg`, `detD0`, `detE0At`, `detE0`, `detGsN`: the leaves, the stable length, the word
  length of the memberships, the expression bound and the number of the generators at the sum of the corners of the
  detector setups, as functions of `(n, p, k, ℓ, a, dF)`; all of them are computable (`detBounds_computable`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops.Cut

/-- **The largest total word length of the memberships of the graded realization** (Theorem 44.4: `d₀ ≥ 2` is the
largest total word length over the listed pairs): the outside actions and wraps of the generators, the checks
of the rules, the overlap comparisons and the range projections of the input letters. -/
def oddD0 (k ℓ a mg : ℕ) : ℕ :=
  max (3 * wrapLen k ℓ a) (max (wrapLen k ℓ a * mg)
    (max (2 * (ruleCL k ℓ + 2) + 2 * wrapLen k ℓ a ^ ruleLen k ℓ)
      (max (2 * (1 + redB (oddWo k ℓ) * (wrapLen k ℓ a ^ oddWo k ℓ * (ruleCL k ℓ + 2))) +
          wrapLen k ℓ a ^ oddWo k ℓ)
        (2 * (inCL k ℓ + 2) + wrapLen k ℓ a ^ inStrLen k ℓ))))

section Primrec

open SymPlGH.Algorithm

variable {α : Type} [Primcodable α] {f₁ f₂ f₃ f₄ : α → ℕ}

/-- The odd-column length `oddD0` is primitive recursive in its four arguments. -/
theorem oddD0_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) :
    Primrec fun a => oddD0 (f₁ a) (f₂ a) (f₃ a) (f₄ a) := by
  unfold oddD0
  have hw := wrapLen_primrec' h₁ h₂ h₃
  have hB := Primrec.nat_add.comp (ruleCL_primrec' h₁ h₂) (Primrec.const 2)
  have hWo := oddWo_primrec' h₁ h₂
  have hwo := primrec₂_natPow.comp hw hWo
  exact Primrec.nat_max.comp (Primrec.nat_mul.comp (Primrec.const 3) hw)
    (Primrec.nat_max.comp (Primrec.nat_mul.comp hw h₄)
      (Primrec.nat_max.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hB)
          (Primrec.nat_mul.comp (Primrec.const 2) (primrec₂_natPow.comp hw (ruleLen_primrec' h₁ h₂))))
        (Primrec.nat_max.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
            (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (redB_primrec' hWo)
              (Primrec.nat_mul.comp hwo hB)))) hwo)
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
            (Primrec.nat_add.comp (inCL_primrec' h₁ h₂) (Primrec.const 2)))
            (primrec₂_natPow.comp hw (inStrLen_primrec' h₁ h₂))))))

end Primrec

end SymPlGH.Decision.Loops.Cut

noncomputable section

namespace SymPlGH.Decision.Bounded

/-- **The length function of the sharp data at the sum** (Lemma 43.8): `2m + 2e + 4` and the total symmetric suffix
length `2 + (e + 2) D (m + c)` of the memberships at the word length `D (m + c)`, `e = pE n`. -/
def sumGl (n : ℕ) (D : ℕ → ℕ) (c m : ℕ) : ℕ := 2 * m + 2 * pE n + 4 + (2 + (pE n + 2) * D (m + c))

/-- **The bound on the index of the stable length at the sum** (Lemma 43.8): the total dimension of the
endomorphism spaces and the height of the tree of exponent vectors in `2 (k² + 1) p₀²` coordinates. -/
def sumA (n p k : ℕ) (D : ℕ → ℕ) (c : ℕ) : ℕ :=
  pRQ n p k + SymPlGH.Decision.Bounds.treeHeight (2 * (k * k + 1) * pP0 n p k * pP0 n p k)
    (fun j => sharpSeq (sumGl n D c) (pRQ n p k + (j + 1)))

/-- **The bound on the stable length at the sum.** -/
def sumM (n p k : ℕ) (D : ℕ → ℕ) (c : ℕ) : ℕ := sharpSeq (sumGl n D c) (sumA n p k D c)

end SymPlGH.Decision.Bounded

end

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.OddCol

/-- **The leaves of the words of the blocks at the sum of the corners**: `e = pE (n + k) + 1` (Theorem 43.9 at the
integers `(n + k, k (p³ + 1), k)` of the sum). -/
def detE (n k : ℕ) : ℕ := Bounded.pE (n + k) + 1

/-- **The offset of the leaves of the generators over the stable length**: `c = e + 4`, so that the generators of the
sharp data at a stable length `m` have at most `max (4, e + 3, m + 3) ≤ m + c` leaves Lemmas 43.2 and 43.8. -/
def detC (n k : ℕ) : ℕ := detE n k + 4

/-- **The largest total word length of the memberships of a graded realization whose presented objects have
summands of at most `W = oddW k ℓ a` leaves**, at generators of at most `t` leaves (Section 44): `oddD0` with the one
bound `W` in place of the bounds of the wraps, of the objects `B_r` and of the objects `A_Z`: the outside actions and
the second cups `3W + 1`, the wraps of the generators `W t`, the checks `2W + 2W^{ruleLen}`, the overlap
comparisons `2 (1 + redB(oddWo) W^{oddWo} W) + W^{oddWo}` and the range projections of the input letters
`2W + W^{inStrLen}`. -/
def oddD0W (k ℓ a t : ℕ) : ℕ :=
  max (3 * Loops.Cut.oddW k ℓ a + 1) (max (Loops.Cut.oddW k ℓ a * t)
    (max (2 * Loops.Cut.oddW k ℓ a + 2 * Loops.Cut.oddW k ℓ a ^ Loops.Cut.ruleLen k ℓ)
      (max (2 * (1 + Loops.Cut.redB (Loops.Cut.oddWo k ℓ) *
          (Loops.Cut.oddW k ℓ a ^ Loops.Cut.oddWo k ℓ * Loops.Cut.oddW k ℓ a)) +
          Loops.Cut.oddW k ℓ a ^ Loops.Cut.oddWo k ℓ)
        (2 * Loops.Cut.oddW k ℓ a + Loops.Cut.oddW k ℓ a ^ Loops.Cut.inStrLen k ℓ))))

/-- **The word length of the memberships at generators of at most `t` leaves** (Theorem 44.4 and
Lemma 43.8): the largest of
the fixed bound `dF` of the prescribed pairs, `oddD0W k ℓ a t` and `oddD0 k ℓ a t`. -/
def detDF (k ℓ a dF t : ℕ) : ℕ := max dF (max (oddD0W k ℓ a t) (Loops.Cut.oddD0 k ℓ a t))

/-- **The bound on the stable length at the sum of the corners** (Lemma 43.8): `sumM` at the integers
`(n + k, k (p³ + 1), k)` of the sum, for the word-length function `detDF k ℓ a dF` of the memberships at the leaves
`m + c` of the generators. -/
def detM (n p k ℓ a dF : ℕ) : ℕ := Bounded.sumM (n + k) (k * (p ^ 3 + 1)) k (detDF k ℓ a dF) (detC n k)

/-- **The bound on the leaves of the generators at the sum of the corners**: `M + c`. -/
def detMg (n p k ℓ a dF : ℕ) : ℕ := detM n p k ℓ a dF + detC n k

/-- **The bound on the word length of the memberships at the sum of the corners** (Theorem 44.4): `detDF` at the leaves
`M + c` of the generators. -/
def detD0 (n p k ℓ a dF : ℕ) : ℕ := detDF k ℓ a dF (detMg n p k ℓ a dF)

/-- **The expression bound at the sum of the corners at a stable length `m`** (Lemmas 43.1, 43.2 and 43.8):
`sharpBound` with at most `blockBound (n + k)` blocks on words of at most `e` leaves, the word length
`d₀ = detDF k ℓ a dF (m + c)`, the dimension bound `pairN` of the Hom spaces between normal words of total symmetric
suffix length `2 + (e + 1) d₀`, and the expression bound `symEsU p₀ m (3 + (e + 1) d₀ + (m + 1))` of the symmetric
maps. -/
def detE0At (n p k ℓ a dF m : ℕ) : ℕ :=
  Spaces.Graded.sharpBound (Spaces.Pair.PairSetup.blockBound (n + k)) (detE n k)
    (detDF k ℓ a dF (m + detC n k))
    (Spaces.Graded.pairN k
      (max (Bounded.pDl (n + k) (k * (p ^ 3 + 1))) (Bounded.pRm (n + k) (k * (p ^ 3 + 1)) k))
      (2 + (detE n k + 1) * detDF k ℓ a dF (m + detC n k)))
    (Spaces.Graded.symEsU (Bounded.pP0 (n + k) (k * (p ^ 3 + 1)) k) m
      (3 + (detE n k + 1) * detDF k ℓ a dF (m + detC n k) + (m + 1)))

/-- **The expression bound at the sum of the corners**: the largest `detE0At` over the stable lengths `m ≤ M` (the
expression bound of the symmetric maps need not be monotone in `m`). -/
def detE0 (n p k ℓ a dF : ℕ) : ℕ := Bounded.maxEnum .nat (detE0At n p k ℓ a dF) (detM n p k ℓ a dF)

/-- **The bound on the number of generators at the sum of the corners** (Lemmas 43.2 and 43.8): the swaps and the
passages, the blocks and the maps `b` over at most `pNl n` remainders, the two cups and the listed states, at most
`(k² + 1) p₀^j` of them on each of the right-nested words of length `j ≤ M`. -/
def detGsN (n p k ℓ a dF : ℕ) : ℕ :=
  6 + 2 * Bounded.pNl n + Bounded.pNl n * (Bounded.pNl n * Spaces.Pair.PairSetup.blockBound (n + k)) +
    Bounded.pNl n * (Bounded.pNl n * Bounded.pNb (n + k) (k * (p ^ 3 + 1)) k) +
    (k * k + 1) * (2 ^ (detM n p k ℓ a dF + 1) * Bounded.pP0 (n + k) (k * (p ^ 3 + 1)) k ^ detM n p k ℓ a dF)

end SymPlGH.Decision.Compile.Bal.OddCol

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Algorithm SymPlGH.Algorithm.Language

/-! ### Primitive recursive pieces -/

section Prim

variable {α : Type} [Primcodable α]

/-- `Spaces.Graded.sharpBound` is primitive recursive as a function of the tuple of its arguments. -/
theorem sharpBound_primrec : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
    Spaces.Graded.sharpBound x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hB : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.1 := Primrec.fst
  have he : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hd : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hN : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hE : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hK : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => max 1 x.1 ^ x.2.2.1 :=
    primrec₂_natPow.comp (Primrec.nat_max.comp (Primrec.const 1) hB) hd
  have hS : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => Spaces.Graded.sharpSz x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
    unfold Spaces.Graded.sharpSz
    exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 16)
        (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.nat_add.comp he (Primrec.const 1))
          hd))) (Primrec.const 22)) hd))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hN (Primrec.nat_add.comp hE (Primrec.const 13)))
        (Primrec.const 1))) (Primrec.const 19)
  unfold Spaces.Graded.sharpBound
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp hK (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp hK (Primrec.nat_add.comp hS (Primrec.const 1))) (Primrec.const 1)) (Primrec.const 1)))
    (Primrec.const 1)

/-- `Spaces.Graded.pairN` is primitive recursive in its arguments. -/
theorem pairN_primrec' {fk fb fL : α → ℕ} (hk : Primrec fk) (hb : Primrec fb) (hL : Primrec fL) :
    Primrec fun a => Spaces.Graded.pairN (fk a) (fb a) (fL a) := by
  unfold Spaces.Graded.pairN
  have hm := Primrec.nat_max.comp hk hb
  have hr := Primrec.nat_mul.comp hm (Primrec.nat_max.comp hk
    (primrec₂_natPow.comp (Primrec.nat_max.comp (Primrec.const 1) hm) hL))
  exact Primrec.nat_mul.comp hr hr

/-- `Bounded.pE` is primitive recursive in its arguments. -/
theorem pE_primrec' {fn : α → ℕ} (hn : Primrec fn) : Primrec fun a => Bounded.pE (fn a) := by
  unfold Bounded.pE
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hn) (Primrec.const 2)

/-- `Bounded.sumGl` is primitive recursive in its arguments. -/
theorem sumGl_primrec' {fn fc : α → ℕ} {D : α → ℕ → ℕ} (hn : Primrec fn) (hc : Primrec fc) (hD : Primrec₂ D) :
    Primrec₂ fun a m => Bounded.sumGl (fn a) (D a) (fc a) m := by
  unfold Bounded.sumGl
  have hE := (pE_primrec' hn).comp (Primrec.fst (α := α) (β := ℕ))
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.nat_mul.comp (Primrec.const 2) hE))
    (Primrec.const 4)) (Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_add.comp hE (Primrec.const 2))
      (hD.comp Primrec.fst (Primrec.nat_add.comp Primrec.snd (hc.comp Primrec.fst)))))).to₂

/-- `Bounded.sharpSeq` is primitive recursive in its arguments. -/
theorem sharpSeq_primrec₂' {Gl : α → ℕ → ℕ} (hGl : Primrec₂ Gl) :
    Primrec₂ fun a j => Bounded.sharpSeq (Gl a) j := by
  have hG : Primrec₂ fun a m => 2 * (Gl a m + m) :=
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp hGl Primrec.snd)).to₂
  have h : Primrec₂ fun a j => (fun m => 2 * (Gl a m + m))^[j] 6 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 6) (hG.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact h.of_eq fun a j => (Bounded.mseq_eq_iterate _ 6 j).symm

end Prim

/-! ### The integers `(n, p, k, ℓ, a, dF)` -/

/-- The integers `(n, p, k, ℓ, a, dF)` of the bounds at the sum of the corners as a type of the language. -/
abbrev DetT : Ty := .prod .nat (.prod .nat (.prod .nat (.prod .nat (.prod .nat .nat))))

/-- The integers `(n, p, k, ℓ, a, dF)`. -/
abbrev DetInts : Type := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Taking the component `.1` of a tuple is primitive recursive. -/
theorem pr_dn : Primrec fun x : DetInts => x.1 := Primrec.fst
/-- Taking the component `.2.1` of a tuple is primitive recursive. -/
theorem pr_dp : Primrec fun x : DetInts => x.2.1 := Primrec.fst.comp Primrec.snd
/-- Taking the component `.2.2.1` of a tuple is primitive recursive. -/
theorem pr_dk : Primrec fun x : DetInts => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
/-- Taking the component `.2.2.2.1` of a tuple is primitive recursive. -/
theorem pr_dl : Primrec fun x : DetInts => x.2.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
/-- Taking the component `.2.2.2.2.1` of a tuple is primitive recursive. -/
theorem pr_da : Primrec fun x : DetInts => x.2.2.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
/-- Taking the component `.2.2.2.2.2` of a tuple is primitive recursive. -/
theorem pr_dF : Primrec fun x : DetInts => x.2.2.2.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

/-- The chain count `n + k` of the sum. -/
theorem pr_dn' : Primrec fun x : DetInts => x.1 + x.2.2.1 := Primrec.nat_add.comp pr_dn pr_dk

/-- The realized size `k (p³ + 1)` of the sum. -/
theorem pr_dp' : Primrec fun x : DetInts => x.2.2.1 * (x.2.1 ^ 3 + 1) :=
  Primrec.nat_mul.comp pr_dk (Primrec.nat_add.comp (primrec₂_natPow.comp pr_dp (Primrec.const 3)) (Primrec.const 1))

/-- `detC` is primitive recursive as a function of the tuple of its arguments. -/
theorem detC_primrec : Primrec fun x : DetInts => detC x.1 x.2.2.1 := by
  unfold detC detE
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (pE_primrec' pr_dn') (Primrec.const 1)) (Primrec.const 4)

/-- `detE` is primitive recursive as a function of the tuple of its arguments. -/
theorem detE_primrec : Primrec fun x : DetInts => detE x.1 x.2.2.1 := by
  unfold detE
  exact Primrec.nat_add.comp (pE_primrec' pr_dn') (Primrec.const 1)

/-- `oddD0W` is primitive recursive in its arguments. -/
theorem oddD0W_primrec' {α : Type} [Primcodable α] {fk fl fa ft : α → ℕ} (hk : Primrec fk) (hl : Primrec fl)
    (ha : Primrec fa) (ht : Primrec ft) : Primrec fun x => oddD0W (fk x) (fl x) (fa x) (ft x) := by
  unfold oddD0W
  have hW := Loops.Cut.oddW_primrec' hk hl ha
  have hWo := Loops.Cut.oddWo_primrec' hk hl
  exact Primrec.nat_max.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) hW) (Primrec.const 1))
    (Primrec.nat_max.comp (Primrec.nat_mul.comp hW ht)
      (Primrec.nat_max.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hW)
          (Primrec.nat_mul.comp (Primrec.const 2) (primrec₂_natPow.comp hW (Loops.Cut.ruleLen_primrec' hk hl))))
        (Primrec.nat_max.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
            (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (Loops.Cut.redB_primrec' hWo)
              (Primrec.nat_mul.comp (primrec₂_natPow.comp hW hWo) hW))))
            (primrec₂_natPow.comp hW hWo))
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hW)
            (primrec₂_natPow.comp hW (Loops.Cut.inStrLen_primrec' hk hl))))))

/-- The word-length function `detDF k ℓ a dF` of the memberships. -/
theorem detD_primrec : Primrec₂ fun (x : DetInts) (t : ℕ) => detDF x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 t := by
  unfold detDF
  exact (Primrec.nat_max.comp (pr_dF.comp Primrec.fst) (Primrec.nat_max.comp
    (oddD0W_primrec' (pr_dk.comp Primrec.fst) (pr_dl.comp Primrec.fst) (pr_da.comp Primrec.fst) Primrec.snd)
    (Loops.Cut.oddD0_primrec' (pr_dk.comp Primrec.fst) (pr_dl.comp Primrec.fst) (pr_da.comp Primrec.fst)
      Primrec.snd))).to₂

/-- The sequence of the stable lengths at the sum. -/
theorem detSeq_primrec : Primrec₂ fun (x : DetInts) (j : ℕ) =>
    Bounded.sharpSeq (Bounded.sumGl (x.1 + x.2.2.1) (detDF x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      (detC x.1 x.2.2.1)) j :=
  sharpSeq_primrec₂' (sumGl_primrec' pr_dn' detC_primrec detD_primrec)

/-- **The height of the tree of exponent vectors at the sum is computable** (Lemma 43.8). -/
theorem detTree_computable : Computable fun x : DetT.denote =>
    SymPlGH.Decision.Bounds.treeHeight
      (2 * (x.2.2.1 * x.2.2.1 + 1) * Bounded.pP0 (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1 *
        Bounded.pP0 (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1)
      (fun j => Bounded.sharpSeq (Bounded.sumGl (x.1 + x.2.2.1) (detDF x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
        (detC x.1 x.2.2.1)) (Bounded.pRQ (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1 + (j + 1))) := by
  have hp0 := Bounded.pP0_primrec' pr_dn' pr_dp' pr_dk
  have hrq := Bounded.pRQ_primrec' pr_dn' pr_dp' pr_dk
  have hK : Computable fun x : DetT.denote =>
      2 * (x.2.2.1 * x.2.2.1 + 1) * Bounded.pP0 (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1 *
        Bounded.pP0 (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1 :=
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp pr_dk pr_dk) (Primrec.const 1))) hp0) hp0).to_comp
  have hB : Computable₂ fun (x : DetT.denote) (j : ℕ) =>
      Bounded.sharpSeq (Bounded.sumGl (x.1 + x.2.2.1) (detDF x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
        (detC x.1 x.2.2.1)) (Bounded.pRQ (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1 + (j + 1)) :=
    (detSeq_primrec.comp Primrec.fst (Primrec.nat_add.comp (hrq.comp Primrec.fst)
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))).to_comp
  exact SymPlGH.Decision.Bounds.treeHeight_computable (σ := DetT) _ _ hK hB

/-- **The bound on the stable length at the sum is computable** (Lemma 43.8). -/
theorem detM_computable :
    Computable fun x : DetInts => detM x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have hA : Computable fun x : DetInts =>
      Bounded.sumA (x.1 + x.2.2.1) (x.2.2.1 * (x.2.1 ^ 3 + 1)) x.2.2.1
        (detDF x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) (detC x.1 x.2.2.1) :=
    Primrec.nat_add.to_comp.comp (Bounded.pRQ_primrec' pr_dn' pr_dp' pr_dk).to_comp detTree_computable
  exact (detSeq_primrec.to_comp.comp Computable.id hA).of_eq fun _ => rfl

/-! ### The four bounds -/

/-- The integer `detMg` of the odd column supply is computable from its six integer inputs. -/
theorem detMg_computable :
    Computable fun x : DetInts => detMg x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  (Primrec.nat_add.to_comp.comp detM_computable detC_primrec.to_comp).of_eq fun _ => rfl

/-- The integer `detD0` of the odd column supply is computable from its six integer inputs. -/
theorem detD0_computable :
    Computable fun x : DetInts => detD0 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  (detD_primrec.to_comp.comp Computable.id detMg_computable).of_eq fun _ => rfl

/-- The expression bound at a stable length `m` is computable in `((n, p, k, ℓ, a, dF), m)`. -/
theorem detE0At_computable : Computable fun y : DetInts × ℕ =>
    detE0At y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2.1 y.1.2.2.2.2.1 y.1.2.2.2.2.2 y.2 := by
  have hx : Primrec fun y : DetInts × ℕ => y.1 := Primrec.fst
  have hm : Primrec fun y : DetInts × ℕ => y.2 := Primrec.snd
  have hn' := pr_dn'.comp hx
  have hp' := pr_dp'.comp hx
  have hk := pr_dk.comp hx
  have he := detE_primrec.comp hx
  have hd₀ := detD_primrec.comp hx (Primrec.nat_add.comp hm (detC_primrec.comp hx))
  have hed := Primrec.nat_mul.comp (Primrec.nat_add.comp he (Primrec.const 1)) hd₀
  have hN := pairN_primrec' hk (Primrec.nat_max.comp (Bounded.pDl_primrec' hn' hp' hk)
    (Bounded.pRm_primrec' hn' hp' hk)) (Primrec.nat_add.comp (Primrec.const 2) hed)
  have hL := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 3) hed)
    (Primrec.nat_add.comp hm (Primrec.const 1))
  have hEs := Spaces.Graded.symEsU_computable.comp ((Bounded.pP0_primrec' hn' hp' hk).to_comp.pair
    (hm.to_comp.pair hL.to_comp))
  exact (sharpBound_primrec.to_comp.comp ((Bounded.blockBound_primrec.comp hn').to_comp.pair
    (he.to_comp.pair (hd₀.to_comp.pair (hN.to_comp.pair hEs))))).of_eq fun _ => rfl

/-- The integer `detE0` of the odd column supply is computable from its six integer inputs. -/
theorem detE0_computable :
    Computable fun x : DetInts => detE0 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have h := Bounded.maxEnum_computable (α := DetInts) .nat
    (f := fun x m => detE0At x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 m) detE0At_computable
    detM_computable
  exact h.of_eq fun _ => rfl

/-- The integer `detGsN` of the odd column supply is computable from its six integer inputs. -/
theorem detGsN_computable :
    Computable fun x : DetInts => detGsN x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have hx : Primrec fun y : DetInts × ℕ => y.1 := Primrec.fst
  have hM : Primrec fun y : DetInts × ℕ => y.2 := Primrec.snd
  have hn := pr_dn.comp hx
  have hn' := pr_dn'.comp hx
  have hp' := pr_dp'.comp hx
  have hk := pr_dk.comp hx
  have hNl := Bounded.pNl_primrec' hn hp' hk
  have hNb := Bounded.pNb_primrec' hn' hp' hk
  have hp0 := Bounded.pP0_primrec' hn' hp' hk
  have hbb := Bounded.blockBound_primrec.comp hn'
  have hG : Primrec fun y : DetInts × ℕ =>
      6 + 2 * Bounded.pNl y.1.1 + Bounded.pNl y.1.1 * (Bounded.pNl y.1.1 *
        Spaces.Pair.PairSetup.blockBound (y.1.1 + y.1.2.2.1)) +
      Bounded.pNl y.1.1 * (Bounded.pNl y.1.1 *
        Bounded.pNb (y.1.1 + y.1.2.2.1) (y.1.2.2.1 * (y.1.2.1 ^ 3 + 1)) y.1.2.2.1) +
      (y.1.2.2.1 * y.1.2.2.1 + 1) * (2 ^ (y.2 + 1) *
        Bounded.pP0 (y.1.1 + y.1.2.2.1) (y.1.2.2.1 * (y.1.2.1 ^ 3 + 1)) y.1.2.2.1 ^ y.2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 6)
      (Primrec.nat_mul.comp (Primrec.const 2) hNl)) (Primrec.nat_mul.comp hNl (Primrec.nat_mul.comp hNl hbb)))
      (Primrec.nat_mul.comp hNl (Primrec.nat_mul.comp hNl hNb)))
      (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hk hk) (Primrec.const 1))
        (Primrec.nat_mul.comp (primrec₂_natPow.comp (Primrec.const 2) (Primrec.nat_add.comp hM (Primrec.const 1)))
          (primrec₂_natPow.comp hp0 hM)))
  exact (hG.to_comp.comp (Computable.id.pair detM_computable)).of_eq fun _ => rfl

end SymPlGH.Decision.Compile.Bal.OddCol
