module

public import SymPlGH.Decision.Compile.Bal.OddCol.SizeMemsComp
public import SymPlGH.Decision.Compile.Bal.OddCol.PalLits
public import SymPlGH.Decision.Bounded.PairSumInts
public import SymPlGH.Decision.Compile.Bal.OddCol.SizeReq

/-!
# The counts of the odd column supply

Theorems 44.4 and 45.2 and Lemma 43.8: ill-typed descriptions are discarded, and the remaining shape is bounded by
enumerating natural entries up to the bound. The odd column supply lists its data within the
integers `oddParams x` of the code: `cnt =
x.2.2.2.1` for the declared slots and the generators of the whole category, `litN = x.2.2.2.2.1` for the literal
entries of the declared slots and `extraN = x.2.2.2.2.2` for the appended slots and the further identities of the
completed skeleton, and the grading part has size at most `oddGB x`. The integers of a code fit the supply
(`OddFits`) when `cnt`, `litN` and `extraN` dominate the counts `oddCntN`, `oddLitN`, `oddExtraN` of
`q_in = x.1`, the period `h = x.2.1`, the leaf bound `w = x.2.2.1` (and, for `oddExtraN`, of `cnt`):

* `maxUpTo`: the maximum of a function at the arguments up to a bound;
* `oddNSX`: the summand bound of the graded realization at the sum of the corners, at most `3k²` input letters and at
  most `2q` chains (`le_oddNSX`);
* `oddCntX`: the declared slots, `oddGensN + 2h`, and the generators at the sum of the corners, `detGsN`;
* `oddExtAt`, `oddGBAt`: the enumeration bound of the extension of a completed skeleton, as a function of the literal
  bound, and the size bound of the grading part, at the skeleton bound `pairBndST (reqLenLib x)` and the summand
  bound `oddNSX`;
* `oddCntN`, `oddLitN`, `oddExtraN`, `oddGB`: the maxima of these at the values of `q_in` up to `x.1`, each at least its
  bound at `x` (`le_oddCntN`, `le_oddLitN`, `le_oddExtraN`, `le_oddGB`), nondecreasing in `q_in`
  (`oddCntN_mono`, `oddLitN_mono`, `oddExtraN_mono`, `oddGB_mono`) and computable (`oddCntN_computable`,
  `oddLitN_computable`, `oddExtraN_computable`, `oddGB_computable`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Bounded SymPlGH.Algorithm

/-! ### Maxima -/

/-- The largest value of `f` at the arguments `0, …, n`. -/
def maxUpTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n + 1 => max (maxUpTo f n) (f (n + 1))

/-- Every value `f i` with `i ≤ n` is at most `maxUpTo f n`. -/
theorem le_maxUpTo (f : ℕ → ℕ) : ∀ {i n : ℕ}, i ≤ n → f i ≤ maxUpTo f n
  | i, 0, h => by rw [Nat.le_zero.1 h]; exact le_rfl
  | i, n + 1, h => by
    rcases Nat.lt_or_ge i (n + 1) with hi | hi
    · exact (le_maxUpTo f (Nat.lt_succ_iff.1 hi)).trans (le_max_left _ _)
    · rw [le_antisymm h hi]; exact le_max_right _ _

/-- The running maximum `maxUpTo f n` is monotone in `n`. -/
theorem maxUpTo_mono (f : ℕ → ℕ) : ∀ {n n' : ℕ}, n ≤ n' → maxUpTo f n ≤ maxUpTo f n'
  | n, 0, h => by rw [Nat.le_zero.1 h]
  | n, n' + 1, h => by
    rcases Nat.lt_or_ge n (n' + 1) with hn | hn
    · exact (maxUpTo_mono f (Nat.lt_succ_iff.1 hn)).trans (le_max_left _ _)
    · rw [le_antisymm h hn]

/-- The running maximum unfolds as a recursion on `n`. -/
theorem maxUpTo_eq_rec (f : ℕ → ℕ) (n : ℕ) :
    maxUpTo f n = Nat.rec (motive := fun _ => ℕ) (f 0) (fun y IH => max IH (f (y + 1))) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [maxUpTo, ih]

/-- `maxUpTo` is computable in its arguments. -/
theorem maxUpTo_computable {β : Type} [Primcodable β] {f : ℕ × β → ℕ} (hf : Computable f) :
    Computable fun p : ℕ × β => maxUpTo (fun a' => f (a', p.2)) p.1 := by
  have h := Computable.nat_rec (σ := ℕ) Computable.fst (hf.comp (Computable.pair (Computable.const 0)
    Computable.snd)) (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.pair (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.fst)))).to₂
  refine h.of_eq fun p => ?_
  rw [maxUpTo_eq_rec]

/-! ### The bounds at the integers of a code -/

/-- **The summand bound of the graded realization at the sum of the corners** (for Theorem 44.4): the number
`oddNS` of the input letters and of the summands of the presentations, maximized over at most `3k²` input letters and
at most `2q` chains, at the realized sizes `oDl x` of the letters of the sum. -/
def oddNSX (x : OddInts) : ℕ :=
  maxUpTo (fun j => maxUpTo (fun g => oddNS j g (oK x) (oL x) (oA x) (oP x) (oK x) (oDl x)) (2 * oQ x))
    (3 * oK x ^ 2)

/-- Within the given counts, the slot count `oddNS` of the odd column is at most `oddNSX`. -/
theorem le_oddNSX (x : OddInts) {nJ nΓ : ℕ} (hJ : nJ ≤ 3 * oK x ^ 2) (hΓ : nΓ ≤ 2 * oQ x) :
    oddNS nJ nΓ (oK x) (oL x) (oA x) (oP x) (oK x) (oDl x) ≤ oddNSX x :=
  (le_maxUpTo (fun g => oddNS nJ g (oK x) (oL x) (oA x) (oP x) (oK x) (oDl x)) hΓ).trans
    (le_maxUpTo (fun j => maxUpTo (fun g => oddNS j g (oK x) (oL x) (oA x) (oP x) (oK x) (oDl x)) (2 * oQ x)) hJ)

/-- **The count of the declared slots and of the listed generators** (Section 44): the generators of the
cyclic palette and the encodings of the sorts, at most `oddGensN + 2h`, and the generators at the sum of the corners,
at most `detGsN` at `(2q, p, k, ℓ, 4q + 4, 2 oddQLen₀ x)`. -/
def oddCntX (x : OddInts) : ℕ :=
  oddGensN x.1 x.2.1 + 2 * x.2.1 + detGsN (2 * oQ x) (oP x) (oK x) (oL x) (oA x) (2 * oddQLen₀ x)

/-- **The bound of the extension of a completed skeleton** (Theorem 45.2, natural entries enumerated up to the
bound; Lemma 43.8) at the literal bound `LL` of the declared slots: the enumeration bound `oddExtB` at the index bound
`pairBndST (reqLenLib x)` of the skeleton and the size `oExtN` of the data, at the summand bound `oddNSX`. -/
def oddExtAt (x : OddInts) (LL : ℕ) : ℕ :=
  oddExtB (pairBndST (reqLenLib x) (oddParams x).skel) LL
    (oExtN x (pairBndST (reqLenLib x) (oddParams x).skel) (oddNSX x))

/-- **The bound of the grading part** (Lemma 43.8 and Theorem 44.4) at the skeleton bound and the summand bound
`oddNSX`. -/
def oddGBAt (x : OddInts) : ℕ := oGP x (pairBndST (reqLenLib x) (oddParams x).skel) (oddNSX x)

/-! ### The counts -/

/-- **The count of the declared slots and the generators of the whole category** of the odd column supply. -/
def oddCntN (a h w : ℕ) : ℕ := maxUpTo (fun a' => oddCntX (a', h, w, 0, 0, 0)) a

/-- **The bound on the literal entries of the declared slots** of the odd column supply. -/
def oddLitN (a h w : ℕ) : ℕ := maxUpTo (fun a' => oddLitX (a', h, w, 0, 0, 0)) a

/-- **The bound on the appended slots and the further identities** of the completed skeletons of the odd column
supply, at the count `c` of the declared slots and the generators. -/
def oddExtraN (a h w c : ℕ) : ℕ :=
  maxUpTo (fun a' => oddExtAt (a', h, w, c, 0, 0) (oddLitN a' h w)) a

/-- **The size bound of the grading part** of the odd column supply. -/
def oddGB (x : OddInts) : ℕ := maxUpTo (fun a' => oddGBAt (a', x.2)) x.1

/-- The count `oddCntX` of the odd column is at most its bound `oddCntN`. -/
theorem le_oddCntN (x : OddInts) : oddCntX x ≤ oddCntN x.1 x.2.1 x.2.2.1 :=
  le_maxUpTo (fun a' => oddCntX (a', x.2.1, x.2.2.1, 0, 0, 0)) le_rfl

/-- The literal count `oddLitX` of the odd column is at most its bound `oddLitN`. -/
theorem le_oddLitN (x : OddInts) : oddLitX x ≤ oddLitN x.1 x.2.1 x.2.2.1 :=
  le_maxUpTo (fun a' => oddLitX (a', x.2.1, x.2.2.1, 0, 0, 0)) le_rfl

/-- The extra identity count of the odd column is at most its bound `oddExtraN`. -/
theorem le_oddExtraN (x : OddInts) :
    oddExtAt x (oddLitN x.1 x.2.1 x.2.2.1) ≤ oddExtraN x.1 x.2.1 x.2.2.1 x.2.2.2.1 :=
  le_maxUpTo (fun a' => oddExtAt (a', x.2.1, x.2.2.1, x.2.2.2.1, 0, 0) (oddLitN a' x.2.1 x.2.2.1)) le_rfl

/-- The grading bound `oddGBAt` of the odd column is at most `oddGB`. -/
theorem le_oddGB (x : OddInts) : oddGBAt x ≤ oddGB x :=
  le_maxUpTo (fun a' => oddGBAt (a', x.2)) le_rfl

/-- **The integers of a code fit the odd column supply** (Theorems 44.4 and 45.2): the count, the literal
bound and the bound of the appended slots of `x` dominate `oddCntN`, `oddLitN` and `oddExtraN` at `x`. -/
structure OddFits (x : OddInts) : Prop where
  /-- The count of the declared slots and the generators of the whole category within `x`. -/
  cnt_le : oddCntN x.1 x.2.1 x.2.2.1 ≤ x.2.2.2.1
  /-- The bound on the literal entries of the declared slots within `x`. -/
  litN_le : oddLitN x.1 x.2.1 x.2.2.1 ≤ x.2.2.2.2.1
  /-- The bound on the appended slots and the further identities within `x`. -/
  extraN_le : oddExtraN x.1 x.2.1 x.2.2.1 x.2.2.2.1 ≤ x.2.2.2.2.2

/-! ### Computability -/

section Comp

/-- The function `oddNSX` is computable. -/
theorem oddNSX_computable : Computable oddNSX := by
  have hx : Primrec fun r : ℕ × ℕ × OddInts => r.2.2 := Primrec.snd.comp Primrec.snd
  have hF : Primrec fun r : ℕ × ℕ × OddInts =>
      oddNS r.2.1 r.1 (oK r.2.2) (oL r.2.2) (oA r.2.2) (oP r.2.2) (oK r.2.2) (oDl r.2.2) :=
    oddNS_primrec' (Primrec.fst.comp Primrec.snd) Primrec.fst (oK_primrec' hx) (oL_primrec' hx) (oA_primrec' hx)
      (oP_primrec' hx) (oK_primrec' hx) (oDl_primrec' hx)
  have h₁ := maxUpTo_computable hF.to_comp
  have h₂ : Computable fun q : ℕ × OddInts =>
      maxUpTo (fun g => oddNS q.1 g (oK q.2) (oL q.2) (oA q.2) (oP q.2) (oK q.2) (oDl q.2)) (2 * oQ q.2) :=
    (h₁.comp (Computable.pair (Primrec.nat_mul.comp (Primrec.const 2) (oQ_primrec' Primrec.snd)).to_comp
      Computable.id)).of_eq fun _ => rfl
  have h₃ := maxUpTo_computable h₂
  exact (h₃.comp (Computable.pair (Primrec.nat_mul.comp (Primrec.const 3) (primrec₂_natPow.comp
    (oK_primrec' Primrec.id) (Primrec.const 2))).to_comp Computable.id)).of_eq fun _ => rfl

/-- The determinant integers `(2q, p, k, ℓ, 4q + 4, 2 oddQLen₀ x)` are primitive recursive in `x`. -/
theorem detArgs_primrec : Primrec fun x : OddInts =>
    ((2 * oQ x, oP x, oK x, oL x, oA x, 2 * oddQLen₀ x) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  Primrec.pair (Primrec.nat_mul.comp (Primrec.const 2) (oQ_primrec' Primrec.id)) (Primrec.pair
    (oP_primrec' Primrec.id) (Primrec.pair (oK_primrec' Primrec.id) (Primrec.pair (oL_primrec' Primrec.id)
      (Primrec.pair (oA_primrec' Primrec.id) (Primrec.nat_mul.comp (Primrec.const 2) oddQLen₀_primrec)))))

/-- The function `oddCntX` is computable. -/
theorem oddCntX_computable : Computable oddCntX :=
  (Primrec.nat_add.to_comp.comp (Primrec.nat_add.comp (oddGensN_primrec' Primrec.fst
    (Primrec.fst.comp Primrec.snd)) (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))).to_comp
    (detGsN_computable.comp detArgs_primrec.to_comp)).of_eq fun _ => rfl

/-- The index bound `pairBndST (reqLenLib x)` of the skeleton at the integers of a code is computable. -/
theorem skelBnd_computable : Computable fun x : OddInts => pairBndST (reqLenLib x) (oddParams x).skel :=
  (pairBndST_computable.comp (Computable.pair reqLenLib_computable
    ((Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp Primrec.snd)
    (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.pair
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))).to_comp.comp
    oddParams_computable))).of_eq fun _ => rfl

/-- **The bound of the extension is computable** in the integers and the literal bound. -/
theorem oddExtAt_computable : Computable fun p : OddInts × ℕ => oddExtAt p.1 p.2 := by
  have hB := skelBnd_computable.comp (Computable.fst (α := OddInts) (β := ℕ))
  have hE := oExtN_computable.comp (Computable.pair Computable.fst (Computable.pair hB
    (oddNSX_computable.comp Computable.fst)))
  exact (oddExtB_computable.comp (Computable.pair hB (Computable.pair Computable.snd hE))).of_eq fun _ => rfl

/-- **The bound of the grading part is computable** in the integers. -/
theorem oddGBAt_computable : Computable oddGBAt :=
  (oGP_computable.comp (Computable.pair Computable.id (Computable.pair skelBnd_computable
    oddNSX_computable))).of_eq fun _ => rfl

/-- `oddCntN` is computable as a function of the tuple of its arguments. -/
theorem oddCntN_computable : Computable fun p : ℕ × ℕ × ℕ => oddCntN p.1 p.2.1 p.2.2 := by
  have hg : Computable fun r : ℕ × ℕ × ℕ => ((r.1, r.2.1, r.2.2, 0, 0, 0) : OddInts) :=
    Computable.pair Computable.fst (Computable.pair (Computable.fst.comp Computable.snd)
      (Computable.pair (Computable.snd.comp Computable.snd) (Computable.const (0, 0, 0))))
  exact (maxUpTo_computable (oddCntX_computable.comp hg)).of_eq fun _ => rfl

/-- `oddLitN` is computable as a function of the tuple of its arguments. -/
theorem oddLitN_computable : Computable fun p : ℕ × ℕ × ℕ => oddLitN p.1 p.2.1 p.2.2 := by
  have hg : Computable fun r : ℕ × ℕ × ℕ => ((r.1, r.2.1, r.2.2, 0, 0, 0) : OddInts) :=
    Computable.pair Computable.fst (Computable.pair (Computable.fst.comp Computable.snd)
      (Computable.pair (Computable.snd.comp Computable.snd) (Computable.const (0, 0, 0))))
  exact (maxUpTo_computable (oddLitX_primrec.to_comp.comp hg)).of_eq fun _ => rfl

/-- `oddExtraN` is computable as a function of the tuple of its arguments. -/
theorem oddExtraN_computable : Computable fun p : ℕ × ℕ × ℕ × ℕ => oddExtraN p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hg : Computable fun r : ℕ × ℕ × ℕ × ℕ => ((r.1, r.2.1, r.2.2.1, r.2.2.2, 0, 0) : OddInts) :=
    Computable.pair Computable.fst (Computable.pair (Computable.fst.comp Computable.snd)
      (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.snd)) (Computable.const (0, 0)))))
  have hL : Computable fun r : ℕ × ℕ × ℕ × ℕ => oddLitN r.1 r.2.1 r.2.2.1 :=
    (oddLitN_computable.comp (Computable.pair (Computable.fst (α := ℕ) (β := ℕ × ℕ × ℕ)) (Computable.pair
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd))))).of_eq
      fun _ => rfl
  exact (maxUpTo_computable (oddExtAt_computable.comp (Computable.pair hg hL))).of_eq fun _ => rfl

/-- The function `oddGB` is computable. -/
theorem oddGB_computable : Computable oddGB :=
  (maxUpTo_computable oddGBAt_computable).of_eq fun _ => rfl

end Comp

end SymPlGH.Decision.Compile.Bal.OddCol
