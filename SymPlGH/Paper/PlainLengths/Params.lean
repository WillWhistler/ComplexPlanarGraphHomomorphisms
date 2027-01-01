module

public import SymPlGH.Paper.PlainLengths.SizeInts
public import SymPlGH.Decision.Compile.Bal.OddCol.OddInts

/-!
# The integers of the sorted odd branch, at any admissible lengths

The word length, the integers of the skeletons, the counts of the odd column supply, the size bound of the grading
part and the integers at a code, with the lengths of the loop calculus as a parameter `Λ : OddLengths`:

* `oddQLen₀P`, `oddQLenP`, `oddParamsP`, `oddSizeP`: the word length of the decoding and of the branch, the integers
  of the skeletons and the size bound of the branch;
* `oddNSXP`, `oddCntXP`, `oddExtAtP`, `oddGBAtP`, `oddCntNP`, `oddExtraNP`, `oddGBP`, `OddFitsP`: the counts
  of the odd column supply, the size bound of the grading part, and the integers that fit the supply;
* `oddIntsP`: **the integers of the sorted odd branch at a code**, computable with the bound `oddGBP Λ`
  (`oddIntsP_computable`, `oddGBP_oddIntsP_computable`), fitting the supply (`oddFitsP_oddIntsP`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Run SymPlGH.Decision.Compile SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language
  SymPlGH.Decision.Branch SymPlGH.Decision.Loops.Cut

variable (Λ : PlainLengths)

/-- **The word length of the decoding of the odd branch**: the larger of
the length `5 (3u + 4) + 2h` of the tested words and the total word length `ansD0P Λ.toOddLengths` of the summands of
the answer tests at the reference dimension `k`, relators of length at most `ℓ = max 4 ((5 (3u + 4) + 2) (2k - 1))`,
and alphabet letters of chain length at most `2q + 2`. -/
def oddQLen₀P (x : OddInts) : ℕ :=
  max (oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2 * x.2.1)
    (Loops.Cut.ansD0P Λ.toOddLengths (oddTableK (oddTableQ x.1 x.2.1))
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
      (2 * oddTableQ x.1 x.2.1 + 2) (oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2 * x.2.1))

/-- **The answer row of the memberships** at the integers of a code: `ansLenPaper` at `l_pre = 3u`, the reduced grade
words of `Λ.word k ℓ` letters and the plain word bound of the presented objects. It is the fixed bound `dF` of the
generators at the sum of the corners. -/
def ansRowP (x : OddInts) : ℕ :=
  OddCol.ansLenPaper (3 * oddTableU (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1)
    (Λ.word (oddTableK (oddTableQ x.1 x.2.1))
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1))))
    (Loops.Cut.oddWP Λ.toOddLengths (oddTableK (oddTableQ x.1 x.2.1))
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
      (2 * oddTableQ x.1 x.2.1 + 2))

/-- **The word length of the odd branch**: the largest of `oddQLen₀P Λ`, the
dimension `q^(h + 3)` bounding the rows and columns of the declared slots, and the bound `detMgP Λ` on the leaves of
the generators at the sum of the corners of the detector setups, at `2q` chains of dimension at most `p`, reference
dimension `k`, relators of length at most `ℓ`, alphabet letters of chain length at most `2q + 2` and the fixed bound
`ansRowP Λ`. It bounds the leaves of the words of the generators and the sizes of
the declared slots. -/
def oddQLenP (x : OddInts) : ℕ :=
  max (max (oddQLen₀P Λ x) (oddTableQ x.1 x.2.1 ^ (x.2.1 + 3)))
    (OddCol.detMgP Λ (2 * oddTableQ x.1 x.2.1) (oddDimP (oddTableQ x.1 x.2.1)) (oddTableK (oddTableQ x.1 x.2.1))
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
      (2 * oddTableQ x.1 x.2.1 + 2) (ansRowP Λ x))

/-- **The integers for the odd branch**: at most `2q` chains with
`q = q_in^4`, and the word length `oddQLenP Λ`. -/
def oddParamsP (x : OddInts) : PairInts :=
  (2 * oddTableQ x.1 x.2.1, oddDimP (oddTableQ x.1 x.2.1), oddTableK (oddTableQ x.1 x.2.1),
    oddQLenP Λ x, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2)

/-- The tested words are within the word length of the decoding. -/
theorem wordLen_le_oddQLen₀P (x : OddInts) :
    oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2 * x.2.1 ≤ oddQLen₀P Λ x :=
  le_max_left _ _

/-- The summands of the answer tests of the decoding are within the word length of the decoding. -/
theorem ansD0_le_oddQLen₀P (x : OddInts) :
    Loops.Cut.ansD0P Λ.toOddLengths (oddTableK (oddTableQ x.1 x.2.1))
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
      (2 * oddTableQ x.1 x.2.1 + 2) (oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2 * x.2.1) ≤ oddQLen₀P Λ x :=
  le_max_right _ _

theorem oddQLen₀_le_oddQLenP (x : OddInts) : oddQLen₀P Λ x ≤ oddQLenP Λ x :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- The rows and columns of the declared slots are within the word length of the odd branch. -/
theorem declDim_le_oddQLenP (x : OddInts) : oddTableQ x.1 x.2.1 ^ (x.2.1 + 3) ≤ oddQLenP Λ x :=
  (le_max_right _ _).trans (le_max_left _ _)

/-- The leaves of the generators at the sum of the corners are within the word length of the odd branch. -/
theorem detMg_le_oddQLenP (x : OddInts) :
    OddCol.detMgP Λ (2 * oddTableQ x.1 x.2.1) (oddDimP (oddTableQ x.1 x.2.1)) (oddTableK (oddTableQ x.1 x.2.1))
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
      (2 * oddTableQ x.1 x.2.1 + 2) (ansRowP Λ x) ≤ oddQLenP Λ x :=
  le_max_right _ _

/-- The size bound of the odd branch: `pnorm` at the integers of `oddParamsP Λ`. -/
def oddSizeP (pnorm : PairInts → ℕ) (ints : SheetCode → OddInts) (c : SheetCode) : ℕ :=
  pnorm (oddParamsP Λ (ints c))

section Comp

variable {Λ} (hΛ : Λ.Valid) (hMem : Λ.MemValid)
include hΛ hMem

theorem ansRowP_primrec : Primrec (ansRowP Λ) := by
  have hq := oddTableQ_primrec' (f := fun x : OddInts => x) Primrec.id
  have hk := oddTableK_primrec.comp hq
  have hl := oddRelLen_primrec' (f := fun x : OddInts => x) Primrec.id
  have ha := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hq) (Primrec.const 2)
  exact (Loops.Cut.ansLenPaper_primrec' (Primrec.nat_mul.comp (Primrec.const 3) (OddCol.oU_primrec' Primrec.id))
    (hΛ.word_primrec' hk hl) ((Loops.Cut.oddWP_primrec' hΛ) hk hl ha)).of_eq fun _ => rfl

theorem oddQLen₀P_primrec : Primrec (oddQLen₀P Λ) := by
  have hq := oddTableQ_primrec' (f := fun x : OddInts => x) Primrec.id
  have hd := Primrec.nat_add.comp (oddWordLen_primrec' (f := fun x : OddInts => x) Primrec.id)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
  exact (Primrec.nat_max.comp hd ((Loops.Cut.ansD0P_primrec' hΛ) (oddTableK_primrec.comp hq)
    (oddRelLen_primrec' (f := fun x : OddInts => x) Primrec.id)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hq) (Primrec.const 2)) hd)).of_eq fun _ => rfl

/-- **The word length of the odd branch is computable**. -/
theorem oddQLenP_computable : Computable (oddQLenP Λ) := by
  have hq := oddTableQ_primrec' (f := fun x : OddInts => x) Primrec.id
  have hk := oddTableK_primrec.comp hq
  have hdecl := SymPlGH.Algorithm.primrec₂_natPow.comp hq
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 3))
  have hdet := (OddCol.detMgP_computable hΛ hMem).comp (Primrec.pair (Primrec.nat_mul.comp (Primrec.const 2) hq)
    (Primrec.pair (Primrec.nat_max.comp hk (oddTableP_primrec.comp hq)) (Primrec.pair hk
      (Primrec.pair (oddRelLen_primrec' (f := fun x : OddInts => x) Primrec.id)
        (Primrec.pair (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hq) (Primrec.const 2))
          (ansRowP_primrec hΛ hMem)))))).to_comp
  exact (Primrec.nat_max.to_comp.comp (Primrec.nat_max.comp (oddQLen₀P_primrec hΛ hMem) hdecl).to_comp hdet).of_eq
    fun _ => rfl

/-- **The integers of the odd branch are computable.** -/
theorem oddParamsP_computable : Computable (oddParamsP Λ) := by
  have hq := oddTableQ_primrec' (f := fun x : OddInts => x) Primrec.id
  have hk := oddTableK_primrec.comp hq
  have hrest : Primrec fun x : OddInts => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact (Computable.pair (Primrec.nat_mul.comp (Primrec.const 2) hq).to_comp
    (Computable.pair (Primrec.nat_max.comp hk (oddTableP_primrec.comp hq)).to_comp
      (Computable.pair hk.to_comp (Computable.pair (oddQLenP_computable hΛ hMem) hrest.to_comp)))).of_eq fun _ => rfl

theorem oddSizeP_computable {pnorm : PairInts → ℕ} (hpnorm : Computable pnorm)
    {ints : SheetCode → OddInts} (hints : Computable ints) : Computable (oddSizeP Λ pnorm ints) :=
  hpnorm.comp ((oddParamsP_computable hΛ hMem).comp hints)

end Comp

end SymPlGH.Decision.Compile.Bal

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Algorithm
  SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Bounded

variable (Λ : PlainLengths)

/-! ### The counts of the odd column supply -/

/-- **The summand bound of the graded realization at the sum of the corners**: the number
`oddNSL Λ.toOddLengths` of the input letters and of the summands of the presentations, maximized over at most `3k²`
input letters and at most `2q` chains, at the realized sizes `oDl x` of the letters of the sum. -/
def oddNSXP (x : OddInts) : ℕ :=
  maxUpTo (fun j => maxUpTo (fun g => oddNSL Λ.toOddLengths j g (oK x) (oL x) (oAP x) (oP x) (oK x) (oDl x)) (2 * oQ x))
    (3 * oK x ^ 2)

theorem le_oddNSXP (x : OddInts) {nJ nΓ : ℕ} (hJ : nJ ≤ 3 * oK x ^ 2) (hΓ : nΓ ≤ 2 * oQ x) :
    oddNSL Λ.toOddLengths nJ nΓ (oK x) (oL x) (oAP x) (oP x) (oK x) (oDl x) ≤ oddNSXP Λ x :=
  (le_maxUpTo (fun g => oddNSL Λ.toOddLengths nJ g (oK x) (oL x) (oAP x) (oP x) (oK x) (oDl x)) hΓ).trans
    (le_maxUpTo (fun j => maxUpTo (fun g => oddNSL Λ.toOddLengths j g (oK x) (oL x) (oAP x) (oP x) (oK x) (oDl x)) (2
        * oQ x)) hJ)

/-- **The count of the declared slots and of the listed generators**: the generators of the
cyclic palette and the encodings of the sorts, at most `oddGensN + 2h`, and the generators at the sum of the corners,
at most `detGsNP Λ` at `(2q, p, k, ℓ, 2q + 2, ansRowP Λ x)`. -/
def oddCntXP (x : OddInts) : ℕ :=
  oddGensN x.1 x.2.1 + 2 * x.2.1 + detGsNP Λ (2 * oQ x) (oP x) (oK x) (oL x) (oAP x) (ansRowP Λ x)

/-- **The word length of the memberships** (Theorem 44.4, Lemma 43.7; Table F.oddweight, row 22): the bound
`detD0P Λ` of the memberships at the sum of the corners, a bound of its own apart from the length of the generators. -/
def reqLenP (x : OddInts) : ℕ := detD0P Λ (2 * oQ x) (oP x) (oK x) (oL x) (oAP x) (ansRowP Λ x)

/-- **The bound of the extension of a completed skeleton** at the literal bound `LL` of the declared slots: the
enumeration bound `oddExtB` at the index bound `pairBndST (reqLenP Λ x)` of the skeleton and the size
`oExtNP Λ` of the data, at the
summand bound `oddNSXP Λ`. -/
def oddExtAtP (x : OddInts) (LL : ℕ) : ℕ :=
  oddExtB (pairBndST (reqLenP Λ x) (oddParamsP Λ x).skel) LL
    (oExtNP Λ x (pairBndST (reqLenP Λ x) (oddParamsP Λ x).skel) (oddNSXP Λ x))

/-- **The bound of the grading part** at the skeleton bound and the summand bound `oddNSXP Λ`. -/
def oddGBAtP (x : OddInts) : ℕ := oGPP Λ x (pairBndST (reqLenP Λ x) (oddParamsP Λ x).skel) (oddNSXP Λ x)

/-- **The count of the declared slots and the generators of the whole category** of the odd column supply. -/
def oddCntNP (a h w : ℕ) : ℕ := maxUpTo (fun a' => oddCntXP Λ (a', h, w, 0, 0, 0)) a

/-- **The bound on the appended slots and the further identities** of the completed skeletons of the odd column
supply, at the count `c` of the declared slots and the generators. -/
def oddExtraNP (a h w c : ℕ) : ℕ :=
  maxUpTo (fun a' => oddExtAtP Λ (a', h, w, c, 0, 0) (oddLitN a' h w)) a

/-- **The size bound of the grading part** of the odd column supply. -/
def oddGBP (x : OddInts) : ℕ := maxUpTo (fun a' => oddGBAtP Λ (a', x.2)) x.1

theorem le_oddCntNP (x : OddInts) : oddCntXP Λ x ≤ oddCntNP Λ x.1 x.2.1 x.2.2.1 :=
  le_maxUpTo (fun a' => oddCntXP Λ (a', x.2.1, x.2.2.1, 0, 0, 0)) le_rfl

theorem le_oddExtraNP (x : OddInts) :
    oddExtAtP Λ x (oddLitN x.1 x.2.1 x.2.2.1) ≤ oddExtraNP Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 :=
  le_maxUpTo (fun a' => oddExtAtP Λ (a', x.2.1, x.2.2.1, x.2.2.2.1, 0, 0) (oddLitN a' x.2.1 x.2.2.1)) le_rfl

theorem le_oddGBP (x : OddInts) : oddGBAtP Λ x ≤ oddGBP Λ x :=
  le_maxUpTo (fun a' => oddGBAtP Λ (a', x.2)) le_rfl

theorem oddCntNP_mono {a a' : ℕ} (h : a ≤ a') (hh w : ℕ) : oddCntNP Λ a hh w ≤ oddCntNP Λ a' hh w :=
  maxUpTo_mono _ h

theorem oddExtraNP_mono {a a' : ℕ} (h : a ≤ a') (hh w c : ℕ) : oddExtraNP Λ a hh w c ≤ oddExtraNP Λ a' hh w c :=
  maxUpTo_mono _ h

theorem oddGBP_mono {x x' : OddInts} (h : x.1 ≤ x'.1) (h' : x.2 = x'.2) : oddGBP Λ x ≤ oddGBP Λ x' := by
  unfold oddGBP
  rw [← h']
  exact maxUpTo_mono _ h

/-- **The integers of a code fit the odd column supply**: the count, the literal
bound and the bound of the appended slots of `x` dominate `oddCntNP Λ`, `oddLitN` and `oddExtraNP Λ` at `x`. -/
structure OddFitsP (x : OddInts) : Prop where
  /-- The count of the declared slots and the generators of the whole category within `x`. -/
  cnt_le : oddCntNP Λ x.1 x.2.1 x.2.2.1 ≤ x.2.2.2.1
  /-- The bound on the literal entries of the declared slots within `x`. -/
  litN_le : oddLitN x.1 x.2.1 x.2.2.1 ≤ x.2.2.2.2.1
  /-- The bound on the appended slots and the further identities within `x`. -/
  extraN_le : oddExtraNP Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 ≤ x.2.2.2.2.2

section Comp

variable {Λ} (hΛ : Λ.Valid) (hMem : Λ.MemValid)
include hΛ hMem

theorem oddNSXP_computable : Computable (oddNSXP Λ) := by
  have hx : Primrec fun r : ℕ × ℕ × OddInts => r.2.2 := Primrec.snd.comp Primrec.snd
  have hF : Primrec fun r : ℕ × ℕ × OddInts =>
      oddNSL Λ.toOddLengths r.2.1 r.1 (oK r.2.2) (oL r.2.2) (oAP r.2.2) (oP r.2.2) (oK r.2.2) (oDl r.2.2) :=
    (oddNSL_primrec' hΛ) (Primrec.fst.comp Primrec.snd) Primrec.fst (oK_primrec' hx) (oL_primrec' hx) (oAP_primrec' hx)
      (oP_primrec' hx) (oK_primrec' hx) (oDl_primrec' hx)
  have h₁ := maxUpTo_computable hF.to_comp
  have h₂ : Computable fun q : ℕ × OddInts =>
      maxUpTo (fun g => oddNSL Λ.toOddLengths q.1 g (oK q.2) (oL q.2) (oAP q.2) (oP q.2) (oK q.2) (oDl q.2)) (2 * oQ
          q.2) :=
    (h₁.comp (Computable.pair (Primrec.nat_mul.comp (Primrec.const 2) (oQ_primrec' Primrec.snd)).to_comp
      Computable.id)).of_eq fun _ => rfl
  have h₃ := maxUpTo_computable h₂
  exact (h₃.comp (Computable.pair (Primrec.nat_mul.comp (Primrec.const 3) (primrec₂_natPow.comp
    (oK_primrec' Primrec.id) (Primrec.const 2))).to_comp Computable.id)).of_eq fun _ => rfl

/-- The determinant integers `(2q, p, k, ℓ, 2q + 2, ansRowP Λ x)` are primitive recursive in `x`. -/
theorem detArgsP_primrec : Primrec fun x : OddInts =>
    ((2 * oQ x, oP x, oK x, oL x, oAP x, ansRowP Λ x) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  Primrec.pair (Primrec.nat_mul.comp (Primrec.const 2) (oQ_primrec' Primrec.id)) (Primrec.pair
    (oP_primrec' Primrec.id) (Primrec.pair (oK_primrec' Primrec.id) (Primrec.pair (oL_primrec' Primrec.id)
      (Primrec.pair (oAP_primrec' Primrec.id) (ansRowP_primrec hΛ hMem)))))

theorem oddCntXP_computable : Computable (oddCntXP Λ) :=
  (Primrec.nat_add.to_comp.comp (Primrec.nat_add.comp (oddGensN_primrec' Primrec.fst
    (Primrec.fst.comp Primrec.snd)) (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))).to_comp
    ((detGsNP_computable hΛ hMem).comp (detArgsP_primrec hΛ hMem).to_comp)).of_eq fun _ => rfl

/-- The word length of the memberships is computable. -/
theorem reqLenP_computable : Computable (reqLenP Λ) :=
  ((detD0P_computable hΛ hMem).comp (detArgsP_primrec hΛ hMem).to_comp).of_eq fun _ => rfl

/-- The index bound `pairBndST (reqLenP Λ x)` of the skeleton at the integers of a code is computable. -/
theorem skelBndP_computable : Computable fun x : OddInts => pairBndST (reqLenP Λ x) (oddParamsP Λ x).skel :=
  (pairBndST_computable.comp (Computable.pair (reqLenP_computable hΛ hMem)
    ((Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp Primrec.snd)
    (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.pair
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))).to_comp.comp
    (oddParamsP_computable hΛ hMem)))).of_eq fun _ => rfl

/-- **The bound of the extension is computable** in the integers and the literal bound. -/
theorem oddExtAtP_computable : Computable fun p : OddInts × ℕ => oddExtAtP Λ p.1 p.2 := by
  have hB := (skelBndP_computable hΛ hMem).comp (Computable.fst (α := OddInts) (β := ℕ))
  have hE := (oExtNP_computable hΛ hMem).comp (Computable.pair Computable.fst (Computable.pair hB
    ((oddNSXP_computable hΛ hMem).comp Computable.fst)))
  exact (oddExtB_computable.comp (Computable.pair hB (Computable.pair Computable.snd hE))).of_eq fun _ => rfl

/-- **The bound of the grading part is computable** in the integers. -/
theorem oddGBAtP_computable : Computable (oddGBAtP Λ) :=
  ((oGPP_computable hΛ hMem).comp (Computable.pair Computable.id (Computable.pair (skelBndP_computable hΛ hMem)
    (oddNSXP_computable hΛ hMem)))).of_eq fun _ => rfl

theorem oddCntNP_computable : Computable fun p : ℕ × ℕ × ℕ => oddCntNP Λ p.1 p.2.1 p.2.2 := by
  have hg : Computable fun r : ℕ × ℕ × ℕ => ((r.1, r.2.1, r.2.2, 0, 0, 0) : OddInts) :=
    Computable.pair Computable.fst (Computable.pair (Computable.fst.comp Computable.snd)
      (Computable.pair (Computable.snd.comp Computable.snd) (Computable.const (0, 0, 0))))
  exact (maxUpTo_computable ((oddCntXP_computable hΛ hMem).comp hg)).of_eq fun _ => rfl

theorem oddExtraNP_computable : Computable fun p : ℕ × ℕ × ℕ × ℕ => oddExtraNP Λ p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hg : Computable fun r : ℕ × ℕ × ℕ × ℕ => ((r.1, r.2.1, r.2.2.1, r.2.2.2, 0, 0) : OddInts) :=
    Computable.pair Computable.fst (Computable.pair (Computable.fst.comp Computable.snd)
      (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.snd)) (Computable.const (0, 0)))))
  have hL : Computable fun r : ℕ × ℕ × ℕ × ℕ => oddLitN r.1 r.2.1 r.2.2.1 :=
    (oddLitN_computable.comp (Computable.pair (Computable.fst (α := ℕ) (β := ℕ × ℕ × ℕ)) (Computable.pair
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd))))).of_eq
      fun _ => rfl
  exact (maxUpTo_computable ((oddExtAtP_computable hΛ hMem).comp (Computable.pair hg hL))).of_eq fun _ => rfl

theorem oddGBP_computable : Computable (oddGBP Λ) :=
  (maxUpTo_computable (oddGBAtP_computable hΛ hMem)).of_eq fun _ => rfl

/-! ### The integers at a code -/

end Comp

/-- **The integers of the sorted odd branch at a code**: the number of rows, the tag period `h = 2^(t+1)` of the
certificate, the leaf bound `3h`, and the counts of the declared slots, of the literal entries and of the appended
slots of the odd column supply at these. -/
def oddIntsP (c : SheetCode) : OddInts :=
  (c.rows, 2 ^ (nuN c + 1), 3 * 2 ^ (nuN c + 1), oddCntNP Λ c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1)),
    oddLitN c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1)),
    oddExtraNP Λ c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1))
      (oddCntNP Λ c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1))))

section Comp

variable {Λ} (hΛ : Λ.Valid) (hMem : Λ.MemValid)
include hΛ hMem

theorem oddCntOfP_computable :
    Computable fun c : SheetCode => oddCntNP Λ c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1)) :=
  ((oddCntNP_computable hΛ hMem).comp oddArgs_computable).of_eq fun _ => rfl

theorem oddExtraArgsP_computable :
    Computable fun c : SheetCode => ((c.rows, 2 ^ (nuN c + 1), 3 * 2 ^ (nuN c + 1),
      oddCntNP Λ c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1))) : ℕ × ℕ × ℕ × ℕ) :=
  rows_computable.pair (oddPeriod_computable.pair (oddLeafBound_computable.pair (oddCntOfP_computable hΛ hMem)))

theorem oddExtraOfP_computable :
    Computable fun c : SheetCode => oddExtraNP Λ c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1))
      (oddCntNP Λ c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1))) :=
  ((oddExtraNP_computable hΛ hMem).comp (oddExtraArgsP_computable hΛ hMem)).of_eq fun _ => rfl

theorem oddIntsP_computable : Computable (oddIntsP Λ) :=
  (rows_computable.pair (oddPeriod_computable.pair (oddLeafBound_computable.pair ((oddCntOfP_computable hΛ hMem).pair
    (oddLitOf_computable.pair (oddExtraOfP_computable hΛ hMem)))))).of_eq fun _ => rfl

/-- **The size bound of the grading part at the integers of a code is computable.** -/
theorem oddGBP_oddIntsP_computable : Computable fun c => oddGBP Λ (oddIntsP Λ c) :=
  (oddGBP_computable hΛ hMem).comp (oddIntsP_computable hΛ hMem)

/-- The word length of the memberships at the integers of a code is computable. -/
theorem reqLenP_oddIntsP_computable : Computable fun c => reqLenP Λ (oddIntsP Λ c) :=
  (reqLenP_computable hΛ hMem).comp (oddIntsP_computable hΛ hMem)

end Comp

section Fit

variable {c : SheetCode} {w : PrimCert} {cc : CycCode}

/-- The period of the integers is the tag period of the cyclic datum of a certificate of index `ν₂(N)`. -/
theorem oddIntsP_period (hcc : cycOf c w = some cc) (ht : w.t = nuN c) : (oddIntsP Λ c).2.1 = 2 ^ (cc.1 + 1) := by
  change 2 ^ (nuN c + 1) = _
  rw [(cycOf_eq hcc).1, ht]

theorem oddIntsP_leaf_len [NeZero cc.2.2.1] (hcc : cycOf c w = some cc) (ht : w.t = nuN c) (ρ) :
    (leafWordD cc ρ).length ≤ (oddIntsP Λ c).2.2.1 := by
  change _ ≤ 3 * 2 ^ (nuN c + 1)
  rw [← ht, ← (cycOf_eq hcc).1]
  exact leafWordD_length_le cc ρ

theorem oddIntsP_two_le (c : SheetCode) : 2 ≤ (oddIntsP Λ c).2.2.1 := by
  change 2 ≤ 3 * 2 ^ (nuN c + 1)
  have := Nat.one_le_two_pow (n := nuN c + 1)
  omega

theorem oddIntsP_cnt_le (c : SheetCode) :
    oddCntNP Λ (oddIntsP Λ c).1 (oddIntsP Λ c).2.1 (oddIntsP Λ c).2.2.1 ≤ (oddIntsP Λ c).2.2.2.1 := le_rfl

theorem oddIntsP_litN_le (c : SheetCode) :
    oddLitN (oddIntsP Λ c).1 (oddIntsP Λ c).2.1 (oddIntsP Λ c).2.2.1 ≤ (oddIntsP Λ c).2.2.2.2.1 := le_rfl

theorem oddIntsP_extraN_le (c : SheetCode) :
    oddExtraNP Λ (oddIntsP Λ c).1 (oddIntsP Λ c).2.1 (oddIntsP Λ c).2.2.1 (oddIntsP Λ c).2.2.2.1 ≤ (oddIntsP Λ
        c).2.2.2.2.2 := le_rfl

/-- **The integers of a code fit the odd column supply.** -/
theorem oddFitsP_oddIntsP (c : SheetCode) : OddFitsP Λ (oddIntsP Λ c) :=
  ⟨(oddIntsP_cnt_le Λ) c, (oddIntsP_litN_le Λ) c, (oddIntsP_extraN_le Λ) c⟩

/-- **An order at most the fourth power of the rows is within the integers.** -/
theorem le_oddTableQ_oddIntsP {n : ℕ} (hn : n ≤ c.rows) : n ^ 4 ≤ oddTableQ (oddIntsP Λ c).1 (oddIntsP Λ c).2.1 :=
  Nat.pow_le_pow_left hn 4

end Fit

end SymPlGH.Decision.Compile.Bal.OddCol
