module

public import SymPlGH.Paper.OddLengths.SizeInts
public import SymPlGH.Decision.Compile.Bal.OddCol.OddInts

/-!
# The integers of the sorted odd branch, at any admissible lengths

The word length, the integers of the skeletons, the counts of the odd column supply, the size bound of the grading
part and the integers at a code, with the lengths of the loop calculus as a parameter `Λ : OddLengths`:

* `oddQLen₀L`, `oddQLenL`, `oddParamsL`, `oddSizeL`: the word length of the decoding and of the branch, the integers
  of the skeletons and the size bound of the branch;
* `oddNSXL`, `oddCntXL`, `oddExtAtL`, `oddGBAtL`, `oddCntNL`, `oddExtraNL`, `oddGBL`, `OddFitsL`: the counts
  of the odd column supply, the size bound of the grading part, and the integers that fit the supply;
* `oddIntsL`: **the integers of the sorted odd branch at a code**, computable with the bound `oddGBL Λ`
  (`oddIntsL_computable`, `oddGBL_oddIntsL_computable`), fitting the supply (`oddFitsL_oddIntsL`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Run SymPlGH.Decision.Compile SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language
  SymPlGH.Decision.Branch SymPlGH.Decision.Loops.Cut

variable (Λ : OddLengths)

/-- **The word length of the decoding of the odd branch**: the larger of
the length `5 (3u + 4) + 2h` of the tested words and the total word length `ansD0L Λ` of the summands of the answer
tests at the reference dimension `k`, relators of length at most `ℓ = max 4 ((5 (3u + 4) + 2) (2k - 1))`, and alphabet
letters of chain length at most `4q + 4`. -/
def oddQLen₀L (x : OddInts) : ℕ :=
  max (oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2 * x.2.1)
    (Loops.Cut.ansD0L Λ (oddTableK (oddTableQ x.1 x.2.1))
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
      (4 * oddTableQ x.1 x.2.1 + 4) (oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2 * x.2.1))

/-- **The word length of the odd branch**: the largest of `oddQLen₀L Λ`, the
dimension `q^(h + 3)` bounding the rows and columns of the declared slots, and the bound `detMgL Λ` on the leaves of
the generators at the sum of the corners of the detector setups, at `2q` chains of dimension at most `p`, reference
dimension `k`, relators of length at most `ℓ`, alphabet letters of chain length at most `4q + 4` and prescribed pairs
of total word length at most `2 (oddQLen₀L Λ)`. It bounds the leaves of the words of the generators and the sizes of
the declared slots. -/
def oddQLenL (x : OddInts) : ℕ :=
  max (max (oddQLen₀L Λ x) (oddTableQ x.1 x.2.1 ^ (x.2.1 + 3)))
    (OddCol.detMgL Λ (2 * oddTableQ x.1 x.2.1) (oddDimP (oddTableQ x.1 x.2.1)) (oddTableK (oddTableQ x.1 x.2.1))
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
      (4 * oddTableQ x.1 x.2.1 + 4) (2 * oddQLen₀L Λ x))

/-- **The integers for the odd branch**: at most `2q` chains with
`q = q_in^4`, and the word length `oddQLenL Λ`. -/
def oddParamsL (x : OddInts) : PairInts :=
  (2 * oddTableQ x.1 x.2.1, oddDimP (oddTableQ x.1 x.2.1), oddTableK (oddTableQ x.1 x.2.1),
    oddQLenL Λ x, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2)

/-- The tested words are within the word length of the decoding. -/
theorem wordLen_le_oddQLen₀L (x : OddInts) :
    oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2 * x.2.1 ≤ oddQLen₀L Λ x :=
  le_max_left _ _

/-- The summands of the answer tests of the decoding are within the word length of the decoding. -/
theorem ansD0_le_oddQLen₀L (x : OddInts) :
    Loops.Cut.ansD0L Λ (oddTableK (oddTableQ x.1 x.2.1))
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
      (4 * oddTableQ x.1 x.2.1 + 4) (oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2 * x.2.1) ≤ oddQLen₀L Λ x :=
  le_max_right _ _

theorem oddQLen₀_le_oddQLenL (x : OddInts) : oddQLen₀L Λ x ≤ oddQLenL Λ x :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- The rows and columns of the declared slots are within the word length of the odd branch. -/
theorem declDim_le_oddQLenL (x : OddInts) : oddTableQ x.1 x.2.1 ^ (x.2.1 + 3) ≤ oddQLenL Λ x :=
  (le_max_right _ _).trans (le_max_left _ _)

/-- The leaves of the generators at the sum of the corners are within the word length of the odd branch. -/
theorem detMg_le_oddQLenL (x : OddInts) :
    OddCol.detMgL Λ (2 * oddTableQ x.1 x.2.1) (oddDimP (oddTableQ x.1 x.2.1)) (oddTableK (oddTableQ x.1 x.2.1))
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
      (4 * oddTableQ x.1 x.2.1 + 4) (2 * oddQLen₀L Λ x) ≤ oddQLenL Λ x :=
  le_max_right _ _

/-- The size bound of the odd branch: `pnorm` at the integers of `oddParamsL Λ`. -/
def oddSizeL (pnorm : PairInts → ℕ) (ints : SheetCode → OddInts) (c : SheetCode) : ℕ :=
  pnorm (oddParamsL Λ (ints c))

section Comp

variable {Λ} (hΛ : Λ.Valid)
include hΛ

theorem oddQLen₀L_primrec : Primrec (oddQLen₀L Λ) := by
  have hq := oddTableQ_primrec' (f := fun x : OddInts => x) Primrec.id
  have hd := Primrec.nat_add.comp (oddWordLen_primrec' (f := fun x : OddInts => x) Primrec.id)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
  exact (Primrec.nat_max.comp hd ((Loops.Cut.ansD0L_primrec' hΛ) (oddTableK_primrec.comp hq)
    (oddRelLen_primrec' (f := fun x : OddInts => x) Primrec.id)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hq) (Primrec.const 4)) hd)).of_eq fun _ => rfl

/-- **The word length of the odd branch is computable**. -/
theorem oddQLenL_computable : Computable (oddQLenL Λ) := by
  have hq := oddTableQ_primrec' (f := fun x : OddInts => x) Primrec.id
  have hk := oddTableK_primrec.comp hq
  have hdecl := SymPlGH.Algorithm.primrec₂_natPow.comp hq
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 3))
  have hdet := (OddCol.detMgL_computable hΛ).comp (Primrec.pair (Primrec.nat_mul.comp (Primrec.const 2) hq)
    (Primrec.pair (Primrec.nat_max.comp hk (oddTableP_primrec.comp hq)) (Primrec.pair hk
      (Primrec.pair (oddRelLen_primrec' (f := fun x : OddInts => x) Primrec.id)
        (Primrec.pair (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hq) (Primrec.const 4))
          (Primrec.nat_mul.comp (Primrec.const 2) (oddQLen₀L_primrec hΛ))))))).to_comp
  exact (Primrec.nat_max.to_comp.comp (Primrec.nat_max.comp (oddQLen₀L_primrec hΛ) hdecl).to_comp hdet).of_eq
    fun _ => rfl

/-- **The integers of the odd branch are computable.** -/
theorem oddParamsL_computable : Computable (oddParamsL Λ) := by
  have hq := oddTableQ_primrec' (f := fun x : OddInts => x) Primrec.id
  have hk := oddTableK_primrec.comp hq
  have hrest : Primrec fun x : OddInts => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact (Computable.pair (Primrec.nat_mul.comp (Primrec.const 2) hq).to_comp
    (Computable.pair (Primrec.nat_max.comp hk (oddTableP_primrec.comp hq)).to_comp
      (Computable.pair hk.to_comp (Computable.pair (oddQLenL_computable hΛ) hrest.to_comp)))).of_eq fun _ => rfl

theorem oddSizeL_computable {pnorm : PairInts → ℕ} (hpnorm : Computable pnorm)
    {ints : SheetCode → OddInts} (hints : Computable ints) : Computable (oddSizeL Λ pnorm ints) :=
  hpnorm.comp ((oddParamsL_computable hΛ).comp hints)

end Comp

end SymPlGH.Decision.Compile.Bal

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Algorithm
  SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Bounded

variable (Λ : OddLengths)

/-! ### The counts of the odd column supply -/

/-- **The summand bound of the graded realization at the sum of the corners**: the number
`oddNSL Λ` of the input letters and of the summands of the presentations, maximized over at most `3k²` input letters and
at most `2q` chains, at the realized sizes `oDl x` of the letters of the sum. -/
def oddNSXL (x : OddInts) : ℕ :=
  maxUpTo (fun j => maxUpTo (fun g => oddNSL Λ j g (oK x) (oL x) (oA x) (oP x) (oK x) (oDl x)) (2 * oQ x))
    (3 * oK x ^ 2)

theorem le_oddNSXL (x : OddInts) {nJ nΓ : ℕ} (hJ : nJ ≤ 3 * oK x ^ 2) (hΓ : nΓ ≤ 2 * oQ x) :
    oddNSL Λ nJ nΓ (oK x) (oL x) (oA x) (oP x) (oK x) (oDl x) ≤ oddNSXL Λ x :=
  (le_maxUpTo (fun g => oddNSL Λ nJ g (oK x) (oL x) (oA x) (oP x) (oK x) (oDl x)) hΓ).trans
    (le_maxUpTo (fun j => maxUpTo (fun g => oddNSL Λ j g (oK x) (oL x) (oA x) (oP x) (oK x) (oDl x)) (2 * oQ x)) hJ)

/-- **The count of the declared slots and of the listed generators**: the generators of the
cyclic palette and the encodings of the sorts, at most `oddGensN + 2h`, and the generators at the sum of the corners,
at most `detGsNL Λ` at `(2q, p, k, ℓ, 4q + 4, 2 (oddQLen₀L Λ) x)`. -/
def oddCntXL (x : OddInts) : ℕ :=
  oddGensN x.1 x.2.1 + 2 * x.2.1 + detGsNL Λ (2 * oQ x) (oP x) (oK x) (oL x) (oA x) (2 * oddQLen₀L Λ x)

/-- **The word length of the memberships** (Theorem 44.4, Lemma 43.7; Table F.oddweight, row 22): the bound
`detD0L Λ` of the memberships at the sum of the corners, a bound of its own apart from the length of the generators. -/
def reqLenL (x : OddInts) : ℕ := detD0L Λ (2 * oQ x) (oP x) (oK x) (oL x) (oA x) (2 * oddQLen₀L Λ x)

/-- **The bound of the extension of a completed skeleton** at the literal bound `LL` of the declared slots: the
enumeration bound `oddExtB` at the index bound `pairBndST (reqLenL Λ x)` of the skeleton and the size
`oExtNL Λ` of the data, at the
summand bound `oddNSXL Λ`. -/
def oddExtAtL (x : OddInts) (LL : ℕ) : ℕ :=
  oddExtB (pairBndST (reqLenL Λ x) (oddParamsL Λ x).skel) LL
    (oExtNL Λ x (pairBndST (reqLenL Λ x) (oddParamsL Λ x).skel) (oddNSXL Λ x))

/-- **The bound of the grading part** at the skeleton bound and the summand bound `oddNSXL Λ`. -/
def oddGBAtL (x : OddInts) : ℕ := oGPL Λ x (pairBndST (reqLenL Λ x) (oddParamsL Λ x).skel) (oddNSXL Λ x)

/-- **The count of the declared slots and the generators of the whole category** of the odd column supply. -/
def oddCntNL (a h w : ℕ) : ℕ := maxUpTo (fun a' => oddCntXL Λ (a', h, w, 0, 0, 0)) a

/-- **The bound on the appended slots and the further identities** of the completed skeletons of the odd column
supply, at the count `c` of the declared slots and the generators. -/
def oddExtraNL (a h w c : ℕ) : ℕ :=
  maxUpTo (fun a' => oddExtAtL Λ (a', h, w, c, 0, 0) (oddLitN a' h w)) a

/-- **The size bound of the grading part** of the odd column supply. -/
def oddGBL (x : OddInts) : ℕ := maxUpTo (fun a' => oddGBAtL Λ (a', x.2)) x.1

theorem le_oddCntNL (x : OddInts) : oddCntXL Λ x ≤ oddCntNL Λ x.1 x.2.1 x.2.2.1 :=
  le_maxUpTo (fun a' => oddCntXL Λ (a', x.2.1, x.2.2.1, 0, 0, 0)) le_rfl

theorem le_oddExtraNL (x : OddInts) :
    oddExtAtL Λ x (oddLitN x.1 x.2.1 x.2.2.1) ≤ oddExtraNL Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 :=
  le_maxUpTo (fun a' => oddExtAtL Λ (a', x.2.1, x.2.2.1, x.2.2.2.1, 0, 0) (oddLitN a' x.2.1 x.2.2.1)) le_rfl

theorem le_oddGBL (x : OddInts) : oddGBAtL Λ x ≤ oddGBL Λ x :=
  le_maxUpTo (fun a' => oddGBAtL Λ (a', x.2)) le_rfl

theorem oddCntNL_mono {a a' : ℕ} (h : a ≤ a') (hh w : ℕ) : oddCntNL Λ a hh w ≤ oddCntNL Λ a' hh w :=
  maxUpTo_mono _ h

theorem oddExtraNL_mono {a a' : ℕ} (h : a ≤ a') (hh w c : ℕ) : oddExtraNL Λ a hh w c ≤ oddExtraNL Λ a' hh w c :=
  maxUpTo_mono _ h

theorem oddGBL_mono {x x' : OddInts} (h : x.1 ≤ x'.1) (h' : x.2 = x'.2) : oddGBL Λ x ≤ oddGBL Λ x' := by
  unfold oddGBL
  rw [← h']
  exact maxUpTo_mono _ h

/-- **The integers of a code fit the odd column supply**: the count, the literal
bound and the bound of the appended slots of `x` dominate `oddCntNL Λ`, `oddLitN` and `oddExtraNL Λ` at `x`. -/
structure OddFitsL (x : OddInts) : Prop where
  /-- The count of the declared slots and the generators of the whole category within `x`. -/
  cnt_le : oddCntNL Λ x.1 x.2.1 x.2.2.1 ≤ x.2.2.2.1
  /-- The bound on the literal entries of the declared slots within `x`. -/
  litN_le : oddLitN x.1 x.2.1 x.2.2.1 ≤ x.2.2.2.2.1
  /-- The bound on the appended slots and the further identities within `x`. -/
  extraN_le : oddExtraNL Λ x.1 x.2.1 x.2.2.1 x.2.2.2.1 ≤ x.2.2.2.2.2

section Comp

variable {Λ} (hΛ : Λ.Valid)
include hΛ

theorem oddNSXL_computable : Computable (oddNSXL Λ) := by
  have hx : Primrec fun r : ℕ × ℕ × OddInts => r.2.2 := Primrec.snd.comp Primrec.snd
  have hF : Primrec fun r : ℕ × ℕ × OddInts =>
      oddNSL Λ r.2.1 r.1 (oK r.2.2) (oL r.2.2) (oA r.2.2) (oP r.2.2) (oK r.2.2) (oDl r.2.2) :=
    (oddNSL_primrec' hΛ) (Primrec.fst.comp Primrec.snd) Primrec.fst (oK_primrec' hx) (oL_primrec' hx) (oA_primrec' hx)
      (oP_primrec' hx) (oK_primrec' hx) (oDl_primrec' hx)
  have h₁ := maxUpTo_computable hF.to_comp
  have h₂ : Computable fun q : ℕ × OddInts =>
      maxUpTo (fun g => oddNSL Λ q.1 g (oK q.2) (oL q.2) (oA q.2) (oP q.2) (oK q.2) (oDl q.2)) (2 * oQ q.2) :=
    (h₁.comp (Computable.pair (Primrec.nat_mul.comp (Primrec.const 2) (oQ_primrec' Primrec.snd)).to_comp
      Computable.id)).of_eq fun _ => rfl
  have h₃ := maxUpTo_computable h₂
  exact (h₃.comp (Computable.pair (Primrec.nat_mul.comp (Primrec.const 3) (primrec₂_natPow.comp
    (oK_primrec' Primrec.id) (Primrec.const 2))).to_comp Computable.id)).of_eq fun _ => rfl

/-- The determinant integers `(2q, p, k, ℓ, 4q + 4, 2 (oddQLen₀L Λ) x)` are primitive recursive in `x`. -/
theorem detArgsL_primrec : Primrec fun x : OddInts =>
    ((2 * oQ x, oP x, oK x, oL x, oA x, 2 * oddQLen₀L Λ x) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  Primrec.pair (Primrec.nat_mul.comp (Primrec.const 2) (oQ_primrec' Primrec.id)) (Primrec.pair
    (oP_primrec' Primrec.id) (Primrec.pair (oK_primrec' Primrec.id) (Primrec.pair (oL_primrec' Primrec.id)
      (Primrec.pair (oA_primrec' Primrec.id) (Primrec.nat_mul.comp (Primrec.const 2) (oddQLen₀L_primrec hΛ))))))

theorem oddCntXL_computable : Computable (oddCntXL Λ) :=
  (Primrec.nat_add.to_comp.comp (Primrec.nat_add.comp (oddGensN_primrec' Primrec.fst
    (Primrec.fst.comp Primrec.snd)) (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))).to_comp
    ((detGsNL_computable hΛ).comp (detArgsL_primrec hΛ).to_comp)).of_eq fun _ => rfl

/-- The word length of the memberships is computable. -/
theorem reqLenL_computable : Computable (reqLenL Λ) :=
  ((detD0L_computable hΛ).comp (detArgsL_primrec hΛ).to_comp).of_eq fun _ => rfl

/-- The index bound `pairBndST (reqLenL Λ x)` of the skeleton at the integers of a code is computable. -/
theorem skelBndL_computable : Computable fun x : OddInts => pairBndST (reqLenL Λ x) (oddParamsL Λ x).skel :=
  (pairBndST_computable.comp (Computable.pair (reqLenL_computable hΛ)
    ((Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp Primrec.snd)
    (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.pair
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))).to_comp.comp
    (oddParamsL_computable hΛ)))).of_eq fun _ => rfl

/-- **The bound of the extension is computable** in the integers and the literal bound. -/
theorem oddExtAtL_computable : Computable fun p : OddInts × ℕ => oddExtAtL Λ p.1 p.2 := by
  have hB := (skelBndL_computable hΛ).comp (Computable.fst (α := OddInts) (β := ℕ))
  have hE := (oExtNL_computable hΛ).comp (Computable.pair Computable.fst (Computable.pair hB
    ((oddNSXL_computable hΛ).comp Computable.fst)))
  exact (oddExtB_computable.comp (Computable.pair hB (Computable.pair Computable.snd hE))).of_eq fun _ => rfl

/-- **The bound of the grading part is computable** in the integers. -/
theorem oddGBAtL_computable : Computable (oddGBAtL Λ) :=
  ((oGPL_computable hΛ).comp (Computable.pair Computable.id (Computable.pair (skelBndL_computable hΛ)
    (oddNSXL_computable hΛ)))).of_eq fun _ => rfl

theorem oddCntNL_computable : Computable fun p : ℕ × ℕ × ℕ => oddCntNL Λ p.1 p.2.1 p.2.2 := by
  have hg : Computable fun r : ℕ × ℕ × ℕ => ((r.1, r.2.1, r.2.2, 0, 0, 0) : OddInts) :=
    Computable.pair Computable.fst (Computable.pair (Computable.fst.comp Computable.snd)
      (Computable.pair (Computable.snd.comp Computable.snd) (Computable.const (0, 0, 0))))
  exact (maxUpTo_computable ((oddCntXL_computable hΛ).comp hg)).of_eq fun _ => rfl

theorem oddExtraNL_computable : Computable fun p : ℕ × ℕ × ℕ × ℕ => oddExtraNL Λ p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hg : Computable fun r : ℕ × ℕ × ℕ × ℕ => ((r.1, r.2.1, r.2.2.1, r.2.2.2, 0, 0) : OddInts) :=
    Computable.pair Computable.fst (Computable.pair (Computable.fst.comp Computable.snd)
      (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.snd)) (Computable.const (0, 0)))))
  have hL : Computable fun r : ℕ × ℕ × ℕ × ℕ => oddLitN r.1 r.2.1 r.2.2.1 :=
    (oddLitN_computable.comp (Computable.pair (Computable.fst (α := ℕ) (β := ℕ × ℕ × ℕ)) (Computable.pair
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd))))).of_eq
      fun _ => rfl
  exact (maxUpTo_computable ((oddExtAtL_computable hΛ).comp (Computable.pair hg hL))).of_eq fun _ => rfl

theorem oddGBL_computable : Computable (oddGBL Λ) :=
  (maxUpTo_computable (oddGBAtL_computable hΛ)).of_eq fun _ => rfl

/-! ### The integers at a code -/

end Comp

/-- **The integers of the sorted odd branch at a code**: the number of rows, the tag period `h = 2^(t+1)` of the
certificate, the leaf bound `3h`, and the counts of the declared slots, of the literal entries and of the appended
slots of the odd column supply at these. -/
def oddIntsL (c : SheetCode) : OddInts :=
  (c.rows, 2 ^ (nuN c + 1), 3 * 2 ^ (nuN c + 1), oddCntNL Λ c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1)),
    oddLitN c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1)),
    oddExtraNL Λ c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1))
      (oddCntNL Λ c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1))))

section Comp

variable {Λ} (hΛ : Λ.Valid)
include hΛ

theorem oddCntOfL_computable :
    Computable fun c : SheetCode => oddCntNL Λ c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1)) :=
  ((oddCntNL_computable hΛ).comp oddArgs_computable).of_eq fun _ => rfl

theorem oddExtraArgsL_computable :
    Computable fun c : SheetCode => ((c.rows, 2 ^ (nuN c + 1), 3 * 2 ^ (nuN c + 1),
      oddCntNL Λ c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1))) : ℕ × ℕ × ℕ × ℕ) :=
  rows_computable.pair (oddPeriod_computable.pair (oddLeafBound_computable.pair (oddCntOfL_computable hΛ)))

theorem oddExtraOfL_computable :
    Computable fun c : SheetCode => oddExtraNL Λ c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1))
      (oddCntNL Λ c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1))) :=
  ((oddExtraNL_computable hΛ).comp (oddExtraArgsL_computable hΛ)).of_eq fun _ => rfl

theorem oddIntsL_computable : Computable (oddIntsL Λ) :=
  (rows_computable.pair (oddPeriod_computable.pair (oddLeafBound_computable.pair ((oddCntOfL_computable hΛ).pair
    (oddLitOf_computable.pair (oddExtraOfL_computable hΛ)))))).of_eq fun _ => rfl

/-- **The size bound of the grading part at the integers of a code is computable.** -/
theorem oddGBL_oddIntsL_computable : Computable fun c => oddGBL Λ (oddIntsL Λ c) :=
  (oddGBL_computable hΛ).comp (oddIntsL_computable hΛ)

/-- The word length of the memberships at the integers of a code is computable. -/
theorem reqLenL_oddIntsL_computable : Computable fun c => reqLenL Λ (oddIntsL Λ c) :=
  (reqLenL_computable hΛ).comp (oddIntsL_computable hΛ)

end Comp

section Fit

variable {c : SheetCode} {w : PrimCert} {cc : CycCode}

/-- The period of the integers is the tag period of the cyclic datum of a certificate of index `ν₂(N)`. -/
theorem oddIntsL_period (hcc : cycOf c w = some cc) (ht : w.t = nuN c) : (oddIntsL Λ c).2.1 = 2 ^ (cc.1 + 1) := by
  change 2 ^ (nuN c + 1) = _
  rw [(cycOf_eq hcc).1, ht]

theorem oddIntsL_leaf_len [NeZero cc.2.2.1] (hcc : cycOf c w = some cc) (ht : w.t = nuN c) (ρ) :
    (leafWordD cc ρ).length ≤ (oddIntsL Λ c).2.2.1 := by
  change _ ≤ 3 * 2 ^ (nuN c + 1)
  rw [← ht, ← (cycOf_eq hcc).1]
  exact leafWordD_length_le cc ρ

theorem oddIntsL_two_le (c : SheetCode) : 2 ≤ (oddIntsL Λ c).2.2.1 := by
  change 2 ≤ 3 * 2 ^ (nuN c + 1)
  have := Nat.one_le_two_pow (n := nuN c + 1)
  omega

theorem oddIntsL_cnt_le (c : SheetCode) :
    oddCntNL Λ (oddIntsL Λ c).1 (oddIntsL Λ c).2.1 (oddIntsL Λ c).2.2.1 ≤ (oddIntsL Λ c).2.2.2.1 := le_rfl

theorem oddIntsL_litN_le (c : SheetCode) :
    oddLitN (oddIntsL Λ c).1 (oddIntsL Λ c).2.1 (oddIntsL Λ c).2.2.1 ≤ (oddIntsL Λ c).2.2.2.2.1 := le_rfl

theorem oddIntsL_extraN_le (c : SheetCode) :
    oddExtraNL Λ (oddIntsL Λ c).1 (oddIntsL Λ c).2.1 (oddIntsL Λ c).2.2.1 (oddIntsL Λ c).2.2.2.1 ≤ (oddIntsL Λ
        c).2.2.2.2.2 := le_rfl

/-- **The integers of a code fit the odd column supply.** -/
theorem oddFitsL_oddIntsL (c : SheetCode) : OddFitsL Λ (oddIntsL Λ c) :=
  ⟨(oddIntsL_cnt_le Λ) c, (oddIntsL_litN_le Λ) c, (oddIntsL_extraN_le Λ) c⟩

/-- **An order at most the fourth power of the rows is within the integers.** -/
theorem le_oddTableQ_oddIntsL {n : ℕ} (hn : n ≤ c.rows) : n ^ 4 ≤ oddTableQ (oddIntsL Λ c).1 (oddIntsL Λ c).2.1 :=
  Nat.pow_le_pow_left hn 4

end Fit

end SymPlGH.Decision.Compile.Bal.OddCol
