module

public import SymPlGH.Decision.Compile.Bal.OrdPal.RowSize
public import SymPlGH.Decision.Compile.Bal.OrdPal.EncLit
public import SymPlGH.Decision.Compile.Bal.OrdinaryOrderBound
public import SymPlGH.Decision.Bounded.PairSkel

/-!
# The integers of the ordinary branch

Theorem 43.9 (the bounds of the ordinary branch: `d = 3u` bounds the total input and output
lengths; the count of the listed generators, the sizes of the listed literals and of the extension), Lemma 42.3 (the
bound of the leaves of the literal table).

The integers `ordInts c = (l, q, w, cnt, litN, extraN)` of a code are computable (`ordInts_computable`):
* `w = ordW c` makes the word bound `d = ordWordLen l q w` exceed the leaves of the literal table, of at most
  `2^D · 8` letters for `D = ordLeafD c = 2 · 3^(l (q²)²)` (`leaf_le_wordLen`), every listed generator
  (`gen_le_wordLen`) and the dimensions of the declared slots (`ordDecl_within`);
* `cnt = ordCnt c` bounds the declared slots and the listed generators for at most `D` leaves (`ordDecl_gens_le_cnt`);
* `litN = ordLitN c` bounds the palette literals (`ordDecl_within`);
* `extraN = ordExtraN c` is the size bound of the ordinary extension at these integers, with leaf literals of size at
  most `ordLeafLT c` (`leafLitLT_le_ordLeafLT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Algorithm.Language SymPlGH.Decision.Bounded

/-- **The bound of the leaves of the ordinary literal table** (Lemma 42.3 and Theorem 43.9):
`2 · 3^(l (q²)²)` for the even
period `l` and the literal size `q` of the replica. -/
def ordLeafDAt (c : SheetCode) : ℕ := 2 * 3 ^ (ordLAt pf c * (qOfAt pf c ^ 2) ^ 2)

/-- `ordLeafDAt` at the period of the procedure. -/
abbrev ordLeafD := @ordLeafDAt codePeriod

/-- **The bound of the sizes of the leaf literals**: `leafLitLT` at the bound of the encoding literal, the leaf bound
and the palette leaf length `8`. -/
def ordLeafLTAt (c : SheetCode) : ℕ := leafLitLTAt pf c (ordJNormAt pf c) (ordLeafDAt pf c) 8

/-- `ordLeafLTAt` at the period of the procedure. -/
abbrev ordLeafLT := @ordLeafLTAt codePeriod

/-- **The word length parameter `w`** of the ordinary branch: the leaves have at most `2^D · 8` letters. -/
def ordWAt (c : SheetCode) : ℕ := 2 ^ ordLeafDAt pf c * 16 + (qOfAt pf c + 1) ^ 8 + 4

/-- `ordWAt` at the period of the procedure. -/
abbrev ordW := @ordWAt codePeriod

/-- **The count bound** of the declared slots and the listed generators. -/
def ordCntAt (c : SheetCode) : ℕ := 2 * npAt pf c + 3 + (1 + ordLeafDAt pf c * ordLeafDAt pf c + ordLeafDAt pf c + npAt pf c + 1) + 2

/-- `ordCntAt` at the period of the procedure. -/
abbrev ordCnt := @ordCntAt codePeriod

/-- **The literal size bound** of the declared slots: the sizes of the palette literals. -/
def ordLitNAt (c : SheetCode) : ℕ := ((ordPalAt pf c).map fun x => tyNorm (.list (.list Prog.numT)) x.2.2).sum

/-- `ordLitNAt` at the period of the procedure. -/
abbrev ordLitN := @ordLitNAt codePeriod

/-- The integers of the ordinary branch before the extension bound. -/
def ordInts₀At (c : SheetCode) : OrdInts := ordIntsOfAt pf (ordWAt pf) (ordCntAt pf) (ordLitNAt pf) (fun _ => 0) c

/-- `ordInts₀At` at the period of the procedure. -/
abbrev ordInts₀ := @ordInts₀At codePeriod

/-- **The extension bound** of the ordinary branch: the size bound of the ordinary extension at the skeleton bound
`pairBnd` of the integers, with at most `ordLeafD c` leaves of literal size at most `ordLeafLT c`. -/
def ordExtraNAt (c : SheetCode) : ℕ :=
  extBound ordDataT (ordExtEAt pf c) (pairBnd (ordParams (ordInts₀At pf c)).skel) (ordLitNAt pf c)
    (ordDataBAt pf c (pairBnd (ordParams (ordInts₀At pf c)).skel) (ordWordLen (ordLAt pf c) (ordQAt pf c) (ordWAt pf c)) (ordLeafDAt pf c)
      (ordLeafLTAt pf c))

/-- `ordExtraNAt` at the period of the procedure. -/
abbrev ordExtraN := @ordExtraNAt codePeriod

/-- **The integers of the ordinary branch** (Theorem 43.9). -/
def ordIntsAt (c : SheetCode) : OrdInts := ordIntsOfAt pf (ordWAt pf) (ordCntAt pf) (ordLitNAt pf) (ordExtraNAt pf) c

/-- `ordIntsAt` at the period of the procedure. -/
abbrev ordInts := @ordIntsAt codePeriod

/-- The function `ordLeafD` is computable. -/
theorem ordLeafD_computableAt : Computable (ordLeafDAt pf) := by
  have pow := natPow_primrec.to_comp
  have mul := Primrec.nat_mul.to_comp
  exact (mul.comp (Computable.const 2) (pow.comp (Computable.const 3) (mul.comp (Prog.ordL_computableAt pf)
    (pow.comp (pow.comp (qOf_computableAt pf) (Computable.const 2)) (Computable.const 2))))).of_eq fun _ => rfl

/-- The function `ordLeafLT` is computable. -/
theorem ordLeafLT_computableAt : Computable (ordLeafLTAt pf) :=
  ((leafLitLT_computableAt pf).comp (Computable.pair Computable.id (Computable.pair (ordJNorm_computableAt pf)
    (Computable.pair (ordLeafD_computableAt pf) (Computable.const 8))))).of_eq fun _ => rfl

/-- The function `ordW` is computable. -/
theorem ordW_computableAt : Computable (ordWAt pf) := by
  have pow := natPow_primrec.to_comp
  have mul := Primrec.nat_mul.to_comp
  have add := Primrec.nat_add.to_comp
  exact (add.comp (add.comp (mul.comp (pow.comp (Computable.const 2) (ordLeafD_computableAt pf)) (Computable.const 16))
    (pow.comp (add.comp (qOf_computableAt pf) (Computable.const 1)) (Computable.const 8))) (Computable.const 4)).of_eq
    fun _ => rfl

/-- The function `ordCnt` is computable. -/
theorem ordCnt_computableAt : Computable (ordCntAt pf) := by
  have mul := Primrec.nat_mul.to_comp
  have add := Primrec.nat_add.to_comp
  have hnp : Computable (npAt pf) :=
    (mul.comp (Computable.const 2) (add.comp (Prog.ordL_computableAt pf) (Computable.const 8))).of_eq fun _ => rfl
  exact (add.comp (add.comp (add.comp (mul.comp (Computable.const 2) hnp) (Computable.const 3))
    (add.comp (add.comp (add.comp (add.comp (Computable.const 1) (mul.comp (ordLeafD_computableAt pf) (ordLeafD_computableAt pf)))
      (ordLeafD_computableAt pf)) hnp) (Computable.const 1))) (Computable.const 2)).of_eq fun _ => rfl

/-- The function `ordLitN` is computable. -/
theorem ordLitN_computableAt : Computable (ordLitNAt pf) := by
  have h1 : Primrec fun l : List (ℕ × ℕ × List (List NumC)) =>
      (l.map fun x => tyNorm (.list (.list Prog.numT)) x.2.2).sum :=
    (Primrec.list_sum_of_add Primrec.nat_add).comp (Primrec.list_map Primrec.id
      ((tyNorm_primrec (.list (.list Prog.numT))).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂)
  exact h1.to_comp.comp (Prog.ordPal_computableAt pf)

/-- `ordLitN_computableAt` at the period of the procedure. -/
theorem ordLitN_computable : Computable ordLitN :=
  ordLitN_computableAt codePeriod

/-- The function `ordInts₀` is computable. -/
theorem ordInts₀_computableAt : Computable (ordInts₀At pf) :=
  ordIntsOf_computableAt pf (ordW_computableAt pf) (ordCnt_computableAt pf) (ordLitN_computableAt pf) (Computable.const 0)

/-- The function `ordExtraN` is computable. -/
theorem ordExtraN_computableAt : Computable (ordExtraNAt pf) := by
  have hB : Computable fun c => pairBnd (ordParams (ordInts₀At pf c)).skel := by
    have hs : Primrec PairInts.skel := by
      unfold PairInts.skel
      exact Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))
    exact pairBnd_computable.comp (hs.to_comp.comp (ordParams_primrec.to_comp.comp (ordInts₀_computableAt pf)))
  have hd : Computable fun c => ordWordLen (ordLAt pf c) (ordQAt pf c) (ordWAt pf c) :=
    (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      (ordParams_primrec.to_comp.comp (ordInts₀_computableAt pf)))))).of_eq fun _ => rfl
  exact ((ordExtBound_computableAt pf).comp (Computable.pair Computable.id (Computable.pair hB (Computable.pair
    (ordLitN_computableAt pf) (Computable.pair hd (Computable.pair (ordLeafD_computableAt pf) (ordLeafLT_computableAt pf))))))).of_eq
    fun _ => rfl

/-- The function `ordInts` is computable. -/
theorem ordInts_computableAt : Computable (ordIntsAt pf) :=
  ordIntsOf_computableAt pf (ordW_computableAt pf) (ordCnt_computableAt pf) (ordLitN_computableAt pf) (ordExtraN_computableAt pf)

/-- `ordInts_computableAt` at the period of the procedure. -/
theorem ordInts_computable : Computable ordInts :=
  ordInts_computableAt codePeriod

/-! ### The bounds at the integers -/

/-- The palette leaves have at most `8` letters. -/
theorem leafLen_le_eightAt (c : SheetCode) (k : ℕ) : leafLenAt pf c k ≤ 8 := by
  unfold leafLenAt
  split_ifs
  · have h1 := length_encCodes_le 0 (palSorts k)
    rw [palSorts_length] at h1
    have := lenI_le k
    omega
  · omega

/-- The word length parameter is at most the word bound of the integers. -/
theorem ordW_le_wordLenAt (c : SheetCode) : ordWAt pf c ≤ ordWordLen (ordLAt pf c) (ordQAt pf c) (ordWAt pf c) := by
  unfold ordWordLen
  have := Nat.one_le_two_pow (n := ordTuples (ordLAt pf c) (ordQAt pf c))
  nlinarith

/-- Three copies of the word length parameter fit the word bound of the integers. -/
theorem three_mul_ordW_leAt (c : SheetCode) : 3 * ordWAt pf c ≤ ordWordLen (ordLAt pf c) (ordQAt pf c) (ordWAt pf c) := by
  unfold ordWordLen
  have := Nat.one_le_two_pow (n := ordTuples (ordLAt pf c) (ordQAt pf c))
  nlinarith

/-- The word length bound of the ordinary branch is at least two. -/
theorem two_le_ordWordLenAt (c : SheetCode) : 2 ≤ ordWordLen (ordLAt pf c) (ordQAt pf c) (ordWAt pf c) :=
  le_trans (by unfold ordWAt; omega) (ordW_le_wordLenAt pf c)

/-- **A leaf of the literal table fits the word bound**. -/
theorem leaf_le_wordLenAt (c : SheetCode) {n : ℕ} (h : n ≤ 2 ^ ordLeafDAt pf c * 8) :
    n ≤ ordWordLen (ordLAt pf c) (ordQAt pf c) (ordWAt pf c) :=
  le_trans (by unfold ordWAt; omega) (ordW_le_wordLenAt pf c)

/-- A right-nested word has at most one leaf more than letters. -/
theorem length_leaves_canonL {α : Type} : ∀ l : List α, (leaves (canonL l)).length ≤ l.length + 1
  | [] => by simp [canonL, leaves]
  | [_] => by simp [canonL, leaves]
  | a :: b :: l => by
    have := length_leaves_canonL (b :: l)
    simp only [canonL, leaves, List.length_append, List.length_cons, List.length_nil] at this ⊢
    omega

/-- **The listed generators fit the word bound**: a generator between `L^n` and `L^m` with `n + m ≤ 4`, or with `n`
the letters of a leaf and `m` those of a row. -/
theorem gen_le_wordLenAt (c : SheetCode) {κ : Type} (ℓ : Bool ⊕ κ) {n m : ℕ}
    (h : n + m ≤ 4 ∨ (n ≤ 2 ^ ordLeafDAt pf c * 8 ∧ m ≤ 2 * (2 ^ ordLeafDAt pf c * 8) + 8)) :
    (leaves (lwA ℓ n)).length + (leaves (lwA ℓ m)).length ≤ ordWordLen (ordLAt pf c) (ordQAt pf c) (ordWAt pf c) := by
  have h1 : (leaves (lwA ℓ n)).length ≤ n + 1 := by
    simpa [lwA] using length_leaves_canonL (List.replicate n ℓ)
  have h2 : (leaves (lwA ℓ m)).length ≤ m + 1 := by
    simpa [lwA] using length_leaves_canonL (List.replicate m ℓ)
  refine le_trans ?_ (three_mul_ordW_leAt pf c)
  unfold ordWAt
  have : 0 < 2 ^ ordLeafDAt pf c := Nat.two_pow_pos _
  rcases h with h | ⟨hn, hm⟩ <;> omega

/-- **The declared slots and the listed generators fit the count bound**. -/
theorem ordDecl_gens_le_cntAt (c : SheetCode) (L : List ℝ) (J : FM) {nl : ℕ} (hnl : nl ≤ ordLeafDAt pf c) :
    (ordDeclAt pf c L J).length + ((oRowsAt pf c nl).length + 2) ≤ ordCntAt pf c := by
  rw [length_ordDeclAt, length_oRowsAt]
  unfold ordCntAt
  have := Nat.mul_le_mul hnl hnl
  omega

/-- **The declared slots lie within the word bound and the literal size bound**. -/
theorem ordDecl_withinAt (c : SheetCode) (L : List ℝ) {J : FM} (hJ : Boxed (qOfAt pf c * qOfAt pf c) (qOfAt pf c) J) :
    ∀ h ∈ ordDeclAt pf c L J, h.Within (ordWordLen (ordLAt pf c) (ordQAt pf c) (ordWAt pf c)) (ordLitNAt pf c) := by
  have hq : ∀ j ≤ 8, qOfAt pf c ^ j ≤ ordWordLen (ordLAt pf c) (ordQAt pf c) (ordWAt pf c) := fun j hj =>
    le_trans (le_trans (Nat.pow_le_pow_left (Nat.le_add_right (qOfAt pf c) 1) j)
      (Nat.pow_le_pow_right (by omega : 0 < qOfAt pf c + 1) hj))
      (le_trans (by unfold ordWAt; omega) (ordW_le_wordLenAt pf c))
  have h1 : 1 ≤ ordWordLen (ordLAt pf c) (ordQAt pf c) (ordWAt pf c) := le_trans (by omega) (two_le_ordWordLenAt pf c)
  intro h hh
  simp only [ordDeclAt, List.mem_append] at hh
  rcases hh with (hh | hh) | hh
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hh
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    refine ⟨?_, h1, boxed_litVal _ _ _ _, fun l hl => ?_⟩
    · show nCls c ^ (ordDegAt pf c * lenI k) ≤ _
      rw [pow_mul]
      exact hq _ ((lenI_le k).trans (by norm_num))
    · simp only [litSlot, Option.some.injEq] at hl
      subst hl
      exact List.le_sum_of_mem (List.mem_map.2 ⟨palStateAt pf c k, List.mem_map.2 ⟨k, hk, rfl⟩, rfl⟩)
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hh
    refine ⟨?_, h1, boxed_fmul _ _ _ _ _, fun l hl => by simp at hl⟩
    rw [wsize_carW_wT]
    refine hq _ ?_
    have := length_encCodes_le 0 (palSorts k)
    rw [palSorts_length] at this
    have := lenI_le k
    omega
  · simp only [jSlotsAt, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl
    · exact ⟨(hq 2 (by norm_num)).trans' (by rw [sq]), (hq 1 (by norm_num)).trans' (by rw [pow_one]), hJ,
        fun l hl => by simp at hl⟩
    · exact ⟨h1, h1, boxed_fid 1, fun l hl => by simp at hl⟩
    · exact ⟨(hq 2 (by norm_num)).trans' (by rw [sq]), (hq 2 (by norm_num)).trans' (by rw [sq]),
        boxed_fmul _ _ _ _ _, fun l hl => by simp at hl⟩

/-- **The leaf literals fit the size bound** `ordLeafLT`: at most the size bound at the encoding literal of any
residue. -/
theorem leafLitLT_le_ordLeafLTAt (c : SheetCode) (r₀ : ℕ) :
    leafLitLTAt pf c (tyNorm (.list (.list Prog.numT)) (ordJLitAt pf c r₀)) (ordLeafDAt pf c) 8 ≤ ordLeafLTAt pf c :=
  leafLitLT_le_of_leAt pf c (tyNorm_ordJLit_leAt pf c r₀) _ _

end SymPlGH.Decision.Compile.Bal.OrdPal
