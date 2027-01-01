module

public import SymPlGH.Paper.OddMomentSharp.D.Size
public import SymPlGH.Decision.Compile.Bal.OrdPal.OrdinaryInts

/-!
# The integers of Theorem 43.9 read from a code

The integers `(n, p, k, d_G, cnt, litN, extraN)` at which the listed data of the ordinary rows are given, at the
period `T = ordL c` and the order `m = qOf c` of the replica: one generator of dimension `m`, no numbering, the
prescribed length `d_G = l_pre = preLen T m`, and the budgets of the listed data
(`paperPrm c = paperInts T m (paperCnt c) (ordLitN c) (paperExtraN c)`).

* `paperD c = n_rep = repCount T m` bounds the leaves of the literal table (`paperD_eq`), whose lengths are at most
  `l_rep = 2 ^ n_rep · 5` (`repLen_eq_pow`);
* `paperCnt c` bounds the declared slots and the listed generators for at most `n_rep` leaves
  (`paperDecl_gens_le_cnt`);
* the declared slots lie within `d_G` and the literal size bound `ordLitN c` (`paperDecl_within`), since
  `m ^ 8 ≤ l_pre` (`qOf_pow_le_preLen`);
* the listed generators between a leaf and a row have at most `l_pre` letters together (`gen_le_preLen_of`);
* `paperExtraN c` is the size bound of the extension at these integers (`paperExtBound_le`), with leaf literals of
  size at most `paperLeafLT c` (`leafLitLT_le_paperLeafLT`);
* all of them are computable (`paperPrm_computable`, `pairNormAtIdx_paperPrm_computable`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddMomentSharp

variable (pf : SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Algorithm.Language SymPlGH.Decision.Bounded
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OrdPal
open SymPlGH.Paper.OddMomentBounds
open SymPlGH.Decision.Spaces (Word)

/-! ### The integers -/

/-- **The number of representatives** `n_rep = 3 ^ (φ(T) m⁴)` at `T = ordL c`, `m = qOf c`. -/
def paperDAt (c : SheetCode) : ℕ := repCount (ordLAt pf c) (qOfAt pf c)

/-- `paperDAt` at the period of the procedure. -/
abbrev paperD := @paperDAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

/-- **The bound of the sizes of the leaf literals**: `leafLitLT` at the bound of the encoding literal, `n_rep` leaves
and palette leaves of length `5`. -/
def paperLeafLTAt (c : SheetCode) : ℕ := leafLitLTAt pf c (ordJNormAt pf c) (paperDAt pf c) 5

/-- `paperLeafLTAt` at the period of the procedure. -/
abbrev paperLeafLT := @paperLeafLTAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

/-- **The count bound** of the declared slots and the listed generators for at most `n_rep` leaves. -/
def paperCntAt (c : SheetCode) : ℕ := 2 * npAt pf c + 3 + (1 + paperDAt pf c * paperDAt pf c + paperDAt pf c + npAt pf c + 1) + 2

/-- `paperCntAt` at the period of the procedure. -/
abbrev paperCnt := @paperCntAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

/-- The integers of Theorem 43.9 before the extension bound. -/
def paperInts₀At (c : SheetCode) : PairInts := paperInts (ordLAt pf c) (qOfAt pf c) (paperCntAt pf c) (ordLitNAt pf c) 0

/-- `paperInts₀At` at the period of the procedure. -/
abbrev paperInts₀ := @paperInts₀At SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

/-- **The extension bound**: the size bound of the ordinary extension at the index bound of the integers, with the
prescribed length `l_pre`, at most `n_rep` leaves and leaf literals of size at most `paperLeafLT c`. -/
def paperExtraNAt (c : SheetCode) : ℕ :=
  extBound ordDataT (ordExtEAt pf c) (pairBndAtIdx paperIdx (paperInts₀At pf c).skel) (ordLitNAt pf c)
    (ordDataBAt pf c (pairBndAtIdx paperIdx (paperInts₀At pf c).skel) (preLen (ordLAt pf c) (qOfAt pf c)) (paperDAt pf c) (paperLeafLTAt pf c))

/-- `paperExtraNAt` at the period of the procedure. -/
abbrev paperExtraN := @paperExtraNAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

/-- **The integers of Theorem 43.9** read from a code. -/
def paperPrmAt (c : SheetCode) : PairInts := paperInts (ordLAt pf c) (qOfAt pf c) (paperCntAt pf c) (ordLitNAt pf c) (paperExtraNAt pf c)

/-- `paperPrmAt` at the period of the procedure. -/
abbrev paperPrm := @paperPrmAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

/-! ### The numbers -/

theorem paperD_eqAt (c : SheetCode) : 3 ^ (Nat.totient (ordLAt pf c) * (qOfAt pf c ^ 2) ^ 2) = paperDAt pf c := by
  unfold paperDAt repCount
  rw [← pow_mul]

/-- `paperD_eqAt` at the period of the procedure. -/
theorem paperD_eq (c : SheetCode) : 3 ^ (Nat.totient (ordL c) * (qOf c ^ 2) ^ 2) = paperD c :=
  paperD_eqAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c)

theorem repLen_eq_powAt (c : SheetCode) : 2 ^ paperDAt pf c * 5 = repLen (ordLAt pf c) (qOfAt pf c) := by
  unfold repLen givenLen paperDAt
  ring

/-- `repLen_eq_powAt` at the period of the procedure. -/
theorem repLen_eq_pow (c : SheetCode) : 2 ^ paperD c * 5 = repLen (ordL c) (qOf c) :=
  repLen_eq_powAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c)

theorem paperPrm_fieldsAt (c : SheetCode) : (paperPrmAt pf c).1 = 1 ∧ (paperPrmAt pf c).2.1 = qOfAt pf c ∧ (paperPrmAt pf c).2.2.1 = 1 ∧
    (paperPrmAt pf c).2.2.2.1 = preLen (ordLAt pf c) (qOfAt pf c) := ⟨rfl, rfl, rfl, rfl⟩

/-- `paperPrm_fieldsAt` at the period of the procedure. -/
theorem paperPrm_fields (c : SheetCode) : (paperPrm c).1 = 1 ∧ (paperPrm c).2.1 = qOf c ∧ (paperPrm c).2.2.1 = 1 ∧
    (paperPrm c).2.2.2.1 = preLen (ordL c) (qOf c) :=
  paperPrm_fieldsAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c)

theorem paperPrm_eqAt (c : SheetCode) :
    paperPrmAt pf c = (1, qOfAt pf c, 1, preLen (ordLAt pf c) (qOfAt pf c), paperCntAt pf c, ordLitNAt pf c, paperExtraNAt pf c) := by
  unfold paperPrmAt paperInts; rfl

/-- `paperPrm_eqAt` at the period of the procedure. -/
theorem paperPrm_eq (c : SheetCode) :
    paperPrm c = (1, qOf c, 1, preLen (ordL c) (qOf c), paperCnt c, ordLitN c, paperExtraN c) :=
  paperPrm_eqAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c)

theorem paperInts₀_eqAt (c : SheetCode) :
    paperInts₀At pf c = (1, qOfAt pf c, 1, preLen (ordLAt pf c) (qOfAt pf c), paperCntAt pf c, ordLitNAt pf c, 0) := by
  unfold paperInts₀At paperInts; rfl

/-- `paperInts₀_eqAt` at the period of the procedure. -/
theorem paperInts₀_eq (c : SheetCode) :
    paperInts₀ c = (1, qOf c, 1, preLen (ordL c) (qOf c), paperCnt c, ordLitN c, 0) :=
  paperInts₀_eqAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c)

theorem paperPrm_skelAt (c : SheetCode) : (paperPrmAt pf c).skel = (paperInts₀At pf c).skel := by
  rw [paperPrm_eqAt, paperInts₀_eqAt]; rfl

/-- `paperPrm_skelAt` at the period of the procedure. -/
theorem paperPrm_skel (c : SheetCode) : (paperPrm c).skel = (paperInts₀ c).skel :=
  paperPrm_skelAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c)

theorem five_le_repLenAt (c : SheetCode) : 5 ≤ repLen (ordLAt pf c) (qOfAt pf c) := by
  rw [← repLen_eq_powAt]
  have := Nat.one_le_two_pow (n := paperDAt pf c)
  omega

/-- `five_le_repLenAt` at the period of the procedure. -/
theorem five_le_repLen (c : SheetCode) : 5 ≤ repLen (ordL c) (qOf c) :=
  five_le_repLenAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c)

theorem repLen_le_preLenAt (c : SheetCode) : repLen (ordLAt pf c) (qOfAt pf c) ≤ preLen (ordLAt pf c) (qOfAt pf c) := by
  unfold preLen
  omega

/-- `repLen_le_preLenAt` at the period of the procedure. -/
theorem repLen_le_preLen (c : SheetCode) : repLen (ordL c) (qOf c) ≤ preLen (ordL c) (qOf c) :=
  repLen_le_preLenAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c)

theorem leaf_le_preLenAt (c : SheetCode) {n : ℕ} (hn : n ≤ repLen (ordLAt pf c) (qOfAt pf c)) : n ≤ (paperPrmAt pf c).2.2.2.1 :=
  hn.trans (repLen_le_preLenAt pf c)

/-- `leaf_le_preLenAt` at the period of the procedure. -/
theorem leaf_le_preLen (c : SheetCode) {n : ℕ} (hn : n ≤ repLen (ordL c) (qOf c)) : n ≤ (paperPrm c).2.2.2.1 :=
  leaf_le_preLenAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c) (n := n) (hn := hn)

theorem two_le_paperDGAt (c : SheetCode) : 2 ≤ (paperPrmAt pf c).2.2.2.1 :=
  le_trans (by omega) (leaf_le_preLenAt pf c (five_le_repLenAt pf c))

/-- `two_le_paperDGAt` at the period of the procedure. -/
theorem two_le_paperDG (c : SheetCode) : 2 ≤ (paperPrm c).2.2.2.1 :=
  two_le_paperDGAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c)

/-- **The powers of the order up to the eighth fit the prescribed length**: `m ^ j ≤ l_pre` for `j ≤ 8`. -/
theorem qOf_pow_le_preLenAt (c : SheetCode) {j : ℕ} (hj : j ≤ 8) : qOfAt pf c ^ j ≤ preLen (ordLAt pf c) (qOfAt pf c) := by
  have hpre : 2 ^ paperDAt pf c ≤ preLen (ordLAt pf c) (qOfAt pf c) := by
    have h := repLen_le_preLenAt pf c
    rw [← repLen_eq_powAt] at h
    omega
  refine le_trans ?_ hpre
  rcases Nat.lt_or_ge (qOfAt pf c) 2 with hq | hq
  · have : qOfAt pf c ^ j ≤ 1 := by
      interval_cases h : qOfAt pf c
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp
        · simp [Nat.zero_pow hj0]
      · simp
    exact this.trans (Nat.one_le_two_pow)
  · have hphi : 1 ≤ Nat.totient (ordLAt pf c) := Nat.totient_pos.2 (by have := (ordLAt_even_one_lt pf c).2; omega)
    have h8 : 8 * qOfAt pf c ≤ qOfAt pf c ^ 4 := by
      have h3 : 8 ≤ qOfAt pf c ^ 3 := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ qOfAt pf c ^ 3 := Nat.pow_le_pow_left hq 3
      calc 8 * qOfAt pf c ≤ qOfAt pf c ^ 3 * qOfAt pf c := Nat.mul_le_mul_right _ h3
        _ = qOfAt pf c ^ 4 := by ring
    have hD : qOfAt pf c ^ 4 ≤ paperDAt pf c := by
      unfold paperDAt repCount
      calc qOfAt pf c ^ 4 ≤ Nat.totient (ordLAt pf c) * qOfAt pf c ^ 4 := Nat.le_mul_of_pos_left _ hphi
        _ ≤ 3 ^ (Nat.totient (ordLAt pf c) * qOfAt pf c ^ 4) := (Nat.lt_pow_self (by norm_num)).le
    calc qOfAt pf c ^ j ≤ qOfAt pf c ^ 8 := Nat.pow_le_pow_right (by omega) hj
      _ ≤ (2 ^ qOfAt pf c) ^ 8 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 8
      _ = 2 ^ (8 * qOfAt pf c) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ paperDAt pf c := Nat.pow_le_pow_right (by norm_num) (h8.trans hD)

/-- `qOf_pow_le_preLenAt` at the period of the procedure. -/
theorem qOf_pow_le_preLen (c : SheetCode) {j : ℕ} (hj : j ≤ 8) : qOf c ^ j ≤ preLen (ordL c) (qOf c) :=
  qOf_pow_le_preLenAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c) (j := j) (hj := hj)

/-! ### The bounds at the integers -/

/-- **The declared slots and the listed generators fit the count bound** for at most `n_rep` leaves. -/
theorem paperDecl_gens_le_cntAt (c : SheetCode) (L : List ℝ) (J : FM) {nl : ℕ} (hnl : nl ≤ paperDAt pf c) :
    (ordDeclAt pf c L J).length + ((oRowsAt pf c nl).length + 2) ≤ (paperPrmAt pf c).2.2.2.2.1 := by
  show _ ≤ paperCntAt pf c
  rw [length_ordDeclAt, length_oRowsAt]
  unfold paperCntAt
  have := Nat.mul_le_mul hnl hnl
  omega

/-- `paperDecl_gens_le_cntAt` at the period of the procedure. -/
theorem paperDecl_gens_le_cnt (c : SheetCode) (L : List ℝ) (J : FM) {nl : ℕ} (hnl : nl ≤ paperD c) :
    (ordDecl c L J).length + ((oRows c nl).length + 2) ≤ (paperPrm c).2.2.2.2.1 :=
  paperDecl_gens_le_cntAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c) (L := L) (J := J) (nl := nl) (hnl := hnl)

/-- **The declared slots lie within the prescribed length and the literal size bound.** -/
theorem paperDecl_withinAt (c : SheetCode) (L : List ℝ) {J : FM} (hJ : Boxed (qOfAt pf c * qOfAt pf c) (qOfAt pf c) J) :
    ∀ h ∈ ordDeclAt pf c L J, h.Within (paperPrmAt pf c).2.2.2.1 (paperPrmAt pf c).2.2.2.2.2.1 := by
  have hq : ∀ j ≤ 8, qOfAt pf c ^ j ≤ (paperPrmAt pf c).2.2.2.1 := fun j hj => qOf_pow_le_preLenAt pf c hj
  have h1 : 1 ≤ (paperPrmAt pf c).2.2.2.1 := le_trans (by omega) (two_le_paperDGAt pf c)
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

/-- `paperDecl_withinAt` at the period of the procedure. -/
theorem paperDecl_within (c : SheetCode) (L : List ℝ) {J : FM} (hJ : Boxed (qOf c * qOf c) (qOf c) J) :
    ∀ h ∈ ordDecl c L J, h.Within (paperPrm c).2.2.2.1 (paperPrm c).2.2.2.2.2.1 :=
  paperDecl_withinAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c) (L := L) (J := J) (hJ := hJ)

/-- A right-nested word has as many leaves as letters, and one leaf when empty. -/
theorem length_leaves_canonL_le {α : Type} : ∀ l : List α, (leaves (canonL l)).length ≤ max l.length 1
  | [] => by simp [canonL, leaves]
  | [_] => by simp [canonL, leaves]
  | a :: b :: l => by
    have := length_leaves_canonL_le (b :: l)
    simp only [canonL, leaves, List.length_append, List.length_cons, List.length_nil] at this ⊢
    omega

/-- **A row over leaves of at most `l ≥ 4` letters has at most `2 l` letters.** -/
theorem rowLen_le_two_mulAt {c : SheetCode} {nl l : ℕ} {len : ℕ → ℕ} (hl : 4 ≤ l) (hlen : ∀ a < nl, len a ≤ l)
    {r : ORow} (hr : r ∈ oRowsAt pf c nl) : rowLen len r ≤ 2 * l := by
  cases r with
  | empty => exact Nat.zero_le _
  | join a b =>
    obtain ⟨ha, hb⟩ := mem_oRows_joinAt pf hr
    have := hlen a ha
    have := hlen b hb
    simp only [rowLen]
    omega
  | bend a =>
    have := hlen a (mem_oRows_bendAt pf hr)
    simp only [rowLen]
    omega
  | pal k =>
    have := length_encCodes_le 0 (palSorts k)
    rw [palSorts_length] at this
    have := lenI_le k
    simp only [rowLen]
    omega
  | capX =>
    simp only [rowLen]
    omega

/-- `rowLen_le_two_mulAt` at the period of the procedure. -/
theorem rowLen_le_two_mul {c : SheetCode} {nl l : ℕ} {len : ℕ → ℕ} (hl : 4 ≤ l) (hlen : ∀ a < nl, len a ≤ l)
    {r : ORow} (hr : r ∈ oRows c nl) : rowLen len r ≤ 2 * l :=
  rowLen_le_two_mulAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c) (nl := nl) (l := l) (len := len) (hl := hl) (hlen := hlen) (r := r) (hr := hr)

/-- **The listed generators fit the prescribed length**: a generator between `L^n` and `L^m` with `n + m ≤ 4`, or
with `n` the letters of the leaf of a row and `m` those of the row, for leaves of at most `l_rep` letters. -/
theorem gen_le_preLen_ofAt {c : SheetCode} {Lv : List ℝ} {T : OrdLitTableAt pf c Lv} {κ : Type} {iA : κ}
    (hT : ∀ b < T.nl, T.len b ≤ repLen (ordLAt pf c) (qOfAt pf c)) {X Y : Word (Bool ⊕ κ)}
    (h : ∃ n m : ℕ, X = lwA (.inr iA) n ∧ Y = lwA (.inr iA) m ∧
      (n + m ≤ 4 ∨ ∃ ρ ∈ oRowsAt pf c T.nl, n = T.len (T.leaf ρ) ∧ m = rowLen T.len ρ)) :
    (leaves X).length + (leaves Y).length ≤ (paperPrmAt pf c).2.2.2.1 := by
  obtain ⟨n, m, rfl, rfl, h⟩ := h
  have h1 : (leaves (lwA (.inr iA : Bool ⊕ κ) n)).length ≤ max n 1 := by
    simpa [lwA] using length_leaves_canonL_le (List.replicate n (.inr iA : Bool ⊕ κ))
  have h2 : (leaves (lwA (.inr iA : Bool ⊕ κ) m)).length ≤ max m 1 := by
    simpa [lwA] using length_leaves_canonL_le (List.replicate m (.inr iA : Bool ⊕ κ))
  have h5 := five_le_repLenAt pf c
  show _ ≤ preLen (ordLAt pf c) (qOfAt pf c)
  unfold preLen
  rcases h with h | ⟨ρ, hρ, rfl, rfl⟩
  · omega
  · have hn := hT _ (T.leaf_lt ρ hρ)
    have hm := rowLen_le_two_mulAt pf (by omega) hT hρ
    omega

/-- `gen_le_preLen_ofAt` at the period of the procedure. -/
theorem gen_le_preLen_of {c : SheetCode} {Lv : List ℝ} {T : OrdLitTable c Lv} {κ : Type} {iA : κ}
    (hT : ∀ b < T.nl, T.len b ≤ repLen (ordL c) (qOf c)) {X Y : Word (Bool ⊕ κ)}
    (h : ∃ n m : ℕ, X = lwA (.inr iA) n ∧ Y = lwA (.inr iA) m ∧
      (n + m ≤ 4 ∨ ∃ ρ ∈ oRows c T.nl, n = T.len (T.leaf ρ) ∧ m = rowLen T.len ρ)) :
    (leaves X).length + (leaves Y).length ≤ (paperPrm c).2.2.2.1 :=
  gen_le_preLen_ofAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c) (Lv := Lv) (T := T) (κ := κ) (iA := iA) (hT := hT) (X := X) (Y := Y) (h := h)

/-- **The leaf literals fit the size bound** `paperLeafLT`: at most the size bound at the encoding literal of any
residue. -/
theorem leafLitLT_le_paperLeafLTAt (c : SheetCode) (r₀ : ℕ) :
    leafLitLTAt pf c (tyNorm (.list (.list Prog.numT)) (ordJLitAt pf c r₀)) (paperDAt pf c) 5 ≤ paperLeafLTAt pf c :=
  leafLitLT_le_of_leAt pf c (tyNorm_ordJLit_leAt pf c r₀) _ _

/-- `leafLitLT_le_paperLeafLTAt` at the period of the procedure. -/
theorem leafLitLT_le_paperLeafLT (c : SheetCode) (r₀ : ℕ) :
    leafLitLT c (tyNorm (.list (.list Prog.numT)) (ordJLit c r₀)) (paperD c) 5 ≤ paperLeafLT c :=
  leafLitLT_le_paperLeafLTAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c) (r₀ := r₀)

/-- **The extension bound** at the integers of Theorem 43.9. -/
theorem paperExtBound_leAt (c : SheetCode) :
    extBound ordDataT (ordExtEAt pf c) (pairBndAtIdx paperIdx (paperPrmAt pf c).skel) (paperPrmAt pf c).2.2.2.2.2.1
      (ordDataBAt pf c (pairBndAtIdx paperIdx (paperPrmAt pf c).skel) (paperPrmAt pf c).2.2.2.1 (paperDAt pf c) (paperLeafLTAt pf c))
      ≤ (paperPrmAt pf c).2.2.2.2.2.2 := by
  rw [paperPrm_skelAt, paperPrm_eqAt]
  exact le_of_eq (by unfold paperExtraNAt; rfl)

/-- `paperExtBound_leAt` at the period of the procedure. -/
theorem paperExtBound_le (c : SheetCode) :
    extBound ordDataT (ordExtE c) (pairBndAtIdx paperIdx (paperPrm c).skel) (paperPrm c).2.2.2.2.2.1
      (ordDataB c (pairBndAtIdx paperIdx (paperPrm c).skel) (paperPrm c).2.2.2.1 (paperD c) (paperLeafLT c))
      ≤ (paperPrm c).2.2.2.2.2.2 :=
  paperExtBound_leAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c)

/-! ### Computability -/

section Comp

open SymPlGH.Algorithm

theorem np_computableAt : Computable (npAt pf) :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_add.to_comp.comp (Prog.ordL_computableAt pf) (Computable.const 8))).of_eq fun _ => rfl

/-- `np_computableAt` at the period of the procedure. -/
theorem np_computable : Computable np :=
  np_computableAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

theorem paperD_computableAt : Computable (paperDAt pf) := by
  have hpow := primrec₂_natPow.to_comp
  exact (hpow.comp (Computable.const 3) (Primrec.nat_mul.to_comp.comp
    (SymPlGH.Decision.Branch.totient_computable.comp (Prog.ordL_computableAt pf))
    (hpow.comp (qOf_computableAt pf) (Computable.const 4)))).of_eq fun _ => rfl

/-- `paperD_computableAt` at the period of the procedure. -/
theorem paperD_computable : Computable paperD :=
  paperD_computableAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

theorem paperLeafLT_computableAt : Computable (paperLeafLTAt pf) :=
  ((leafLitLT_computableAt pf).comp (Computable.pair Computable.id (Computable.pair (ordJNorm_computableAt pf)
    (Computable.pair (paperD_computableAt pf) (Computable.const 5))))).of_eq fun _ => rfl

/-- `paperLeafLT_computableAt` at the period of the procedure. -/
theorem paperLeafLT_computable : Computable paperLeafLT :=
  paperLeafLT_computableAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

theorem paperCnt_computableAt : Computable (paperCntAt pf) := by
  have mul := Primrec.nat_mul.to_comp
  have add := Primrec.nat_add.to_comp
  exact (add.comp (add.comp (add.comp (mul.comp (Computable.const 2) (np_computableAt pf)) (Computable.const 3))
    (add.comp (add.comp (add.comp (add.comp (Computable.const 1) (mul.comp (paperD_computableAt pf) (paperD_computableAt pf)))
      (paperD_computableAt pf)) (np_computableAt pf)) (Computable.const 1))) (Computable.const 2)).of_eq fun _ => rfl

/-- `paperCnt_computableAt` at the period of the procedure. -/
theorem paperCnt_computable : Computable paperCnt :=
  paperCnt_computableAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

theorem preLen_ord_computableAt : Computable fun c => preLen (ordLAt pf c) (qOfAt pf c) :=
  preLen_computable.comp (Prog.ordL_computableAt pf) (qOf_computableAt pf)

/-- `preLen_ord_computableAt` at the period of the procedure. -/
theorem preLen_ord_computable : Computable fun c => preLen (ordL c) (qOf c) :=
  preLen_ord_computableAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

/-- The integers with given budgets are computable. -/
theorem paperInts_ord_computableAt {cnt litN extraN : SheetCode → ℕ} (hc : Computable cnt) (hl : Computable litN)
    (he : Computable extraN) :
    Computable fun c => paperInts (ordLAt pf c) (qOfAt pf c) (cnt c) (litN c) (extraN c) :=
  (Computable.const 1).pair ((qOf_computableAt pf).pair ((Computable.const 1).pair
    ((preLen_ord_computableAt pf).pair (hc.pair (hl.pair he)))))

/-- `paperInts_ord_computableAt` at the period of the procedure. -/
theorem paperInts_ord_computable {cnt litN extraN : SheetCode → ℕ} (hc : Computable cnt) (hl : Computable litN)
    (he : Computable extraN) :
    Computable fun c => paperInts (ordL c) (qOf c) (cnt c) (litN c) (extraN c) :=
  paperInts_ord_computableAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (cnt := cnt) (litN := litN) (extraN := extraN) (hc := hc) (hl := hl) (he := he)

theorem paperInts₀_computableAt : Computable (paperInts₀At pf) :=
  paperInts_ord_computableAt pf (paperCnt_computableAt pf) (ordLitN_computableAt pf) (Computable.const 0)

/-- `paperInts₀_computableAt` at the period of the procedure. -/
theorem paperInts₀_computable : Computable paperInts₀ :=
  paperInts₀_computableAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

theorem paperExtraN_computableAt : Computable (paperExtraNAt pf) := by
  have hB : Computable fun c => pairBndAtIdx paperIdx (paperInts₀At pf c).skel :=
    (pairBndAtIdx_computable paperIdx_computable).comp (skel_primrec.to_comp.comp (paperInts₀_computableAt pf))
  exact ((ordExtBound_computableAt pf).comp (Computable.pair Computable.id (Computable.pair hB (Computable.pair
    (ordLitN_computableAt pf) (Computable.pair (preLen_ord_computableAt pf) (Computable.pair (paperD_computableAt pf)
      (paperLeafLT_computableAt pf))))))).of_eq fun _ => rfl

/-- `paperExtraN_computableAt` at the period of the procedure. -/
theorem paperExtraN_computable : Computable paperExtraN :=
  paperExtraN_computableAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

theorem paperPrm_computableAt : Computable (paperPrmAt pf) :=
  paperInts_ord_computableAt pf (paperCnt_computableAt pf) (ordLitN_computableAt pf) (paperExtraN_computableAt pf)

/-- `paperPrm_computableAt` at the period of the procedure. -/
theorem paperPrm_computable : Computable paperPrm :=
  paperPrm_computableAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

/-- **The size bound at the integers of Theorem 43.9 is computable.** -/
theorem pairNormAtIdx_paperPrm_computableAt : Computable fun c => pairNormAtIdx paperIdx (paperPrmAt pf c) :=
  (pairNormAtIdx_computable paperIdx_computable).comp (paperPrm_computableAt pf)

/-- `pairNormAtIdx_paperPrm_computableAt` at the period of the procedure. -/
theorem pairNormAtIdx_paperPrm_computable : Computable fun c => pairNormAtIdx paperIdx (paperPrm c) :=
  pairNormAtIdx_paperPrm_computableAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

end Comp

end SymPlGH.Paper.OddMomentSharp
