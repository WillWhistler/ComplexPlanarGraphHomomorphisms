module

public import SymPlGH.Decision.Even.Bound.PartsSize

/-!
# The input bound of the even test

Theorem 42.2 (the positive search is bounded in terms of the input: at finite type at most `P` currents per
bank and at most `B_*` names, each of dimension at most `B_*`, are used, so every
search over shapes is bounded), with Theorem 45.2.

The counts of the frame of the even certificate (`FrameCounts F d P B L`) are those of its construction: at most
`P` currents per bank, so `nC ≤ 4P` and `nL ≤ 2N + 2P + nV_L + nV_R` (the strings of the grades, the bank letters
and one field-decoder letter per vertex coupon), at most `B` names of dimension at most `B`, letters of dimension at
most `L`, the products of the ordered same-shore pairs (`nP ≤ nC²`), the transports of the letters and currents
(`nT ≤ 2 nL nC`), one vertex coupon per field pair and grade, blocks bounded by the products of the dimensions
(`bm c l ≤ cdim c · cdim (l + 1)`), shortest paths of entries below the block numbers, the completion generators
of the blocks of the names and letters, and per generator at most as many terms as the dimension of its word
(Theorem 42.2: the actual states of the expansion are chosen among a basis of the span of the actual states on the
word; a word of a generator has at most `2B + 1` letters of dimension at most `L`, `wd_genW_le`). From these the
numbers of the frame are at most `frameBound` (`frameSize_of_counts`).

At a certificate `w` of Theorem 11.1 the parameters are read from `w`: the grades `N = 2^(t+1)`, the colours
`q = n^(N+2)`, the bank bound `P = bankOf w` and the name bound `B = namesOf w` of Theorem 42.2, the field
pairs of the cyclic datum (`fieldPairsOf`), and a bound `lb w` of the dimensions of the letters (`frameBoundOf`).
The code of the parts is then at most `evenBound lb c`, the largest value over the candidates of Theorem 11.1
(`encode_parts_le_evenBound`), and `evenBound lb` is computable when `lb` is primitive recursive
(`evenBound_computable`). The keys of the table letters have arity at most 2, so a table letter has dimension at
most `(2q)²`, and the words of the strings and of the field decoders have at most `2N + 1` letters: the letters of
the frame have dimension at most `((2q)²)^(2N + 1)` (`letterDimOf`), and the input bound of the even test is
`evenInputBound = evenBound letterDimOf` (`evenInputBound_computable`, `encode_parts_le_evenInputBound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Bound

open SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Cert SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct SymPlGH.Decision.Branch SymPlGH.Decision.Run

/-- **The counts of the frame of an even certificate** (Theorem 42.2): at most `P` currents per bank, at most `B` names
of dimension at most `B`, letters of dimension at most `L`, the products, transports, vertex coupons, blocks,
paths, generators and terms of the construction. -/
structure FrameCounts (F : CertFrame) (d : CycCode) (P B L : ℕ) : Prop where
  nN : F.nN ≤ B
  ndim : ∀ i < F.nN, F.ndim i ≤ B
  ldim : ∀ x < F.nL, F.ldim x ≤ L
  nC : F.nC ≤ 4 * P
  nL : F.nL ≤ 2 * F.N + 2 * P + F.nV false + F.nV true
  nP : F.nP ≤ F.nC ^ 2
  nT : F.nT ≤ 2 * F.nL * F.nC
  nV : ∀ sh, F.nV sh ≤ (shorePairs d sh).length * F.N
  bm : ∀ c ≤ F.nrem, ∀ l < F.nrem, F.bm c l ≤ F.cdimF c * F.cdimF (l + 1)
  pathLen : ∀ k ≤ F.nN, (F.path k).length ≤ F.nN
  pathIdx : ∀ k ≤ F.nN, ∀ a ∈ F.path k, ∃ c ≤ F.nN, a.2 < F.bm c (pieceRem F.nN a.1)
  nG : F.nG ≤ ∑ k ∈ Finset.range (F.nN + 1), ∑ x ∈ Finset.range F.nL,
    (F.bm k (pieceRem F.nN (x, false)) + F.bm k (pieceRem F.nN (x, true)))
  terms : ∀ g < F.nG, (F.gen g).2.length ≤ F.wd (F.genW g)

/-- The bound of the number of letters. -/
def lettersBound (N P pr : ℕ) : ℕ := 2 * N + 2 * P + 2 * (pr * N)

/-- The bound of the dimensions of the codes. -/
def codeDimBound (B L : ℕ) : ℕ := 1 + B + L

/-- **The bound of the numbers of the frame** at the replica base `n`, the colours `q`, the grades `N`, the bank
bound `P`, the name bound `B`, the letter bound `L` and `pr` field pairs. -/
def frameBound (n q N P B L pr : ℕ) : ℕ :=
  1 + n + q + N + B + L + lettersBound N P pr + (4 * P) ^ 2 + 2 * lettersBound N P pr * (4 * P) + pr * N + pr +
    codeDimBound B L ^ 2 + (B + 1) * (2 * lettersBound N P pr) * codeDimBound B L ^ 2 + (L + 1) ^ (2 * B + 1)

/-- **The word of a completion generator has dimension at most `(L + 1)^(2B + 1)`**: it has at most `2B + 1`
letters, each of dimension at most `L`. -/
theorem wd_genW_le {F : CertFrame} {d : CycCode} (FO : F.FrameOK d) {P B L : ℕ} (FC : FrameCounts F d P B L)
    {g : ℕ} (hg : g < F.nG) : F.wd (F.genW g) ≤ (L + 1) ^ (2 * B + 1) := by
  obtain ⟨h1, h2, h3, -, -⟩ := FO.gen_ok g hg
  have hk : F.bcode (F.gen g).1.1 (pieceRem F.nN (F.gen g).1.2.1) (F.gen g).1.2.2 ≤ F.nN :=
    FO.bcode_le _ (by unfold CertFrame.nrem; omega) _ (pieceRem_lt_nrem F h2) _ h3
  have hlen : (F.genW g).length ≤ 2 * B + 1 := by
    unfold CertFrame.genW CertFrame.genOutW CertFrame.genInW bentW pathWord
    simp only [List.length_append, List.length_map, List.length_reverse, List.length_singleton]
    have := FC.pathLen _ h1
    have := FC.pathLen _ hk
    have := FC.nN
    omega
  have hdim : ∀ a ∈ dimsOf F.dimL (F.genW g), a ≤ L + 1 := by
    intro a ha
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    unfold CertFrame.dimL
    split_ifs with hx
    · have := FC.ldim x.1 hx; omega
    · omega
  calc F.wd (F.genW g) ≤ (L + 1) ^ (dimsOf F.dimL (F.genW g)).length := prod_le_pow hdim
    _ = (L + 1) ^ (F.genW g).length := by rw [dimsOf, List.length_map]
    _ ≤ (L + 1) ^ (2 * B + 1) := Nat.pow_le_pow_right (by omega) hlen

/-- **The numbers of a well-formed frame with these counts are at most `frameBound`.** -/
theorem frameSize_of_counts {F : CertFrame} {d : CycCode} (FO : F.FrameOK d) {n q N P B L pr : ℕ}
    (FC : FrameCounts F d P B L) (hq₀ : F.q₀ ≤ n) (hq : F.q ≤ q) (hN : F.N ≤ N)
    (hpr : ∀ sh, (shorePairs d sh).length ≤ pr) : FrameSize F (frameBound n q N P B L pr) := by
  have hV : ∀ sh, F.nV sh ≤ pr * N := fun sh => (FC.nV sh).trans (Nat.mul_le_mul (hpr sh) hN)
  have hL : F.nL ≤ lettersBound N P pr := by
    unfold lettersBound; have := hV false; have := hV true; have := FC.nL; omega
  have hC := FC.nC
  have hdims : ∀ e ∈ F.dims, e ≤ B + L := by
    intro e he
    unfold CertFrame.dims at he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
      have := FC.ndim i (List.mem_range.1 hi); omega
    · obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
      rw [List.eq_of_mem_replicate he]
      have := FC.ldim x (List.mem_range.1 hx); omega
  have hcd : ∀ c, F.cdimF c ≤ codeDimBound B L := by
    intro c
    unfold CertFrame.cdimF codeDimBound
    split_ifs
    · omega
    · by_cases hc : c - 1 < F.dims.length
      · rw [List.getD_eq_getElem _ _ hc]; have := hdims _ (List.getElem_mem hc); omega
      · rw [List.getD_eq_default _ _ (by omega)]; omega
  have hbm : ∀ c ≤ F.nrem, ∀ l < F.nrem, F.bm c l ≤ codeDimBound B L ^ 2 := fun c hc l hl =>
    (FC.bm c hc l hl).trans (by rw [pow_two]; exact Nat.mul_le_mul (hcd c) (hcd (l + 1)))
  have hG : F.nG ≤ (B + 1) * (2 * lettersBound N P pr) * codeDimBound B L ^ 2 := by
    refine FC.nG.trans ?_
    calc ∑ k ∈ Finset.range (F.nN + 1), ∑ x ∈ Finset.range F.nL,
          (F.bm k (pieceRem F.nN (x, false)) + F.bm k (pieceRem F.nN (x, true)))
        ≤ ∑ _k ∈ Finset.range (F.nN + 1), ∑ _x ∈ Finset.range F.nL, 2 * codeDimBound B L ^ 2 := by
          refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun x hx => ?_
          have hk := Finset.mem_range.1 hk
          have hx := Finset.mem_range.1 hx
          have hknr : k ≤ F.nrem := by unfold CertFrame.nrem; omega
          have h1 := hbm k hknr _ (pieceRem_lt_nrem F (a := (x, false)) hx)
          have h2 := hbm k hknr _ (pieceRem_lt_nrem F (a := (x, true)) hx)
          omega
      _ = (F.nN + 1) * (F.nL * (2 * codeDimBound B L ^ 2)) := by simp
      _ ≤ (B + 1) * (lettersBound N P pr * (2 * codeDimBound B L ^ 2)) :=
          Nat.mul_le_mul (by have := FC.nN; omega) (Nat.mul_le_mul_right _ hL)
      _ = (B + 1) * (2 * lettersBound N P pr) * codeDimBound B L ^ 2 := by ring
  have hP : F.nP ≤ (4 * P) ^ 2 := FC.nP.trans (Nat.pow_le_pow_left hC 2)
  have hT : F.nT ≤ 2 * lettersBound N P pr * (4 * P) :=
    FC.nT.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL) hC)
  have hB := FC.nN
  have h4 : 4 * P ≤ (4 * P) ^ 2 := Nat.le_self_pow (by norm_num) _
  unfold frameBound
  refine ⟨by omega, by omega, by omega, by omega, by omega,
    fun i hi => by have := FC.ndim i hi; omega, by omega, fun x hx => by have := FC.ldim x hx; omega,
    by omega, by omega, by omega, fun sh => by have := hV sh; omega,
    fun sh m hm => by have := (FO.vn_ok sh m hm).2.2.2.1; have := hpr sh; omega,
    fun c hc l hl => by have := hbm c hc l hl; omega,
    fun k hk => by have := FC.pathLen k hk; omega,
    fun k hk a ha => ?_, by omega, fun g hg => by have := FC.terms g hg; have := wd_genW_le FO FC hg; omega⟩
  obtain ⟨c, hc, hlt⟩ := FC.pathIdx k hk a ha
  have hx : a.1.1 < F.nL := FO.path_lt k hk a.1 (List.mem_map_of_mem ha)
  have := hbm c (by unfold CertFrame.nrem; omega) _ (pieceRem_lt_nrem F hx)
  omega

/-! ### The parameters at a certificate -/

/-- The number of field pairs of the cyclic datum of a certificate. -/
def fieldPairsOf (w : PrimCert) : ℕ :=
  (cycData w.couponExponent w.period w.t w.n w.cExp w.moments).2.2.2.2.1.length +
    (cycData w.couponExponent w.period w.t w.n w.cExp w.moments).2.2.2.2.2.1.length

/-- The function `fieldPairsOf` is primitive recursive. -/
theorem fieldPairsOf_primrec : Primrec fieldPairsOf := by
  have h : Primrec fun w : PrimCert => cycData w.couponExponent w.period w.t w.n w.cExp w.moments :=
    (cycData_primrec.comp certIn_primrec).of_eq fun _ => rfl
  have h4 : Primrec fun w : PrimCert =>
      (cycData w.couponExponent w.period w.t w.n w.cExp w.moments).2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp h)))
  have h1 := Primrec.list_length.comp (Primrec.fst.comp h4)
  have h2 := Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp h4))
  exact (Primrec.nat_add.comp h1 h2).of_eq fun _ => rfl

/-- The number of pairs of a shore of the cyclic datum is at most the number of field pairs of the
    certificate. -/
theorem shorePairs_le {c : SheetCode} {w : PrimCert} {d : CycCode} (hd : cycOf c w = some d) (sh : Bool) :
    (shorePairs d sh).length ≤ fieldPairsOf w := by
  have hd' : cycData w.couponExponent w.period w.t w.n w.cExp w.moments = d := Option.some.inj hd
  subst hd'
  unfold fieldPairsOf shorePairs
  cases sh <;> simp

/-- `frameBound` is primitive recursive in its arguments. -/
theorem frameBound_primrec {α : Type} [Primcodable α] {n q N P B L pr : α → ℕ} (hn : Primrec n) (hq : Primrec q)
    (hN : Primrec N) (hP : Primrec P) (hB : Primrec B) (hL : Primrec L) (hpr : Primrec pr) :
    Primrec fun x => frameBound (n x) (q x) (N x) (P x) (B x) (L x) (pr x) := by
  have c : ∀ k : ℕ, Primrec fun _ : α => k := fun k => Primrec.const k
  have hlb : Primrec fun x => lettersBound (N x) (P x) (pr x) :=
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (c 2) hN) (Primrec.nat_mul.comp (c 2) hP))
      (Primrec.nat_mul.comp (c 2) (Primrec.nat_mul.comp hpr hN))).of_eq fun _ => rfl
  have hcd : Primrec fun x => codeDimBound (B x) (L x) :=
    (Primrec.nat_add.comp (Primrec.nat_add.comp (c 1) hB) hL).of_eq fun _ => rfl
  have h4P : Primrec fun x => 4 * P x := Primrec.nat_mul.comp (c 4) hP
  have t1 : Primrec fun x => 1 + n x + q x + N x + B x + L x + lettersBound (N x) (P x) (pr x) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (c 1) hn) hq) hN) hB) hL) hlb
  have t2 : Primrec fun x => (4 * P x) ^ 2 := pow_primrec.comp h4P (c 2)
  have t3 : Primrec fun x => 2 * lettersBound (N x) (P x) (pr x) * (4 * P x) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (c 2) hlb) h4P
  have t4 : Primrec fun x => pr x * N x := Primrec.nat_mul.comp hpr hN
  have t5 : Primrec fun x => codeDimBound (B x) (L x) ^ 2 := pow_primrec.comp hcd (c 2)
  have t6 : Primrec fun x => (B x + 1) * (2 * lettersBound (N x) (P x) (pr x)) * codeDimBound (B x) (L x) ^ 2 :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp hB (c 1)) (Primrec.nat_mul.comp (c 2) hlb)) t5
  have t7 : Primrec fun x => (L x + 1) ^ (2 * B x + 1) :=
    pow_primrec.comp (Primrec.nat_add.comp hL (c 1)) (Primrec.nat_add.comp (Primrec.nat_mul.comp (c 2) hB) (c 1))
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp t1 t2) t3) t4) hpr) t5) t6) t7).of_eq
    fun _ => rfl

/-- **The bound of the dimensions of the letters at a certificate**: `((2q)²)^(2N + 1)`. The keys of the table
letters have arity at most 2, so a table letter has dimension at most `(2q)²`, and the words of the strings and of
the field decoders have at most `2N + 1` letters. -/
def letterDimOf (w : PrimCert) : ℕ := ((2 * qOf w) ^ 2) ^ (2 * hOf w + 1)

/-- The function `letterDimOf` is primitive recursive. -/
theorem letterDimOf_primrec : Primrec letterDimOf :=
  (pow_primrec.comp (pow_primrec.comp (Primrec.nat_mul.comp (Primrec.const 2) qOf_primrec) (Primrec.const 2))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hOf_primrec) (Primrec.const 1))).of_eq
    fun _ => rfl

/-! ### The input bound -/

/-- The bound of the numbers of the frame at a certificate and a bound `lb` of the dimensions of the letters. -/
def frameBoundOf (lb : PrimCert → ℕ) (w : PrimCert) : ℕ :=
  frameBound w.n (qOf w) (hOf w) (bankOf w) (namesOf w) (lb w) (fieldPairsOf w)

/-- `frameBoundOf` is primitive recursive in its arguments. -/
theorem frameBoundOf_primrec {lb : PrimCert → ℕ} (hlb : Primrec lb) : Primrec (frameBoundOf lb) :=
  frameBound_primrec n_primrec qOf_primrec hOf_primrec bankOf_primrec namesOf_primrec hlb fieldPairsOf_primrec

/-- **The input bound of the even test** at a bound `lb` of the dimensions of the letters: the largest bound of
the code of the parts over the candidates of Theorem 11.1. -/
def evenBound (lb : PrimCert → ℕ) (c : SheetCode) : ℕ := overCands (fun w => partsBound (frameBoundOf lb w)) c

/-- **The input bound of the even test is computable** at a primitive recursive bound of the letters. -/
theorem evenBound_computable {lb : PrimCert → ℕ} (hlb : Primrec lb) : Computable (evenBound lb) :=
  overCands_computable (partsBound_primrec.comp (frameBoundOf_primrec hlb))

/-- **The code of the parts of the even certificate is at most the input bound** (Theorem 42.2): at a candidate `w` of
Theorem 11.1 with cyclic datum `d`, a well-formed frame at `d` with `2^(t+1)` grades and the counts of the
construction at the bank bound `bankOf w`, the name bound `namesOf w` and the letter bound `lb w`. -/
theorem encode_parts_le_evenBound {lb : PrimCert → ℕ} {c : SheetCode} {w : PrimCert} (hw : w ∈ primCands c)
    {d : CycCode} (hd : cycOf c w = some d) {F : CertFrame} (FO : F.FrameOK d) (hN : F.N = hOf w)
    (FC : FrameCounts F d (bankOf w) (namesOf w) (lb w)) : Encodable.encode F.parts ≤ evenBound lb c := by
  have hd' : cycData w.couponExponent w.period w.t w.n w.cExp w.moments = d := Option.some.inj hd
  have hq₀ : F.q₀ = w.n := by rw [← FO.labels, ← hd']; rfl
  have hq : F.q = qOf w := by rw [← FO.replica, hq₀]; rfl
  have hS := frameSize_of_counts FO FC hq₀.le hq.le hN.le (shorePairs_le hd)
  exact (hS.encode_parts_le FO).trans (le_overCands (fun w => partsBound (frameBoundOf lb w)) hw)

/-- **The input bound of the even test** (Theorem 42.2): the input bound at the letters of dimension at most
`((2q)²)^(2N + 1)`. -/
def evenInputBound : SheetCode → ℕ := evenBound letterDimOf

/-- **The input bound of the even test is computable.** -/
theorem evenInputBound_computable : Computable evenInputBound := evenBound_computable letterDimOf_primrec

/-- **The code of the parts of the even certificate is at most the input bound of the even test** (Theorem 42.2): at
a candidate `w` of Theorem 11.1 with cyclic datum `d`, a well-formed frame at `d` with `2^(t+1)` grades and the
counts of the construction at the bank bound `bankOf w`, the name bound `namesOf w` and the letter bound
`letterDimOf w`. -/
theorem encode_parts_le_evenInputBound {c : SheetCode} {w : PrimCert} (hw : w ∈ primCands c) {d : CycCode}
    (hd : cycOf c w = some d) {F : CertFrame} (FO : F.FrameOK d) (hN : F.N = hOf w)
    (FC : FrameCounts F d (bankOf w) (namesOf w) (letterDimOf w)) : Encodable.encode F.parts ≤ evenInputBound c :=
  encode_parts_le_evenBound hw hd FO hN FC

end SymPlGH.Decision.Even.Bound
