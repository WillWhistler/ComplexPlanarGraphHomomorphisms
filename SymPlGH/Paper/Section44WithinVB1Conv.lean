module

public import SymPlGH.Paper.Section44WithinBoundsVB1
public import SymPlGH.Paper.Section44QueryTrimValid
public import SymPlGH.Paper.Section44WithinVB1Cut
public import SymPlGH.Paper.Section44WithinVB1Skel
public import SymPlGH.Paper.Section44WithinBoundsInv

/-!
# Rule (VB1) at the certificate of Theorem 44.4: the conversions

The facts that turn rule (VB1) at the completion of the cut table (`VB1Cut`), with the tables of the skeleton
(`SkelTables`) and the printed dimensions of the outer letters (`OuterPrinted`), into rule (VB1) at the certificate
with the queries that validity and the sentence read (`VB1At`).

* `pairBndPrinted_le_skelB`: the skeleton bound at a stable index up to the bound of Step 5 is within `skelB`.
* `oN0P_mono`, `oSlotXP_mono`: the slot bounds are monotone in the skeleton bound.
* `tableSpaces_fillReq`: the spaces of the requests of a completed grading part are those of its memberships.
* `mem_queriesOf_iff`: the queries of a tested space are its query keys.
* `outerRows_of_outerPrinted`: the printed dimensions of the outer letters give the outer clause of (VB1).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal.OddCol

/-! ### The bounds -/

/-- A value of a function at a member of a list is at most the largest value along the list. -/
theorem le_foldr_max_map {α : Type} (f : α → ℕ) : ∀ {l : List α} {a : α}, a ∈ l →
    f a ≤ l.foldr (fun b m => max m (f b)) 0
  | [], _, h => absurd h List.not_mem_nil
  | b :: l, a, h => by
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_right _ _
    · exact (le_foldr_max_map f h).trans (le_max_left _ _)

/-- **The skeleton bound at a stable index up to the bound of Step 5 is within `skelB`.** -/
theorem pairBndPrinted_le_skelB (c : SheetCode) (w : PrimCert) {ia : ℕ}
    (hia : ia ≤ printedIdx w.n (printedPeriod w)) :
    pairBndPrinted w.n (printedPeriod w) (prmW (candInts c w) (printedPeriod w) ia).skel ≤ skelB c w :=
  le_foldr_max_map (fun ia => pairBndPrinted w.n (printedPeriod w) (prmW (candInts c w) (printedPeriod w) ia).skel)
    (List.mem_range.2 (Nat.lt_succ_of_le hia))

/-- The bound on the decoding slots is monotone in the skeleton bound. -/
theorem decPartB_mono {nc nI U Na Wa B B' : ℕ} (h : B ≤ B') : decPartB nc nI U Na Wa B ≤ decPartB nc nI U Na Wa B' := by
  unfold decPartB
  gcongr

/-- **The number of the slots below the grading part is monotone in the skeleton bound.** -/
theorem oN0P_mono (Λ : SymPlGH.Decision.Loops.Cut.PlainLengths) (x : OddInts) {B B' : ℕ} (N : ℕ) (h : B ≤ B') :
    oN0P Λ x B N ≤ oN0P Λ x B' N := by
  unfold oN0P
  have := decPartB_mono (nc := oTabN x + 1) (nI := oK x) (U := oDA x + 4)
    (Na := GradTab.ansCardB (oTabP Λ x N).N (oTabP Λ x N).W (oTabP Λ x N).S (oDA x)) (Wa := oWaP Λ x N) h
  omega

/-- **The bound on the sizes of the appended slots is monotone in the skeleton bound.** -/
theorem oSlotXP_mono (Λ : SymPlGH.Decision.Loops.Cut.PlainLengths) (x : OddInts) {B B' : ℕ} (N : ℕ) (h : B ≤ B') :
    oSlotXP Λ x B N ≤ oSlotXP Λ x B' N := by
  unfold oSlotXP
  have h1 : (B + 1) ^ (2 + oWaP Λ x N * (B + 2)) ≤ (B' + 1) ^ (2 + oWaP Λ x N * (B' + 2)) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by gcongr))
  gcongr

/-! ### The keys -/

/-- **The spaces of the requests of a completed grading part are those of its memberships.** -/
theorem tableSpaces_fillReq (s : Shape) (g : GPart) : s.tableSpaces (fillReq s g) = s.memSpaces g := by
  unfold Shape.tableSpaces Shape.memSpaces fillReq reqTable
  simp only [GPart.mems_withMems, List.flatMap_map, unpackRequest_packRequest]

/-- **The queries of a tested space are its query keys.** -/
theorem mem_queriesOf_iff (s : Shape) (t : (ℕ × List ℕ) × (ℕ × List ℕ)) (k : List ℕ × List ℕ) :
    k ∈ queriesOf s t ↔ k ∈ s.spaceKeys t := by
  unfold queriesOf Shape.spaceKeys
  simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq, Bool.and_eq_true]

/-! ### The outer letters -/

/-- **The printed dimensions of the outer letters give the outer clause of (VB1)** (rows 18, 21, 24 and (PC2)),
and the objects of the carried wires have dimension at most `n_P^{2 n_num − 1}`. -/
theorem outerRows_of_outerPrinted {n δ : ℕ} {g : GPart} (h : OuterPrinted n δ g) :
    OuterRows n δ g ∧ ProofBounds (dCarried n) g := by
  obtain ⟨N, hN, hlen, hb⟩ := h
  have hNe : outerN g = N := by
    unfold outerN
    omega
  refine ⟨⟨by rw [hNe]; omega, by rw [hNe]; exact hN, fun i hi h2 => (hb i hi).1 h2,
    fun i hi h2 h3 => (hb i hi).2.1 h2 h3, fun i hi h2 h3 => (hb i hi).2.2.1 h2 h3,
    fun i hi h2 h3 => (hb i hi).2.2.2.2.1 (by rw [hNe] at h2; exact h2) (by rw [hNe] at h3; omega),
    fun i hi h2 => (hb i hi).2.2.2.2.2 (by rw [hNe] at h2; omega)⟩,
    ⟨fun i hi h2 h3 => (hb i hi).2.2.2.1 h2 (by rw [hNe] at h3; exact h3)⟩⟩

/-! ### The terms of a row -/

theorem sixteen_succ_le (n : ℕ) : 16 * (n + 1) ≤ 2 * 3 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have : 3 ^ (n + 1 + 2) = 3 * 3 ^ (n + 2) := by ring
    have h9 : 9 ≤ 3 ^ (n + 2) := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem two_mul_succ_le_three_pow (d : ℕ) : 2 * d + 1 ≤ 3 ^ d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have : 3 ^ (d + 1) = 3 * 3 ^ d := by ring
    have : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    omega

/-- The listed leaves of the odd branch, a numeric bound. -/
theorem leafA_le (n h : ℕ) :
    2 + 2 * oddGensN n h + 2 * h ≤ 16 * (n + 1) * (h + 1) ^ (n + 2) := by
  unfold oddGensN
  have hP : 1 ≤ (h + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have e : (h + 1) ^ (n + 2) = (h + 1) ^ n * (h + 1) ^ 2 := by ring
  rw [e]
  set P := (h + 1) ^ n
  have hm : 1 ≤ (n + 1) * P := Nat.one_le_iff_ne_zero.2 (by positivity)
  nlinarith [hm, Nat.zero_le h, Nat.zero_le n]

/-- **The terms of a row of the column table are at most `n_0` in number** (row 17 of Table 45.bounds): the listed
leaves of the odd branch at the order `n` and a period `h ≤ 2δ`, plus one, are at most `n_0` at the period `δ`, a
power of two at least `4`. -/
theorem leafN_succ_le_nRep {x : OddInts} {δ : ℕ} (hn : 0 < x.1) (hδ : ∃ k, 2 ≤ k ∧ δ = 2 ^ k)
    (hh : x.2.1 ≤ 2 * δ) : oddLeafN x + 1 ≤ nRep x.1 δ := by
  obtain ⟨k, hk, rfl⟩ := hδ
  set n := x.1
  set h := x.2.1
  have hδ4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have htot : Nat.totient (2 * 2 ^ k) = 2 ^ k := by
    rw [show 2 * 2 ^ k = 2 ^ (k + 1) by ring, Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  have hQ : 1 ≤ (Nat.factorial (nPrime n)) ^ 2 := Nat.one_le_pow _ _ (Nat.factorial_pos _)
  have hnp : 1 ≤ nPrime n := Nat.one_le_pow _ _ hn
  have hnu : 1 ≤ nuNum n := Nat.one_le_pow _ _ hnp
  have hnP : 1 ≤ nP n := Nat.one_le_pow _ _ (Nat.mul_pos hnu hnp)
  have hmat : 1 ≤ nMat n := Nat.mul_pos hnu (Nat.one_le_pow _ _ hnP)
  have hnn : n ≤ nPrime n := by
    unfold nPrime
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  -- the leaves
  have hA := leafA_le n h
  have hH : (h + 1) ^ (n + 2) ≤ 3 ^ (2 ^ k * (n + 2)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((by omega : h + 1 ≤ 2 * 2 ^ k + 1).trans (two_mul_succ_le_three_pow _)) _
  have hA2 : 2 + 2 * oddGensN n h + 2 * h ≤ 2 * 3 ^ ((n + 2) * (2 ^ k + 1)) := by
    calc 2 + 2 * oddGensN n h + 2 * h ≤ 16 * (n + 1) * (h + 1) ^ (n + 2) := hA
      _ ≤ (2 * 3 ^ (n + 2)) * 3 ^ (2 ^ k * (n + 2)) := Nat.mul_le_mul (sixteen_succ_le n) hH
      _ = 2 * 3 ^ ((n + 2) * (2 ^ k + 1)) := by ring
  -- the exponent
  have hE : (n + 2) * (2 ^ k + 1) ≤ 4 * nPrime n * Nat.totient (2 * 2 ^ k) * nMat n ^ 2 := by
    rw [htot]
    have h1 : 1 ≤ nMat n ^ 2 := Nat.one_le_pow _ _ hmat
    have h2 : (n + 2) * (2 ^ k + 1) ≤ 4 * nPrime n * 2 ^ k := by
      rcases Nat.lt_or_ge n 2 with hlt | hge
      · have hn1 : n = 1 := by omega
        rw [hn1, show nPrime 1 = 1 from rfl]
        omega
      · nlinarith
    calc (n + 2) * (2 ^ k + 1) ≤ 4 * nPrime n * 2 ^ k := h2
      _ ≤ 4 * nPrime n * 2 ^ k * nMat n ^ 2 := Nat.le_mul_of_pos_right _ h1
  have h2nu : 2 ≤ 2 ^ nuNum n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ nuNum n := Nat.pow_le_pow_right (by norm_num) hnu
  have hR : 2 + 2 * oddGensN n h + 2 * h ≤ 2 ^ nuNum n * 3 ^ (4 * nPrime n * Nat.totient (2 * 2 ^ k) * nMat n ^ 2) :=
    hA2.trans (Nat.mul_le_mul h2nu (Nat.pow_le_pow_right (by norm_num) hE))
  -- assemble
  have hL : oddLeafN x = (1 + 2 * oddGensN n h + 2 * h) * (Nat.factorial (nPrime n)) ^ 2 := rfl
  have hRep : nRep n (2 ^ k) = (Nat.factorial (nPrime n)) ^ 2 *
      (2 ^ nuNum n * 3 ^ (4 * nPrime n * Nat.totient (2 * 2 ^ k) * nMat n ^ 2)) := by
    unfold nRep
    ring
  rw [hL, hRep]
  nlinarith [Nat.mul_le_mul_left ((Nat.factorial (nPrime n)) ^ 2) hR]

/-! ### Rule (VB1) at the certificate -/

section Conv

/-- The completion of a shape with other queries is the completion of the shape with other queries. -/
theorem fillUniv_withQueries_eq (s : Shape) (q : List (List ℕ × List ℕ × List (List ℕ))) :
    (s.withQueries q).fillUniv = s.fillUniv.withMEQ s.fillUniv.mats s.fillUniv.extra (s.withQueries q).fillUniv.queries :=
  rfl

/-- The shape on which the layout is read, at other queries. -/
theorem layShape_withQueries_eq (s : Shape) (q : List (List ℕ × List ℕ × List (List ℕ))) (g : GPart) :
    layShape (s.withQueries q) g = (layShape s g).withMEQ (layShape s g).mats (layShape s g).extra
      (layShape (s.withQueries q) g).queries := by
  unfold layShape
  split <;> rfl

/-- **Rule (VB1) at the certificate of Theorem 44.4** (Section 41.4): the completion of the cut table on a skeleton
with its tables and the queries of all pairs of words of a depth, with the queries kept at the keys that validity
and the sentence read, meets (VB1) at the printed integers. -/
theorem vb1At_of_cut {c : SheetCode} {w : PrimCert} {s₀ : Shape} {tl : List DSlot}
    {extra : List (List MTok × List MTok)} {g : GPart} {lay : Cols.ColsLayout} {N₀ Sz nT : ℕ}
    {lits : List (List (List NumC))}
    (hT : SkelTables s₀) (hq : ∃ D, s₀.queries = SymPlGH.Decision.Bounded.allQ 2 D)
    (hcut : VB1Cut c w (s₀.extend tl extra) g lay N₀ Sz lits nT)
    (hN₀ : N₀ ≤ matsN0 c w) (hSz : Sz ≤ slotSizeB c w) (hlits : ∀ l ∈ lits, l ∈ litConsts c w)
    (hnT : nT ≤ OddCol.oddLeafN (candInts c w) + 1)
    (hout : OddCol.OuterPrinted w.n (printedPeriod w) g) :
    VB1At c w ((s₀.extend tl extra).trimQ (reqQueryKeys w (s₀.extend tl extra).fillUniv g lay)) g lay
      (dCarried w.n) := by
  set s := s₀.extend tl extra with hs
  set K := reqQueryKeys w s.fillUniv g lay with hK
  have hT' : SkelTables (s.trimQ K) := (hT.extend tl extra).withQueries _
  have hO := outerRows_of_outerPrinted hout
  have hqs : s.queries = s₀.queries := rfl
  have hnsym : s.nsym = 2 := hT.nsym_eq
  have hnrm : ∀ e ∈ s.queries, Prog.nrm s e.1 = e.1 ∧ Prog.nrm s e.2.1 = e.2.1 := by
    obtain ⟨D, hD⟩ := hq
    rw [hqs, hD, ← hnsym]
    exact nrm_allQ s D
  have htq : (s.trimQ K).queries = ((s.qKeys.filter fun k => decide (k ∈ K)).dedup.map fun k => (k.1, k.2, [])) :=
    rfl
  have hKt : reqQueryKeys w (s.trimQ K).fillUniv g lay = K := by
    rw [show s.trimQ K = s.withQueries _ from rfl, fillUniv_withQueries_eq,
      reqQueryKeys_withMEQ _ _ _ _ _ _ rfl]
  have hI : reqIdsAll c w (s.trimQ K) g lay = reqIdsAll c w s g lay := by
    rw [show s.trimQ K = s.withMEQ s.mats s.extra _ from rfl, reqIdsAll_withMEQ]
  have hRK : ∀ L, reqRowKeys (layShape (s.trimQ K) g) lay L = reqRowKeys (layShape s g) lay L := fun L => by
    rw [show s.trimQ K = s.withQueries _ from rfl, layShape_withQueries_eq, reqRowKeys_withMEQ]
  have hSI : (s.trimQ K).sharpItems = s.sharpItems := by
    rw [show s.trimQ K = s.withMEQ s.mats s.extra _ from rfl, sharpItems_withMEQ]
  have hLd : (layShape (s.trimQ K) g).dims = (layShape s g).dims := by
    rw [show s.trimQ K = s.withQueries _ from rfl, layShape_withQueries_eq]
    rfl
  refine
    { queries_bare := ?_
      mems_nil := hcut.mems_nil
      queries_req := ?_
      header := ?_
      mats_len := by
        have hkd : (s.trimQ K).kdim = s.kdim := rfl
        rw [hkd]
        exact hcut.mats_len.trans (by omega)
      mats_entries := fun m hm => ?_
      swaps := hT'.swaps
      remPass := hT'.remPass
      actL := hT'.actL
      actR := hT'.actR
      bmaps := hT'.bmaps
      eblocks := hT'.eblocks
      symGens := hT'.symGens
      symToks := hT'.symToks
      catGens := ?_
      layBasis := hcut.layBasis
      rep_le := hcut.rep_le
      layCups := hcut.layCups
      layLits := hcut.layLits
      layImages := hcut.layImages
      layCols := hcut.layCols
      layRows := ⟨hcut.layRows.1, fun r hr => ⟨(hcut.layRows.2 r hr).1.trans hnT, (hcut.layRows.2 r hr).2⟩⟩
      slots_lt := ⟨hcut.laySlots_lt, hcut.gSlots_lt⟩
      layWords := ?_
      layRowKeys := ?_
      gKeys := hcut.gKeys
      lets := hcut.lets
      basis := hcut.basis
      wraps := hcut.wraps
      rules := hcut.rules
      outer := ⟨hO.1, hcut.outerSlots⟩
      ans := hcut.ans
      presLen := hcut.presLen
      proof := hO.2 }
  · intro e he
    rw [htq] at he
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
    rfl
  · rw [htq, List.map_map]
    refine ⟨?_, fun e he => ?_⟩
    · exact (List.nodup_dedup _).map_on fun a _ b _ h => by
        simpa [Prod.ext_iff] using h
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
      obtain ⟨hk1, hk2⟩ := List.mem_filter.1 (List.mem_dedup.1 hk)
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 hk1
      refine ⟨(hnrm e' he').1, ?_⟩
      rw [hKt]
      exact of_decide_eq_true hk2
  · obtain ⟨rest, hex, hin⟩ := hcut.header
    rw [hI]
    refine ⟨rest, hex, ?_, fun x hx => List.mem_append_left _ (hin.2 x hx)⟩
    rw [List.length_append]
    exact hin.1.trans (Nat.le_add_right _ _)
  · obtain ⟨h1, h2, h3⟩ := hcut.mats_entries m hm
    refine ⟨h1.trans hSz, h2.trans hSz, ?_⟩
    rcases h3 with h3 | h3 | ⟨lit, hl, h3⟩
    · exact Or.inl h3
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr ⟨lit, hlits lit hl, h3⟩)
  · rw [hSI]
    exact hcut.catGens
  · rw [hLd]
    exact hcut.layWords
  · intro r hr
    rw [hRK]
    exact hcut.layRowKeys r hr

end Conv

end SymPlGH.Paper.PrintedRows
