module

public import SymPlGH.Paper.Section44WithinVB1Conv
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsVB1

/-!
# From the cut to rule (VB1), at candidate data of any period

The bounds of Table 45.bounds and of rules (VB1) to (VB5) of Section 41.4 for the sorted odd branch are computed from the order `n` and the period `2^t` of the weighted Hadamard matrix of the candidate data (Section 44.1). Here they are formed at the index `t` of the candidate data themselves: the integers `candIntsAny c w` have the tag period `2^(t+1)` of the candidate `w`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal.OddCol

/-! ### The bounds -/

/-- **The skeleton bound at a stable index up to the bound of Step 5 is within `skelBAny`.** -/
theorem pairBndPrinted_le_skelBAny (c : SheetCode) (w : PrimCert) {ia : ℕ}
    (hia : ia ≤ printedIdx w.n (printedPeriod w)) :
    pairBndPrinted w.n (printedPeriod w) (prmW (candIntsAny c w) (printedPeriod w) ia).skel ≤ skelBAny c w :=
  le_foldr_max_map (fun ia => pairBndPrinted w.n (printedPeriod w) (prmW (candIntsAny c w) (printedPeriod w) ia).skel)
    (List.mem_range.2 (Nat.lt_succ_of_le hia))

/-! ### The keys -/

/-! ### The outer letters -/

/-! ### The terms of a row -/

/-! ### Rule (VB1) at the certificate -/

section Conv

/-- **Rule (VB1) at the certificate of Theorem 44.4** (Section 41.4): the completion of the cut table on a skeleton
with its tables and the queries of all pairs of words of a depth, with the queries kept at the keys that validity
and the sentence read, meets (VB1) at the printed integers. -/
theorem vb1At_of_cutAny {c : SheetCode} {w : PrimCert} {s₀ : Shape} {tl : List DSlot}
    {extra : List (List MTok × List MTok)} {g : GPart} {lay : Cols.ColsLayout} {N₀ Sz nT : ℕ}
    {lits : List (List (List NumC))}
    (hT : SkelTables s₀) (hq : ∃ D, s₀.queries = SymPlGH.Decision.Bounded.allQ 2 D)
    (hcut : VB1Cut c w (s₀.extend tl extra) g lay N₀ Sz lits nT)
    (hN₀ : N₀ ≤ matsN0Any c w) (hSz : Sz ≤ slotSizeBAny c w) (hlits : ∀ l ∈ lits, l ∈ litConsts c w)
    (hnT : nT ≤ OddCol.oddLeafN (candIntsAny c w) + 1)
    (hout : OddCol.OuterPrinted w.n (printedPeriod w) g) :
    VB1AtAny c w ((s₀.extend tl extra).trimQ (reqQueryKeys w (s₀.extend tl extra).fillUniv g lay)) g lay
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

