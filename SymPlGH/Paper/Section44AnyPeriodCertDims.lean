module

public import SymPlGH.Paper.Section44CertDims
public import SymPlGH.Paper.Section44AnyPeriodExtendBelow
public import SymPlGH.Paper.Section44AnyPeriodExtendBelowIds
public import SymPlGH.Paper.Section44AnyPeriodExtendVB1
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsVB1
public import SymPlGH.Paper.Section44AnyPeriodWithinVB1Conv

/-!
# The recorded dimensions of a certificate, at candidate data of any period

The bounds of Table 45.bounds and of rules (VB1) to (VB5) of Section 41.4 for the sorted odd branch are computed from the order `n` and the period `2^t` of the weighted Hadamard matrix of the candidate data (Section 44.1). Here they are formed at the index `t` of the candidate data themselves: the integers `candIntsAny c w` have the tag period `2^(t+1)` of the candidate `w`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.RealTest

variable {s : Shape} {g : GPart} {vs : List DSlot} {ids : List (List MTok × List MTok)}

/-! ### The printed rows read neither the queries nor the membership lists -/

/-! ### The certificate with the recorded dimensions -/

set_option maxHeartbeats 1600000 in
/-- **The certificate with the recorded dimensions of its conjugates** (Theorem 44.4; Section 41.4, (SH2), (VB1),
(VB2)): a certificate `s` with the grading part `g` whose queries are kept at the required keys is within (VB1),
whose further identities after the header are required ones, with the matrices before the slots of the grading part
within the bound of (VB1), with the palettes among its slots and with bridges; which is valid, within the printed
rows of its plain calculus and of its grading part, and has its listed data at matrices `A` with the data `vs` of the
recorded dimensions of its conjugates. Then the certificate with these slots and their identities appended is
valid, has a true completed sentence wherever the certificate has its literals, is within the printed rows, and,
with its queries kept at the required keys, within (VB1). -/
theorem certDimsAny {c : SheetCode} {w : PrimCert} {lay : Cols.ColsLayout} {t : ℕ} {L : List ℝ} {A : ℕ → FM}
    (hlay : s.fillUniv.layout Cols.ColsLayout = some lay)
    (hV : VB1AtAny c w (s.trimQ (reqQueryKeys w s.fillUniv g lay)) g lay (dCarried w.n))
    (hrest : ∃ rest, s.extra = headerPair (Encodable.encode lay) :: rest ∧
      ListIn (reqIdsAll c w s g lay) (reqIdsAll c w s g lay).length rest)
    (hm0 : s.mats.length ≤ matsN0Any c w + s.kdim + 2 * s.kdim * g.outer.length + gSlotCount g)
    (hpal : (OddPal.oddGensC ((cycOf c w).getD default)).length +
      2 * 2 ^ (((cycOf c w).getD default).1 + 1) ≤ s.mats.length)
    (hbrg : g.brg ≠ [])
    (hval : gValid (oddRV oddMoreW) c (s.fillUniv, fillReq s.fillUniv g, w) = true)
    (hPR : PrintedRowsS w.n (printedPeriod w) s.fillUniv) (hG : PrintedRowsG w.n (printedPeriod w) s.fillUniv g)
    (hrep : lay.2.1.tail.length ≤ nRep w.n (printedPeriod w))
    (hL : ListedAt s.fillUniv A (oddTests c w s.fillUniv (fillReq s.fillUniv g)) (fillReq s.fillUniv g)
      (ZetaEnv t L))
    (hW : WrapDimData s.fillUniv A (fillReq s.fillUniv g) vs)
    (hvs : ∀ v ∈ vs, v.2.1 ≤ v.1 ∧ ∃ m ∈ s.mats, v.1 ≤ m.2.1) :
    (∃ lay', (s.appendSI vs (dimIds s g vs)).fillUniv.layout Cols.ColsLayout = some lay' ∧
      PrintedRows13to26 w.n (printedPeriod w) (s.appendSI vs (dimIds s g vs)).fillUniv lay'
        (fillReq (s.appendSI vs (dimIds s g vs)).fillUniv g)) ∧
    gValid (oddRV oddMoreW) c ((s.appendSI vs (dimIds s g vs)).fillUniv,
      fillReq (s.appendSI vs (dimIds s g vs)).fillUniv g, w) = true ∧
    (∀ L', ZetaEnv t L L' → ((s.appendSI vs (dimIds s g vs)).fillUniv.compileVT
      (oddTests c w (s.appendSI vs (dimIds s g vs)).fillUniv (fillReq (s.appendSI vs (dimIds s g vs)).fillUniv g))
      (fillReq (s.appendSI vs (dimIds s g vs)).fillUniv g)).Holds (envOf L')) ∧
    VB1AtAny c w ((s.appendSI vs (dimIds s g vs)).trimQ
      (reqQueryKeys w (s.appendSI vs (dimIds s g vs)).fillUniv g lay)) g lay (dCarried w.n) := by
  set ids := dimIds s g vs with hids
  set S := s.fillUniv with hS
  set K := reqQueryKeys w S g lay with hK
  set tq := s.trimQ K with htq
  obtain ⟨rest, hex, hin⟩ := hrest
  have hx : s.extra ≠ [] := by rw [hex]; exact List.cons_ne_nil _ _
  have hxS : S.extra ≠ [] := hx
  -- the layout of the trimmed certificate
  have hlayq : tq.layout Cols.ColsLayout = some lay := hlay
  -- the slots read by the completion
  have hpos : 0 < s.mats.length := by
    have : 0 < 2 * 2 ^ (((cycOf c w).getD default).1 + 1) := by positivity
    omega
  have hBq := slotsBelow_fill_ofAny hlayq hV ⟨rest, hex, fun e he => by
      rw [show reqIdsAll c w tq g lay = reqIdsAll c w s g lay from reqIdsAll_withMEQ s s.extra _ c w g lay]
      exact hin.2 e he⟩
    (tokSlots_reqIdsAllAny hlayq hV hpal (fun h => absurd h hbrg))
    (tokSlots_reqTableAny hlayq hV)
  have hB : SlotsBelow S (fillReq S g) S.mats.length :=
    ⟨hBq.swaps, hBq.remPass, hBq.actL, hBq.actR, hBq.bmaps, hBq.eblocks, hBq.symGens, hBq.catGens, hBq.lay,
      hBq.gslots, hBq.extra, hBq.mems⟩
  simp only [gValid, Bool.and_eq_true] at hval
  obtain ⟨⟨⟨⟨hpc, hcyc⟩, hrv⟩, hgp⟩, hpl⟩ := hval
  have hfS : (s.appendSI vs ids).fillUniv = S.appendSI vs ids := fillUniv_appendSI
  have hfr : fillReq (S.appendSI vs ids) g = fillReq S g := by
    rw [fillReq_appendSI (s := S) (g := g) (by exact ⟨hB.swaps, hB.remPass, hB.actL, hB.actR, hB.bmaps, hB.eblocks,
      hB.symGens, hB.catGens, hB.lay, hB.gslots, hB.extra, fun m hm => by rw [hV.mems_nil] at hm; simp at hm⟩) hxS]
  -- the recorded dimensions
  have hidsS : dimIds S (fillReq S g) vs = ids := rfl
  have hWDs : WrapDimData s A g vs := hW
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the printed rows
    refine ⟨lay, by rw [hfS, layout_appendSI_ofNe hxS]; exact hlay, ?_⟩
    rw [hfS, hfr]
    refine printedRows_of_split (printedRowsS_appendSI hPR) ?_ ?_ (by rw [layout_appendSI_ofNe hxS]; exact hlay) hrep
    · exact printedRowsG_appendSI hxS (PrintedRowsG.withMems hG _)
    · exact wrapDimsVB2_of_data hW fun e he => he
  · -- validity
    rw [hfS, hfr]
    simp only [gValid, Bool.and_eq_true]
    exact ⟨⟨⟨⟨hpc, hcyc⟩, oddRV_appendSI hB hrv⟩, gpOK_appendSI hB hgp⟩, plainGensListed_appendSI hB hpl⟩
  · -- the sentence
    intro L' hL'
    rw [hfS, hfr, oddTests_appendSI hrv]
    obtain ⟨hb, hl, he, ha, hsym, ⟨M, Dt, hD, hc, hr⟩, htab⟩ := hL
    refine compileVT_appendSI hB (fun h hh => ?_) (fun h hh => ?_) _ (testsBelow_oddTests hB hrv) hb (hl L' hL') he ha
      hsym M hD hc hr htab (dimIds_hold_appendSI (s := S) (g := fillReq S g) hW fun i _ k hk =>
        tokSlots_fPT_lt hB hpos (wrapLets (fillReq S g) ((fillReq S g).wraps.getD i default)) k hk)
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hh
      have := (hW.2 i (hW.1 ▸ hi)).2.1
      rwa [List.getD_eq_getElem _ _ hi] at this
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hh
      have := (hW.2 i (hW.1 ▸ hi)).1
      rwa [List.getD_eq_getElem _ _ hi] at this
  · -- rule (VB1)
    have hKe : reqQueryKeys w (s.appendSI vs ids).fillUniv g lay = K := by
      rw [hfS]; exact reqQueryKeys_appendSI hxS
    rw [hKe]
    have hcomm : (s.appendSI vs ids).trimQ K = tq.appendSI vs ids := rfl
    rw [hcomm]
    refine vb1At_appendSIAny hV ⟨rest, hex, ?_⟩ hm0 (hW.1.le) (fun v hv => ?_) ?_ ?_ (fun e _ => rfl)
    · rw [show reqIdsAll c w tq g lay = reqIdsAll c w s g lay from reqIdsAll_withMEQ s s.extra _ c w g lay]; exact hin
    · obtain ⟨hv1, m, hm, hm2⟩ := hvs v hv
      have hent := hV.mats_entries m hm
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
      have hlit := (hW.2 i (hW.1 ▸ hi)).1
      rw [List.getD_eq_getElem _ _ hi] at hlit
      exact ⟨hm2.trans hent.2.1, hv1.trans (hm2.trans hent.2.1), hlit⟩
    · refine ⟨le_of_eq ?_, fun e he => ?_⟩
      · simp only [hids, dimIdsAll, dimIds, wrapDimIds, List.length_flatMap, List.length_cons, List.length_nil]
      · have hv' : vs.length = g.wraps.length := hW.1
        unfold dimIdsAll
        rw [fillUniv_appendSI]
        obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
        refine List.mem_flatMap.2 ⟨i, hi, ?_⟩
        rw [wrapDimIds_appendSI (s := tq.fillUniv) (g := g) (ids := ids) hv' (hv' ▸ List.mem_range.1 hi)]
        exact he
    · show reqQueryKeys w (tq.appendSI vs ids).fillUniv g lay = reqQueryKeys w tq.fillUniv g lay
      rw [fillUniv_appendSI]; exact reqQueryKeys_appendSI (by exact hx)

end SymPlGH.Paper.PrintedRows

