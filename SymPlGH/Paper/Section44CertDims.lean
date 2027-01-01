module

public import SymPlGH.Paper.Section44ExtendVB1
public import SymPlGH.Paper.Section44ExtendSent
public import SymPlGH.Paper.Section44ExtendValidCols
public import SymPlGH.Paper.Section44ExtendValidGP
public import SymPlGH.Paper.Section44ExtendBelow
public import SymPlGH.Paper.Section44ShapeTargets
public import SymPlGH.Paper.Section44WithinVB1Export

/-!
# The certificate of Theorem 44.4 with the recorded dimensions of its conjugates

A certificate of the sorted odd branch with its listed data at some matrices (`ListedAt`), within rule (VB1), and with
the data of the recorded dimensions of its presented conjugates (`WrapDimData`) is extended by the slots of the
recorded dimensions and their identities (`Shape.appendSI`, `dimIds`). The extension is valid, has a true completed
sentence, is within the printed rows with the recorded dimensions of (SH2) and (VB2) (`WrapDimsVB2`), and is within
(VB1) after its queries are kept at the required keys (`certDims`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.RealTest

variable {s : Shape} {g : GPart} {vs : List DSlot} {ids : List (List MTok × List MTok)}

/-- Appending keeps the layout of a shape with further identities. -/
theorem layout_appendSI_ofNe (hx : s.extra ≠ []) :
    (s.appendSI vs ids).layout Cols.ColsLayout = s.layout Cols.ColsLayout := by
  unfold Shape.layout
  rw [header_appendSI_ofNe hx]

/-- The printed rows of the plain calculus do not read the slots or the further identities. -/
theorem printedRowsS_appendSI {n ℓ : ℕ} (h : PrintedRowsS n ℓ s) : PrintedRowsS n ℓ (s.appendSI vs ids) :=
  ⟨h.kdim_le, h.nrem_le, h.remDim_le, h.nsym_le, h.exDim_le, h.cmp_le, h.cmpTerms_le, h.listed_le, h.listedLen_le,
    h.furtherLen_le, h.further_le⟩

/-- The printed rows of the grading part do not read the slots or the further identities. -/
theorem printedRowsG_appendSI {n ℓ : ℕ} (hx : s.extra ≠ []) (h : PrintedRowsG n ℓ s g) :
    PrintedRowsG n ℓ (s.appendSI vs ids) g where
  components_le := h.components_le
  factors_le := h.factors_le
  order_le := h.order_le
  conj_le := h.conj_le
  gradeWord_le := h.gradeWord_le
  rel_le := h.rel_le
  carried_le := h.carried_le
  mem_le lay hl := by
    have hm := h.mem_le lay (by rwa [layout_appendSI_ofNe hx] at hl)
    exact ⟨hm.fix_le, hm.dec_le, hm.gen_le⟩
  ruleTerms_le := h.ruleTerms_le
  ansTerms_le := h.ansTerms_le

/-- The normalization of words reads the exchangeable wires only. -/
theorem nrm_appendSI (u : List ℕ) : Prog.nrm (s.appendSI vs ids) u = Prog.nrm s u := rfl

/-- **The keys of the required queries are unchanged by appended slots and identities** at a shape with further
identities. -/
theorem reqQueryKeys_appendSI {w : PrimCert} {lay : Cols.ColsLayout} (hx : s.extra ≠ []) :
    reqQueryKeys w (s.appendSI vs ids) g lay = reqQueryKeys w s g lay := by
  obtain ⟨e, l, he⟩ := List.exists_cons_of_ne_nil hx
  have h : (s.extra ++ ids).take 1 = s.extra.take 1 := by rw [he]; rfl
  exact reqQueryKeys_withMEQM s (s.mats ++ vs.map DSlot.entry) (s.extra ++ ids) s.queries w g lay h

/-! ### The printed rows read neither the queries nor the membership lists -/

/-- The printed rows on the grading part do not read the memberships of the grading part. -/
theorem PrintedRowsG.withMems {n ℓ : ℕ} {s : Shape} {g : GPart}
    (h : PrintedRowsG n ℓ s g) (l : List MemC) : PrintedRowsG n ℓ s (g.withMems l) where
  components_le := h.components_le
  factors_le := h.factors_le
  order_le := h.order_le
  conj_le := h.conj_le
  gradeWord_le := h.gradeWord_le
  rel_le := h.rel_le
  carried_le := h.carried_le
  mem_le lay hl := ⟨(h.mem_le lay hl).fix_le, (h.mem_le lay hl).dec_le, (h.mem_le lay hl).gen_le⟩
  ruleTerms_le := h.ruleTerms_le
  ansTerms_le := h.ansTerms_le

/-- **The printed rows do not read the queries** of the shape. -/
theorem printedRows13to26_withQueries {n ℓ : ℕ} {s : Shape} {lay : Cols.ColsLayout} {g : GPart}
    (q : List (List ℕ × List ℕ × List (List ℕ))) :
    PrintedRows13to26 n ℓ (s.withQueries q) lay g ↔ PrintedRows13to26 n ℓ s lay g := by
  constructor <;> intro h <;> exact ⟨h.kdim_le, h.components_le, h.nrem_le, h.remDim_le, h.nsym_le, h.exDim_le,
    h.cmp_le, h.cmpTerms_le, h.reps_le, h.factors_le, h.order_le, h.conj_le, h.gradeWord_le, h.rel_le, h.carried_le,
    ⟨h.mem_le.fix_le, h.mem_le.dec_le, h.mem_le.gen_le⟩, h.listed_le, h.listedLen_le, h.furtherLen_le, h.further_le,
    h.wrapDims, h.ruleTerms_le, h.ansTerms_le⟩

/-- **The printed rows do not read the membership lists** of the grading part. -/
theorem printedRows13to26_withMems {n ℓ : ℕ} {s : Shape} {lay : Cols.ColsLayout} {g : GPart} (l : List MemC) :
    PrintedRows13to26 n ℓ s lay (g.withMems l) ↔ PrintedRows13to26 n ℓ s lay g := by
  constructor <;> intro h <;> exact ⟨h.kdim_le, h.components_le, h.nrem_le, h.remDim_le, h.nsym_le, h.exDim_le,
    h.cmp_le, h.cmpTerms_le, h.reps_le, h.factors_le, h.order_le, h.conj_le, h.gradeWord_le, h.rel_le, h.carried_le,
    ⟨h.mem_le.fix_le, h.mem_le.dec_le, h.mem_le.gen_le⟩, h.listed_le, h.listedLen_le, h.furtherLen_le, h.further_le,
    h.wrapDims, h.ruleTerms_le, h.ansTerms_le⟩

/-- **The printed rows of a completed certificate are those of the certificate.** -/
theorem printedRows13to26_fill {n ℓ : ℕ} {s : Shape} {lay : Cols.ColsLayout} {g : GPart} :
    PrintedRows13to26 n ℓ s.fillUniv lay (fillReq s.fillUniv g) ↔ PrintedRows13to26 n ℓ s lay g := by
  unfold Shape.fillUniv fillReq
  rw [printedRows13to26_withMems, printedRows13to26_withQueries]

/-- **A certificate is within the printed rows exactly when its completion is.** -/
theorem printedRowsCert_fill (x : Shape × GPart × PrimCert) :
    PrintedRowsCert (oddSpecP.fill x) ↔ PrintedRowsCert x := by
  unfold PrintedRowsCert
  exact exists_congr fun lay => and_congr Iff.rfl printedRows13to26_fill

/-- **A certificate is within the printed rows exactly when it is with other queries.** -/
theorem printedRowsCert_withQueries (s : Shape) (g : GPart) (w : PrimCert)
    (q : List (List ℕ × List ℕ × List (List ℕ))) :
    PrintedRowsCert (s.withQueries q, g, w) ↔ PrintedRowsCert (s, g, w) := by
  unfold PrintedRowsCert
  exact exists_congr fun lay => and_congr Iff.rfl (printedRows13to26_withQueries q)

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
theorem certDims {c : SheetCode} {w : PrimCert} {lay : Cols.ColsLayout} {t : ℕ} {L : List ℝ} {A : ℕ → FM}
    (hlay : s.fillUniv.layout Cols.ColsLayout = some lay)
    (hV : VB1At c w (s.trimQ (reqQueryKeys w s.fillUniv g lay)) g lay (dCarried w.n))
    (hrest : ∃ rest, s.extra = headerPair (Encodable.encode lay) :: rest ∧
      ListIn (reqIdsAll c w s g lay) (reqIdsAll c w s g lay).length rest)
    (hm0 : s.mats.length ≤ matsN0 c w + s.kdim + 2 * s.kdim * g.outer.length + gSlotCount g)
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
    VB1At c w ((s.appendSI vs (dimIds s g vs)).trimQ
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
  have hBq := slotsBelow_fill_of hlayq hV ⟨rest, hex, fun e he => by
      rw [show reqIdsAll c w tq g lay = reqIdsAll c w s g lay from reqIdsAll_withMEQ s s.extra _ c w g lay]
      exact hin.2 e he⟩
    (tokSlots_reqIdsAll hlayq hV hpal (fun h => absurd h hbrg))
    (tokSlots_reqTable hlayq hV)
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
    refine vb1At_appendSI hV ⟨rest, hex, ?_⟩ hm0 (hW.1.le) (fun v hv => ?_) ?_ ?_ (fun e _ => rfl)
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
