module

public import SymPlGH.Paper.Section44WithinVB1Conv
public import SymPlGH.Paper.Section44WithinVB1Export
public import SymPlGH.Paper.Section44CertDims
public import SymPlGH.Paper.Section44CandSupplyW
public import SymPlGH.Paper.Section44ShapeSum

/-!
# Theorem 44.4: rule (VB1) at the certificate of the printed path

The certificate of Theorem 44.4, with the slots and identities of the recorded dimensions of its conjugates appended
(`certDims`) and the queries kept at the keys that validity and the sentence read, meets rule (VB1) of Section 41.4
(`WithinVB1`), is within the printed rows, and stays valid with a true sentence.

* `theorem44ShapesPrinted_complete_vb1_at`: at a candidate supplying the branch at the stable length of Step 5, some
  certificate with that candidate is within the printed rows and (VB1), valid, and has a true sentence.
* `theorem44ShapesPrinted_complete_vb1`: the same at a code of the sorted odd branch denoting a sheet of finite type.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Compile.Bal.OddCol SymPlGH.Decision.Bounded SymPlGH.Decision.Run
open SymPlGH.Decision.Branch SymPlGH.Assembly SymPlGH.Decision.RealTest
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Loops.Cut (paperLengthsP)

/-! ### (VB1) at the certificate -/

/-- The literal constants of the palette of the cyclic datum are literal constants of the code. -/
theorem mem_litConsts {c : SheetCode} {w : PrimCert} {l : List (List NumC)}
    (h : ∃ cc, cycOf c w = some cc ∧ l ∈ (OddPal.oddPal cc).map fun p => p.2.2) : l ∈ litConsts c w := by
  obtain ⟨cc, hcc, hl⟩ := h
  unfold litConsts
  rw [hcc]
  exact hl

set_option maxHeartbeats 1600000 in
/-- **Theorem 44.4 within (VB1), at a candidate** (Section 41.4, *Within the bounds*): at a candidate `w` passing
the check of Lemma 45.1 that supplies the sorted odd branch at the stable length of Step 5, some certificate with
the candidate `w` is within the printed rows 13 to 26 and rule (VB1), is valid, and has, completed, a true sentence
at the described numbers. -/
theorem theorem44ShapesPrinted_complete_vb1_at (c : SheetCode) (w : PrimCert) (L : List ℝ)
    (hpc : primaryCertFull c w = true) (hn : 0 < w.n)
    (hsup : OddSupplyAtPW.{1, 0} (oddIntsCand paperLengthsP w.n c) (printedPeriodOf w.t) c w L) :
    ∃ x : Shape × GPart × PrimCert, x.2.2 = w ∧ PrintedRowsCert (oddSpecP.fill x) ∧
      WithinVB1 (dCarried w.n) c x ∧ oddSpecP.valid c (oddSpecP.fill x) = true ∧
      (oddSpecP.sent c (oddSpecP.fill x)).Holds (envOf L) := by
  obtain ⟨C, _, _, _, _, _, _, d, rows, fin, Od, sums, Q, ι, _, o, _, hs, hsep, K, _, _, _, F, G, g, hΓ, hk0, hk,
    hι, -, hchain, hbr⟩ := hsup
  obtain ⟨prm, hsk⟩ := hbr fun κ p => exists_chain_remObjO (detectorPairSetup Od.R rows fin Q (hs κ)) id
    (detector_hasOrthSums sums) (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) p
  obtain ⟨s, -, -, -, hv, -, ⟨⟨⟨lay, hlay, hrep⟩, hG, hout⟩, hcut⟩, hPR, s₀, tl, extra, rfl, hST, -, -, hqa, -, A, hL,
    vs, hWD, hvs⟩ :=
    oddShapeSumPrinted d rows fin Od sums Q o hs hsep F G _ _ prm _ _ _ _ (tOf c w) L hn hΓ hk0 hk hι hchain
      fun _ => hsk
  obtain ⟨lay', ia, N₀, Sz, nT, lits, hlay', hia, hc, hN, hSz, hlits, hnT⟩ := hcut
  set s := s₀.extend tl extra with hs_def
  obtain rfl : lay = lay' := Option.some.inj (hlay.symm.trans hlay')
  simp only [Bool.and_eq_true] at hv
  -- validity at the completion of `s`
  have hval : gValid (oddRV oddMoreW) c (s.fillUniv, fillReq s.fillUniv g, w) = true := by
    simp only [gValid, hpc, cycOf_complete c w, hv.1.1, hv.1.2, hv.2, Bool.and_self]
  -- the queries of `s` have normalized keys
  have hnrm : ∀ e ∈ s.queries, Prog.nrm s e.1 = e.1 ∧ Prog.nrm s e.2.1 = e.2.1 := by
    obtain ⟨D, hD⟩ := hqa
    have hqs : s.queries = s₀.queries := rfl
    have hnsym : s.nsym = 2 := hST.nsym_eq
    rw [hqs, hD, ← hnsym]
    exact nrm_allQ s D
  -- rule (VB1) at `s` with the queries kept at the required keys
  have hN₀ : N₀ ≤ matsN0 c w := hN.trans (oN0P_mono _ _ _ (pairBndPrinted_le_skelB c w hia))
  have hV := vb1At_of_cut hST hqa hc hN₀ (hSz.trans (max_le_max (pairBndPrinted_le_skelB c w hia)
    (oSlotXP_mono _ _ _ (pairBndPrinted_le_skelB c w hia)))) (fun l hl => mem_litConsts (hlits l hl)) hnT hout
  -- the certificate with the recorded dimensions of its conjugates
  obtain ⟨hR, hval', hsent', hV'⟩ := certDims hlay hV hc.header (hc.mats_len.trans (by omega)) hc.palette
    hc.brg_ne hval hPR hG hrep hL hWD hvs
  set s' := s.appendSI vs (dimIds s g vs) with hs'_def
  have hx : s.extra ≠ [] := by
    obtain ⟨rest, hex, -⟩ := hc.header
    rw [hex]; exact List.cons_ne_nil _ _
  have hl' : s'.fillUniv.layout Cols.ColsLayout = some lay := by
    rw [fillUniv_appendSI, layout_appendSI_ofNe (by exact hx)]; exact hlay
  have hnrm' : ∀ e ∈ s'.queries, Prog.nrm s' e.1 = e.1 ∧ Prog.nrm s' e.2.1 = e.2.1 := hnrm
  have hlt : (s'.trimQ (reqQueryKeys w s'.fillUniv g lay)).layout Cols.ColsLayout = some lay := by
    rw [← hl']
    unfold Shape.trimQ
    rw [Shape.fillUniv_eq_qKeys, Shape.withQueries_eq_withMEQ, Shape.withQueries_eq_withMEQ,
      layout_withMEQ_take s' s'.mats s'.extra _ rfl, layout_withMEQ_take s' s'.mats s'.extra _ rfl]
  refine ⟨(s'.trimQ (reqQueryKeys w s'.fillUniv g lay), g, w), rfl, ?_, ⟨lay, hlt, hV'⟩, ?_, ?_⟩
  · exact (printedRowsCert_fill _).2 ((printedRowsCert_withQueries s' g w _).2 ((printedRowsCert_fill (s', g, w)).1 hR))
  · exact s'.gValid_trimQ hnrm' (reqQueries_sub_reqQueryKeys hl') hval'
  · refine zetaWrap_complete _ _ L fun Lz h1 h2 => ?_
    exact (s'.compileVT_oddTests_trimQ hnrm' (readKeys_sub_reqQueryKeys c hl') _).2 (hsent' _ ⟨Lz, h1, h2, rfl⟩)

/-- **Theorem 44.4 within (VB1)**: at every code of the sorted odd branch denoting a sheet of finite type, some
certificate is within the printed rows 13 to 26 and rule (VB1), is valid, and has, completed, a true sentence at the
described numbers. -/
theorem theorem44ShapesPrinted_complete_vb1 :
    ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = .sortedOdd →
      Denotes c S → S.IsSheet → S.FRT → Described c S L →
      ∃ x : Shape × GPart × PrimCert, PrintedRowsCert (oddSpecP.fill x) ∧ WithinVB1 (dCarried x.2.2.n) c x ∧
        oddSpecP.valid c (oddSpecP.fill x) = true ∧ (oddSpecP.sent c (oddSpecP.fill x)).Holds (envOf L) := by
  intro c S L hb hd hS hf hL
  obtain ⟨w, -, hw1, -, hn, hsup⟩ :=
    SymPlGH.Evaluation.Odd.Record.sortedOdd_supplyCandW c S L hb hd hS hf hL
  obtain ⟨x, rfl, hR, hW, hv, hs⟩ := theorem44ShapesPrinted_complete_vb1_at c w L hw1 hn hsup
  exact ⟨x, hR, hW, hv, hs⟩

end SymPlGH.Paper.PrintedRows
