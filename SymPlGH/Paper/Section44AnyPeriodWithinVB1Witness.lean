module

public import SymPlGH.Paper.Section44WithinVB1Witness
public import SymPlGH.Paper.Section44AnyPeriodCertDims
public import SymPlGH.Paper.Section44AnyPeriodExtendBelow
public import SymPlGH.Paper.Section44AnyPeriodExtendBelowIds
public import SymPlGH.Paper.Section44AnyPeriodExtendVB1
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsVB1
public import SymPlGH.Paper.Section44AnyPeriodWithinVB1Conv

/-!
# A certificate within rule (VB1) at candidate data of any period

The bounds of Table 45.bounds and of rules (VB1) to (VB5) of Section 41.4 for the sorted odd branch are computed from the order `n` and the period `2^t` of the weighted Hadamard matrix of the candidate data (Section 44.1). Here they are formed at the index `t` of the candidate data themselves: the integers `candIntsAny c w` have the tag period `2^(t+1)` of the candidate `w`.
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

set_option maxHeartbeats 1600000 in
/-- **Theorem 44.4 within (VB1), at a candidate** (Section 41.4, *Within the bounds*): at a candidate `w` passing
the check of Lemma 45.1 that supplies the sorted odd branch at the stable length of Step 5, some certificate with
the candidate `w` is within the printed rows 13 to 26 and rule (VB1), is valid, and has, completed, a true sentence
at the described numbers. -/
theorem theorem44ShapesPrinted_complete_vb1_atAny (c : SheetCode) (w : PrimCert) (L : List ℝ)
    (hpc : primaryCertFull c w = true) (hn : 0 < w.n)
    (hsup : OddSupplyAtPW.{1, 0} (candIntsAny c w) (printedPeriodOf w.t) c w L) :
    ∃ x : Shape × GPart × PrimCert, x.2.2 = w ∧ PrintedRowsCert (oddSpecP.fill x) ∧
      WithinVB1Any (dCarried w.n) c x ∧ oddSpecP.valid c (oddSpecP.fill x) = true ∧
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
  have hN₀ : N₀ ≤ matsN0Any c w := hN.trans (oN0P_mono _ _ _ (pairBndPrinted_le_skelBAny c w hia))
  have hV := vb1At_of_cutAny hST hqa hc hN₀ (hSz.trans (max_le_max (pairBndPrinted_le_skelBAny c w hia)
    (oSlotXP_mono _ _ _ (pairBndPrinted_le_skelBAny c w hia)))) (fun l hl => mem_litConsts (hlits l hl)) hnT hout
  -- the certificate with the recorded dimensions of its conjugates
  obtain ⟨hR, hval', hsent', hV'⟩ := certDimsAny hlay hV hc.header (hc.mats_len.trans (by omega)) hc.palette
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

end SymPlGH.Paper.PrintedRows

