module

public import SymPlGH.Paper.Section44ShapesEveryCandidate
public import SymPlGH.Paper.Section44ShapesPrintedComplete
public import SymPlGH.Paper.Section44WithinBoundsList

/-!
# Theorem 44.4 with the printed rows, at every candidate

Theorem 44.4 (shapes) is stated for candidate data that are fixed but arbitrary (Section 44.1). At a code of the
sorted odd branch denoting a sheet of finite type, every candidate data `w` (`CandidateData`) supplies the branch at
the stable length of Step 5 (`sortedOdd_supplyCandW_at`), and at the candidate `w` itself some certificate is within
the printed rows 13 to 26 and rule (VB1), valid, and has a true completed sentence
(`theorem44ShapesPrinted_complete_vb1_at`); every grading part meets rule (VB5), so the shape with its grading part
lies in the list of the valid shapes within the bounds for `w` (`printedList`).

* `theorem44ShapesPrinted_complete_at`: **Theorem 44.4 with the printed rows, at every candidate data.**
* `theorem_44_4`: **Theorem 44.4 (shapes), at every candidate data**: some shape of the list for `w` has, completed,
  a true sentence.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Bounded SymPlGH.Decision.Branch SymPlGH.Assembly SymPlGH.Decision.Run
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.RealTest
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Record (CandidateData)

/-- **Theorem 44.4 with the printed rows, at every candidate** (Section 44.1: the candidate data are fixed but
arbitrary): at a code of the sorted odd branch denoting a sheet of finite type, for every candidate data `w`, some
shape with its grading part, with the candidate `w`, is within the printed rows 13 to 26, valid, and has, completed,
a true sentence at the described numbers. -/
theorem theorem44ShapesPrinted_complete_at :
    ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = .sortedOdd →
      Denotes c S → S.IsSheet → S.FRT → Described c S L → ∀ w, CandidateData c S w →
      ∃ (s : Shape) (g : GPart), PrintedRowsCert (oddSpecP.fill (s, g, w)) ∧
        oddSpecP.valid c (oddSpecP.fill (s, g, w)) = true ∧
        (oddSpecP.sent c (oddSpecP.fill (s, g, w))).Holds (envOf L) := by
  intro c S L hb hd hS hf hL w hw
  obtain ⟨-, hw1, -⟩ := hw.mem
  obtain ⟨-, hn, hsup⟩ := SymPlGH.Evaluation.Odd.Record.sortedOdd_supplyCandW_at c S L hb hd hS hf hL hw
  obtain ⟨⟨s, g, w'⟩, hw', hR, -, hv, hs⟩ := theorem44ShapesPrinted_complete_vb1_at c w L hw1 hn hsup
  obtain rfl : w' = w := hw'
  exact ⟨s, g, hR, hv, hs⟩

/-- **The rows of the layout have at most `n₀` terms** (Table 45.bounds, Step 3: `n₀ = n_rep`): at a certificate
with `1 ≤ t = ν₂(N)` and `0 < n`, one more than the number of the leaves of the table is at most `n_rep`. -/
theorem oddLeafN_succ_le_nRep {c : SheetCode} {w : PrimCert} (ht : 1 ≤ w.t) (hwt : w.t = nuN c) (hn : 0 < w.n) :
    OddCol.oddLeafN (candInts c w) + 1 ≤ nRep w.n (printedPeriod w) := by
  refine leafN_succ_le_nRep (x := candInts c w) (δ := printedPeriod w) hn ?_ ?_
  · rw [OddCol.printedPeriod_eq]
    by_cases h1 : w.t = 1
    · refine ⟨2, le_rfl, ?_⟩
      unfold OddCol.printedPeriodOf
      rw [h1]
      rfl
    · refine ⟨w.t, by omega, ?_⟩
      unfold OddCol.printedPeriodOf
      split_ifs with h
      · exact absurd ((OddCol.two_pow_eq_two_iff w.t).1 h) h1
      · rfl
  · show 2 ^ (nuN c + 1) ≤ 2 * printedPeriod w
    rw [← hwt, OddCol.printedPeriod_eq]
    by_cases h1 : w.t = 1
    · unfold OddCol.printedPeriodOf
      rw [h1]
      norm_num
    · exact (OddCol.period_eq_two_mul h1).le

/-- **The rows of a shape within the bounds have at most `n₀ = n_rep` terms** at a certificate with
`1 ≤ t = ν₂(N)` and `0 < n`. -/
theorem rowTerms_le_nRep {c : SheetCode} {s : Shape} {g : GPart} {w : PrimCert} (hW : PrintedWithin c (s, g, w))
    (ht : 1 ≤ w.t) (hwt : w.t = nuN c) (hn : 0 < w.n) {lay : Cols.ColsLayout}
    (hl : s.layout Cols.ColsLayout = some lay) : ∀ r ∈ lay.2.2.2.2, r.2.2.length ≤ nRep w.n (printedPeriod w) := by
  obtain ⟨lay', hl', hV⟩ := hW.2.1
  obtain rfl : lay' = lay := Option.some.inj (hl'.symm.trans hl)
  exact fun r hr => ((hV.layRows.2 r hr).1).trans (oddLeafN_succ_le_nRep ht hwt hn)

/-- **Theorem 44.4 (shapes), at every candidate data** (Section 44.1: the candidate data are fixed but arbitrary):
at a code of the sorted odd branch denoting a sheet of finite type, for every candidate data `w`, some shape of the
list of the valid shapes within the bounds for `w` (rows 13 to 26 of Table 45.bounds, (VB1) to (VB5) of Section
41.4) has, completed, a true sentence at the described numbers; each row of its layout has at most `n₀ = n_rep`
terms. -/
theorem theorem_44_4_core :
    ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = .sortedOdd → Denotes c S → S.IsSheet →
      S.FRT → Described c S L → ∀ w, CandidateData c S w → ∃ y ∈ printedList c w,
        PrintedWithin c (y.1, y.2, w) ∧ oddSpecP.valid c (oddSpecP.fill (y.1, y.2, w)) = true ∧
        (oddSpecP.sent c (oddSpecP.fill (y.1, y.2, w))).Holds (envOf L) ∧
        ∃ lay, y.1.layout Cols.ColsLayout = some lay ∧
          ∀ r ∈ lay.2.2.2.2, r.2.2.length ≤ nRep w.n (printedPeriod w) := by
  intro c S L hb hd hS hf hL w hw
  obtain ⟨-, hw1, hwt, -⟩ := hw.mem
  obtain ⟨-, hn, hsup⟩ := SymPlGH.Evaluation.Odd.Record.sortedOdd_supplyCandW_at c S L hb hd hS hf hL hw
  obtain ⟨⟨s, g, w'⟩, hx, hR, hW, hv, hs⟩ := theorem44ShapesPrinted_complete_vb1_at c w L hw1 hn hsup
  obtain rfl : w' = w := hx
  have hP : PrintedWithin c (s, g, w') := ⟨(printedRowsCert_fill _).1 hR, hW, reductionsVB5 _⟩
  have ht : 1 ≤ w'.t := by
    simp only [primaryCertFull, primaryCert, Bool.and_eq_true] at hw1
    exact ((twoPowB_iff w').1 hw1.1.2).1
  obtain ⟨lay, hl, -⟩ := hP.2.1
  exact ⟨(s, g), (mem_printedList c w' s g).2 ⟨hv, hP⟩, hP, hv, hs, lay, hl, rowTerms_le_nRep hP ht hwt hn hl⟩

end SymPlGH.Paper.PrintedRows
