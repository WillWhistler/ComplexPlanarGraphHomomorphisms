module

public import SymPlGH.Paper.Section44ShapesEveryPrinted
public import SymPlGH.Paper.Section44AnyPeriodShapes
public import SymPlGH.Paper.Section44AnyPeriodRegauge

/-!
# Theorem 44.4 in full

`theorem_44_4_full`: the list of the valid shapes within the bounds of rows 13 to 26 of
Table 45.bounds is computed from the code and the candidate data, its members are exactly the
valid shapes within the bounds, and at a code of the sorted odd branch denoting a sheet of finite
type, for every candidate data, some valid shape of the list has, completed, a true sentence.
The candidate data are those of Section 42.1 at any period of the choice: a certificate of
Lemma 45.1(b) that passes the check, at any index `t` and of any size, with its exponents in
normal form and the laws of a choice; the bounds are formed at the order `n` and the index `t` of
the candidate data (`candIntsAny`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Bounded SymPlGH.Decision.Branch SymPlGH.Assembly SymPlGH.Decision.Run
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.RealTest
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Record (CandidateData CandidateDataAny)

/-- **Theorem 44.4 (shapes), in full.** There is a finite list of shapes of certificates
(`printedListAny c w`), computed from the code `c` and the candidate data `w`; it consists of the
valid shapes within the bounds of rows 13 to 26 of Table 45.bounds (Section 41.4, *Within the
bounds*), formed at the order and the period of the candidate data; and at a code of the sorted
odd branch (a nonzero weight at an odd degree) denoting a sheet of finite type, for every
candidate data `w` (Section 42.1: any period of the choice, so any index `t`), some valid shape of
the list for `w` has, completed, a true sentence; each row of its layout has at most
`n₀ = n_rep` terms. Moreover every candidate datum `P` with the printed laws, dephased at any
class, has a re-gauge `P'` (`Regauge`: classes renumbered, core multiplied on rows and columns by
roots of unity of the period, moments multiplied by roots of unity of the period and a constant,
the same order, index, odd period and period) with the printed laws, and a certificate `w` in normal
form describing `P'`, at the order, the index and the period of `P`, for which some shape of the
list has, completed, a true sentence, with the rows of the layout bounded at the order and the
period of `P`. -/
theorem theorem_44_4_full :
    Computable₂ printedListAny ∧
    (∀ c w s g, (s, g) ∈ printedListAny c w ↔
      oddSpecP.valid c (oddSpecP.fill (s, g, w)) = true ∧ PrintedWithinAny c (s, g, w)) ∧
    (∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = .sortedOdd → Denotes c S → S.IsSheet →
      S.FRT → Described c S L → ∀ w, CandidateDataAny c S w → ∃ y ∈ printedListAny c w,
        PrintedWithinAny c (y.1, y.2, w) ∧ oddSpecP.valid c (oddSpecP.fill (y.1, y.2, w)) = true ∧
        (oddSpecP.sent c (oddSpecP.fill (y.1, y.2, w))).Holds (envOf L) ∧
        ∃ lay, y.1.layout Cols.ColsLayout = some lay ∧
          ∀ r ∈ lay.2.2.2.2, r.2.2.length ≤ nRep w.n (printedPeriod w)) ∧
    ∀ (c : SheetCode) (L : List ℝ) {l r : ℕ} {F : PlanarCounting.Statement.ExactFieldPresentation}
      {B : Fin l → Fin r → F.K}, branchOf c = .sortedOdd → Denotes c (.sorted F B) →
      (EdgeProblem.sorted F B).IsSheet → (EdgeProblem.sorted F B).FRT → Described c (.sorted F B) L →
      ∀ P : PrimaryData F B, P.PrintedLaws →
        ∃ P' : PrimaryData F B, P.Regauge P' ∧ P'.PrintedLaws ∧
          ∃ w : PrimCert, CandidateDataAny c (.sorted F B) w ∧ CertMatches w P' ∧
            w.t = P.t ∧ w.n = P.n ∧ w.period = P.D.period ∧ ∃ y ∈ printedListAny c w,
              PrintedWithinAny c (y.1, y.2, w) ∧ oddSpecP.valid c (oddSpecP.fill (y.1, y.2, w)) = true ∧
              (oddSpecP.sent c (oddSpecP.fill (y.1, y.2, w))).Holds (envOf L) ∧
              ∃ lay, y.1.layout Cols.ColsLayout = some lay ∧
                ∀ r ∈ lay.2.2.2.2, r.2.2.length ≤ nRep P.n (OddCol.printedPeriodOf P.t) := by
  refine ⟨printedList_computable_ofAny withinBnd_computableAny, mem_printedListAny, theorem_44_4Any,
    fun c L l r F B hb hd hs hf hL P H => ?_⟩
  obtain ⟨P', hP', hpl, -, -, w, hw, hm, ht, hn, hp⟩ := P.exists_regauge_cert hd hs H
  obtain ⟨y, hy, hW, hv, hs', lay, hlay, hr⟩ := theorem_44_4Any c _ L hb hd hs hf hL w hw
  rw [OddCol.printedPeriod_eq, ht, hn] at hr
  exact ⟨P', hP', hpl, w, hw, hm, ht, hn, hp, y, hy, hW, hv, hs', lay, hlay, hr⟩

end SymPlGH.Paper.PrintedRows
