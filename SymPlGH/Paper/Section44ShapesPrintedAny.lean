module

public import SymPlGH.Paper.Section44PrintedAnyNormal
public import SymPlGH.Paper.Section44ShapesFull

/-!
# Theorem 44.4 at every candidate datum, in any encoding

Theorem 44.4 (shapes): there is a finite list of shapes of certificates, computed from a code of a bipartite twinned
Hadamard matrix with candidate data whose weighted Hadamard matrix has a nonzero weight at an odd degree, such that,
if the matrix has finite type, some valid shape of the list has, completed, a true sentence; the list consists of the
valid shapes within the bounds of rows 13 to 26 of Table 45.bounds (Section 41.4, *Within the bounds*).

`printedListPrinted c w` is this list at the code `c` and any numbers `w` describing candidate data: the candidate
data are re-gauged to the classes of the colours `0` and their exponents reduced below `2^t` (`regCert c w`, a
computation on naturals), and the list is the list of the valid shapes within the bounds for the re-gauged data,
formed at their order and index, which are those of the given candidate data. `theorem_44_4_printed_any` states
Theorem 44.4 at every candidate datum with the printed laws (Section 42.1), in any numbering of the classes and with
any exponents.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Bounded SymPlGH.Decision.Branch SymPlGH.Assembly SymPlGH.Decision.Run
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.RealTest
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Record (CandidateDataAny)

/-- **The list of Theorem 44.4 at a code and any numbers describing candidate data**: the valid shapes within the
bounds for the candidate data re-gauged to the classes of the colours `0`. -/
def printedListPrinted (c : SheetCode) (w : PrimCert) : List (Shape × GPart) := printedListAny c (regCert c w)

/-- **Theorem 44.4 (shapes), as printed.** The list `printedListPrinted c w` of shapes of certificates is computed
from the code `c` and the numbers `w` of the candidate data; it consists of the valid shapes within the bounds of
rows 13 to 26 of Table 45.bounds (Section 41.4, *Within the bounds*) for the candidate data, re-gauged to the classes
of the colours `0`; and at a code of the sorted odd branch (a nonzero weight at an odd degree) denoting a sheet of
finite type, for every candidate datum `P` with the printed laws (Section 42.1) and any numbers `w` describing it
(any numbering of the classes, any exponents), the re-gauged data `regCert c w` are candidate data describing a
re-gauge of `P` at the order, the index and the period of `P`, and some valid shape of the list has, completed, a
true sentence, each row of its layout having at most `n₀ = n_rep` terms at the order and the period of `P`. The list
is unchanged when the exponents are reduced below `2^t` (`normEnc`), and every candidate datum is described by numbers
(`encodeOf`). -/
theorem theorem_44_4_printed_any :
    Computable₂ printedListPrinted ∧
    (∀ c w s g, (s, g) ∈ printedListPrinted c w ↔
      oddSpecP.valid c (oddSpecP.fill (s, g, regCert c w)) = true ∧ PrintedWithinAny c (s, g, regCert c w)) ∧
    (∀ c w, printedListPrinted c (normEnc w) = printedListPrinted c w) ∧
    (∀ {l r : ℕ} {F : PlanarCounting.Statement.ExactFieldPresentation} {B : Fin l → Fin r → F.K}
      (P : PrimaryData F B), Encodes (encodeOf P) P) ∧
    ∀ (c : SheetCode) (L : List ℝ) {l r : ℕ} {F : PlanarCounting.Statement.ExactFieldPresentation}
      {B : Fin l → Fin r → F.K}, branchOf c = .sortedOdd → Denotes c (.sorted F B) →
      (EdgeProblem.sorted F B).IsSheet → (EdgeProblem.sorted F B).FRT → Described c (.sorted F B) L →
      ∀ P : PrimaryData F B, P.PrintedLaws → ∀ w : PrimCert, Encodes w P →
        (∃ P' : PrimaryData F B, P.Regauge P' ∧ P'.PrintedLaws ∧ CertMatches (regCert c w) P') ∧
        CandidateDataAny c (.sorted F B) (regCert c w) ∧
        (regCert c w).t = P.t ∧ (regCert c w).n = P.n ∧ (regCert c w).period = P.D.period ∧
        ∃ y ∈ printedListPrinted c w, PrintedWithinAny c (y.1, y.2, regCert c w) ∧
          oddSpecP.valid c (oddSpecP.fill (y.1, y.2, regCert c w)) = true ∧
          (oddSpecP.sent c (oddSpecP.fill (y.1, y.2, regCert c w))).Holds (envOf L) ∧
          ∃ lay, y.1.layout Cols.ColsLayout = some lay ∧
            ∀ r ∈ lay.2.2.2.2, r.2.2.length ≤ nRep P.n (OddCol.printedPeriodOf P.t) := by
  refine ⟨?_, fun c w s g => mem_printedListAny c (regCert c w) s g,
    fun c w => by unfold printedListPrinted; rw [regCert_normEnc], fun P => encodeOf_encodes P, ?_⟩
  · exact ((printedList_computable_ofAny withinBnd_computableAny).comp Computable.fst
      regCert_primrec.to_comp).to₂
  intro c L l r F B hb hd hs hf hL P H w hw
  obtain ⟨P', hP', hpl, hc, hm, ht, hn, hp⟩ := regCert_candidateData hd hs P H hw
  obtain ⟨y, hy, hW, hv, hs', lay, hlay, hr⟩ := theorem_44_4Any c _ L hb hd hs hf hL (regCert c w) hc
  rw [OddCol.printedPeriod_eq, ht, hn] at hr
  exact ⟨⟨P', hP', hpl, hm⟩, hc, ht, hn, hp, y, hy, hW, hv, hs', lay, hlay, hr⟩

/-- **Theorem 44.4 (shapes).** The printed statement: `theorem_44_4_printed_any`. -/
alias theorem_44_4 := theorem_44_4_printed_any

end SymPlGH.Paper.PrintedRows
