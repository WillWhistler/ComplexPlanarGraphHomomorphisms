module

public import SymPlGH.Paper.Section44ReductionSteps
public import SymPlGH.Paper.Section44ShapesPrintedComplete

/-!
# Rule (VB5) of Section 41.4 for the certificates of Theorem 44.4

Rule (VB5) of Section 41.4, *Within the bounds*, has two clauses. Its first clause (a string without a row has
at most one wire) concerns the strings of a class wire and of a weight in the even case and the string of (M3);
the certificates of Theorem 44.4 have none of these. Its second clause bounds the reductions of grade words that a
shape lists: a reduction of a grade word of `S` letters has at most `S(S² + 1) + S²` steps (Step 5 of the proof
of Theorem 44.4).

A grading part fixes one complete reduction for each grade word, by the rule that the first step that applies is
taken (`reducePath`), and lists for each overlap of (CK7) the two complete reductions beginning with its two steps
(`overlapPaths` over `overlaps`). `ReductionsVB5` asks the bound of (VB5) for all of these; it holds for every
grading part (`reductionsVB5`), so in particular for the certificate of the completeness half of Theorem 44.4
(`theorem44ShapesPrinted_complete_vb5`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Bounded SymPlGH.Decision.Branch SymPlGH.Assembly SymPlGH.Decision.Run
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.RealTest
open SymPlGH.Paper.ReductionSteps

/-- **(VB5) on a grading part**: the complete reduction fixed for a grade word of `S` letters, and each of the
two complete reductions listed for an overlap of (CK7) on its word of `S` letters, have at most
`stp(S) = S(S² + 1) + S²` steps. -/
def ReductionsVB5 (g : GPart) : Prop :=
  (∀ w : List LetC, (reducePath g.fac w).1.length ≤ stp w.length) ∧
    ∀ o ∈ overlaps g.fac,
      (overlapPaths g.fac o).1.1.length ≤ stp o.1.length ∧ (overlapPaths g.fac o).2.1.length ≤ stp o.1.length

/-- **Every grading part satisfies (VB5).** -/
theorem reductionsVB5 (g : GPart) : ReductionsVB5 g :=
  ⟨fun _ => reducePath_steps_le _ le_rfl, fun _ ho => overlapPaths_steps_le ho⟩

/-- **Theorem 44.4 with the printed list, completeness, with (VB5)**: at every code of the sorted odd branch
denoting a sheet of finite type, some certificate within the printed rows 13 to 26 whose reductions satisfy
(VB5) is valid and its completed sentence holds at the described numbers. -/
theorem theorem44ShapesPrinted_complete_vb5 :
    ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = .sortedOdd →
      Denotes c S → S.IsSheet → S.FRT → Described c S L →
      ∃ x : Shape × GPart × PrimCert, PrintedRowsCert (oddSpecP.fill x) ∧ ReductionsVB5 x.2.1 ∧
        ReductionsVB5 (oddSpecP.fill x).2.1 ∧
        oddSpecP.valid c (oddSpecP.fill x) = true ∧ (oddSpecP.sent c (oddSpecP.fill x)).Holds (envOf L) := by
  intro c S L hb hd hS hf hL
  obtain ⟨x, hr, hv, hs⟩ := theorem44ShapesPrinted_complete c S L hb hd hS hf hL
  exact ⟨x, hr, reductionsVB5 _, reductionsVB5 _, hv, hs⟩

end SymPlGH.Paper.PrintedRows
