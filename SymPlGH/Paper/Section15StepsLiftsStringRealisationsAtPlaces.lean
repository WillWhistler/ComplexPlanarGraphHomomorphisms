module

public import SymPlGH.Paper.Section15StepsLiftsStringRealisations
public import SymPlGH.Paper.Section15StepsLiftsExistShore
public import SymPlGH.Paper.Section15StepsLiftsStringLift
public import SymPlGH.Paper.Section15StepsLiftsStringLiftLaws

/-!
# Section 15.11, Lemma 15.46 ((10b) Realisations), for strings: the proof

Every string of fine classes has a lift at the place (Lemma 15.43(iv), `lifts_exist_of_placeLift` with the
construction of the lift at the place, `placeLift_exists_shore`), so the readouts of the strings at the place form
a family of readouts (`realisation_string_of_lifts`).

* `realisation_string_holds`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open WordChart SymPlGH.Evaluation.Odd.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (d : FineCodeData M.X S.charts.right S.charts.left)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)
  (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)

include xfer roots conj keep in
/-- **Lemma 15.46 ((10b) Realisations), for strings**: at a place, for the passages of Lemma 15.39 with their seeds
and the passage of the host, the lifts of the strings of fine classes have realisations read out of the strings,
multiplicative under juxtaposition, which carry the lift of the vector `𝟙` on every letter to a positive multiple
of the product of the realised units. -/
theorem realisation_string_holds : realisation_string_statement M d sort pc FPc := by
  intro hpc h39 hSH
  rcases N with _ | _ | n
  · obtain ⟨l, -⟩ := hpc
    exact l.elim0
  · obtain ⟨l, r, hl, hr, -⟩ := hpc
    have hl1 := l.isLt
    have hr1 := r.isLt
    obtain rfl : l = r := Fin.ext (by omega)
    exact absurd (hl.symm.trans hr) (by decide)
  · exact realisation_string_of_lifts M xfer roots conj keep d sort pc FPc
      (lifts_exist_of_placeLift xfer conj keep h39 (placeLift_exists_shore hpc (strLiftLaws_of_isPlace hpc))).2
      hpc h39 hSH

end SymPlGH.Paper.Section15Steps
