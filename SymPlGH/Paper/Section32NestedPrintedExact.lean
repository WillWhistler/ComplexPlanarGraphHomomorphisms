module

public import SymPlGH.Paper.Section32NestedPrinted
public import SymPlGH.Hardness.Ordinary.Chart.ChartNested

/-!
# Lemma 32.7 at every ordinary lift

`crossedTestsAt`: Lemma 32.7 (`crossedTests_printed`) in the form `Chart.CrossedTestsAt`
consumed by the chart (Lemma 32.8) and the top level of the triangle channel;
`crossedTestsExact`: at every ordinary lift of a presentation that is not #P-hard.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.NestedPrinted

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open SymPlGH.GHStatement (Presentation IsTuringHard)

/-- **Lemma 32.7** at an ordinary lift of a presentation that is not #P-hard. -/
theorem crossedTestsAt {q : ℕ} {P : Presentation q} (nh : ¬ IsTuringHard P) (L : OrdLift P) :
    CrossedTestsAt L :=
  fun X a e T avX avE wX wE sat incl avT hT psd nn off =>
    crossedTests_printed_core nh L X a e T avX avE wX wE sat incl avT hT psd nn off

/-- **Lemma 32.7** at every ordinary lift of a presentation that is not #P-hard. -/
theorem crossedTestsExact : CrossedTestsExact :=
  fun _ nh L => crossedTestsAt nh L

end SymPlGH.Paper.NestedPrinted
