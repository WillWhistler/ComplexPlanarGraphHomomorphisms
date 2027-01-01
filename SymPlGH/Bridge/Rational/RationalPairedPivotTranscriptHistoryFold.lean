module

public import SymPlGH.Bridge.Rational.RationalPairedPivotTranscriptHistory

/-!
# Selected minor through the paired physical Gaussian column fold

The one-step paired transcript invariant persists through every
in-range column of the ordinary fold. Its printed column and row
lists therefore describe the same nonzero source minor.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold


/-- Every prefix of in-range physical columns carries a source-minor
history matching all three printed lists. -/
noncomputable def RationalPairedPivotTranscriptHistory.fold
    {m width rank : ℕ}
    {source : Matrix (Fin m) (Fin width) ℚ}
    {rows : List (List ℚ)}
    {pivots labels selected : List ℕ}
    (matched : RationalPairedPivotTranscriptHistory
      source (((rank, rows), pivots), (labels, selected)))
    (columns : List ℕ)
    (hcolumns : ∀ column ∈ columns, column < width) :
    let output := foldWords
      (rationalPairedPivotTranscriptStep
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
      ((((rank, rows), pivots), (labels, selected)),
        columns)
    RationalPairedPivotTranscriptHistory source output := by
  induction columns generalizing rank rows pivots labels selected with
  | nil => exact matched
  | cons column rest ih =>
      let col : Fin width :=
        ⟨column, hcolumns column (by simp)⟩
      let next := (rationalPairedPivotTranscriptStep
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          ((((rank, rows), pivots), (labels, selected)),
            column)
      have hnext : RationalPairedPivotTranscriptHistory
          source next := matched.step col
      have hrest : ∀ c ∈ rest, c < width := by
        intro c hc
        exact hcolumns c (by simp [hc])
      change RationalPairedPivotTranscriptHistory source
        (foldWords
          (rationalPairedPivotTranscriptStep
            rationalHistoryColumnCapConstant
            rationalHistoryColumnCapExponent).run
          (next, rest))
      obtain ⟨⟨⟨nextRank, nextRows⟩, nextPivots⟩,
          nextLabels, nextSelected⟩ := next
      exact ih hnext hrest

end SymPlGH.Bridge
