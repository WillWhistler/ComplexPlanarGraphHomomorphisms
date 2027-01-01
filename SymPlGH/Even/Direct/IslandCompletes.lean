module

public import SymPlGH.Even.Direct.IslandOwn
public import SymPlGH.Even.Direct.IslandOppositeCube

/-!
# The completion law of an island

See Section 14. For an island completion of the shore `s`, a vacuum `ω` of its bank, a word `Y` of old
letters with the source cube `s_1 → s_1`, and a state `ψ` on `Y` natural for the opposite strand whose individual
range lies in the current of `ω`, the candidate returns `ψ` at the vacuum (`IslandCompletion.reconstruct`) and is
natural for the passages of both strands: for the own strand by the column law and the own blocks of the chart
(`islandCandidate_natural_own`), for the opposite strand by the source cube and the opposite coefficients of the
chart (`islandCandidate_natural_opposite_of_cube`).

* `ReplayTable.IslandCompletion.completes`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH
open scoped BigOperators

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {s : Bool}

namespace ReplayTable.IslandCompletion

/-- **The completion law** (Lemmas 14.20 and 14.22): the candidate returns the state at the vacuum and is
natural for the passages of both strands. -/
theorem completes (I : T.IslandCompletion X s) (ω : ℕ) (hω : ω ∈ T.vacua s) (Y : Word)
    (hY : ∀ a ∈ Y, a.1 ∈ T.oldLetters)
    (cube : WordCube T.old.dim T.q (T.pass false) (T.pass true) Y (crossingEntry T.H) (crossingEntry T.H))
    (ψ : List ℕ → K) (natural : IsNaturalState T.old.dim T.q (T.pass (!s)) Y ψ)
    (range : IslandRangeConj T X s I.chart ω Y ψ) :
    (∀ y, Valid T.old.dim Y y →
      ∑ t : Fin (T.old.dim (X.vacLetter ω)), T.old.coupon ω [] [(X.vacLetter ω, true)] [t.val] [] *
        islandCandidate T X s I.chart (I.candidateScale ω : K) ω Y ψ t.val y = ψ y) ∧
    ∀ s', IsNaturalMap T.old.dim T.q (T.pass s') [(X.vacLetter ω, true)] Y
      (fun y t => islandCandidate T X s I.chart (I.candidateScale ω : K) ω Y ψ (t.headD 0) y) := by
  refine ⟨fun y vy => I.reconstruct ω hω Y hY ψ range y vy, fun s' => ?_⟩
  by_cases e : s' = s
  · subst e
    exact islandCandidate_natural_own T X s' I.chart _ ω Y hY ψ range (I.columns ω hω) (I.own ω hω)
  · have e' : s' = !s := by cases s <;> cases s' <;> simp_all
    subst e'
    exact islandCandidate_natural_opposite_of_cube T X s I.chart _ ω Y ψ T.hadamard cube natural (I.opposite ω hω)

end ReplayTable.IslandCompletion

end SymPlGH.Record.Direct
