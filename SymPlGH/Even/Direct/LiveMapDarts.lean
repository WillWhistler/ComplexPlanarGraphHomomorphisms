module

public import SymPlGH.Even.Direct.LiveBigon

/-!
# The live map loses darts along the schedule

See Lemmas 14.8, 14.9 and 14.22 and Theorem 14.10, with Lemma 14.23 (the count). Every cut of the
schedule keeps the darts of the live map outside the erased ones
(`LiveMap.CutStep`, at a vertex cut and at a bigon), so the live map after `clock` rows has at most as many darts as
the live map of the input (`liveMapAt_count_le`). This bounds the corners of one face of every state of the replay
by the darts of the input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Source

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- The survivors of a cut are at most the darts. -/
theorem length_dartCrosswalk_le (count : ℕ) (erase : List ℕ) : (dartCrosswalk count erase).length ≤ count := by
  unfold dartCrosswalk
  exact (List.length_filter_le _ _).trans (List.length_range).le

/-- **One row of the schedule does not add darts to the live map** (for Lemma 14.13). -/
theorem liveMapAt_count_succ_le (shoreBit : Input D → ℕ → Bool) (x : Input D) (clock : ℕ)
    (active : clock < (trace D x).length) :
    (liveMapAt shoreBit x (clock+1)).count ≤ (liveMapAt shoreBit x clock).count := by
  obtain ⟨cut⟩ := fieldedEvenCheckerboardTraceProgram_cut D.residuePalette x.val.val x.val.property.1 clock active
  by_cases bigon : cut.kind = 1
  · rw [(liveMapAt_succ_bigon shoreBit x clock active cut bigon).count]
    exact length_dartCrosswalk_le _ _
  · rw [(liveMapAt_succ_vertex shoreBit x clock active cut bigon).count]
    exact length_dartCrosswalk_le _ _

/-- **The live map at every row of the schedule has at most the darts of the input** (Theorem 42.1 and Lemma 14.23). -/
theorem liveMapAt_count_le (shoreBit : Input D → ℕ → Bool) (x : Input D) :
    ∀ clock, clock ≤ (trace D x).length → (liveMapAt shoreBit x clock).count ≤ (liveMapAt shoreBit x 0).count
  | 0, _ => le_rfl
  | clock + 1, h => (liveMapAt_count_succ_le shoreBit x clock h).trans (liveMapAt_count_le shoreBit x clock (by omega))

end SymPlGH.Record.Direct
