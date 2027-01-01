module

public import SymPlGH.Paper.Section14PlusFoldEnvRoot
public import SymPlGH.Evaluation.Odd.Record.Row.RowShared
public import SymPlGH.Evaluation.Odd.Record.LiftedTerm

/-!
# The stations of the discs of the list of the fold (proof of Lemma 14.36)

The list of the fold lists, for every disc `Δ` of the pruned family and every station `ω` of its offset obtained from
the base point by matchings of pure numbered strings, the set `R_{Δ,ω}`. A station is a pair of a lift and a block; the
stations of a disc are the reached pairs at the right offset of the disc (`plusStations`). The right offset of a disc
at a position is the product, from the root inwards, of the lifts contributed by the steps of the position
(`pathOffset`); at the root it is `1`.

So the stations of the root disc are the reached pairs at the lift `1`, one list for every disc and every input
(`plusStations_root`); the base point, the reading block at the lift `1`, is among them (`mem_plusStations_root`), so
the root at the base point lies in the list of the discs (`plusRootPos_lt_stations`, `plusDiscList_rootPos_stations`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] Classical.propDecidable

section Stations

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R n H) (M : MoritaLines R laws)

/-- **The right offset at a position**: the lifts contributed by the steps of the position (`stepLift q` at the
prefix `q` ending with the step), each acting on the left of the offset of the position above it. -/
def pathOffset (stepLift : List Step → H) (p : List Step) : H :=
  (((List.range p.length).reverse).map fun k => stepLift (p.take (k + 1))).prod

omit [Fintype H] in
@[simp] theorem pathOffset_nil (stepLift : List Step → H) : pathOffset stepLift [] = 1 := by
  simp [pathOffset]

omit [Fintype H] in
/-- **The offset one step further down** is the lift of the step times the offset above it. -/
theorem pathOffset_append (stepLift : List Step → H) (q : List Step) (st : Step) :
    pathOffset stepLift (q ++ [st]) = stepLift (q ++ [st]) * pathOffset stepLift q := by
  unfold pathOffset
  rw [List.length_append, List.length_singleton, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons, List.prod_cons, List.take_of_length_le (by simp)]
  congr 1
  refine congrArg List.prod (List.map_congr_left fun k hk => ?_)
  rw [List.mem_reverse, List.mem_range] at hk
  rw [List.take_append_of_le_length (by omega)]

/-- **The lift contributed by a step of a position in a composite** (the right offsets of Lemma 14.44): at the left
factor of a tensor product the inverse of the permutation of the target of the right factor, which lies to its right
(`leftLift`); `1` at the other steps, whose part spans the whole width. -/
def termStepLift {W A : Type} (K : Kinds W A) (σ : Fin n → H) (idx : W → Fin n) (t : Term W A) (q : List Step) : H :=
  match q.getLast? with
  | some Step.tens_l =>
      match t.sub (q.dropLast ++ [Step.tens_r]) with
      | some g => (wordPerm σ ((Term.tgt K g).map idx))⁻¹
      | none => 1
  | _ => 1

omit [Fintype H] in
/-- At the left factor of a tensor product the step contributes the left lift past the target of the right factor. -/
theorem termStepLift_tens_l {W A : Type} (K : Kinds W A) (σ : Fin n → H) (idx : W → Fin n) (t : Term W A)
    (q : List Step) {g : Term W A} (hg : t.sub (q ++ [Step.tens_r]) = some g) (ρ : H) :
    termStepLift K σ idx t (q ++ [Step.tens_l]) * ρ = leftLift σ ((Term.tgt K g).map idx) ρ := by
  simp [termStepLift, hg, leftLift]

/-- **The reached stations at a lift**: the pairs of the lift and a block reached from the reading block. -/
def reachedAt (ς : H) : List (H × Fin M.blocks) :=
  (Finset.univ : Finset (H × Fin M.blocks)).toList.filter fun q => decide (q.1 = ς ∧ T.Reached M q.1 q.2)

theorem mem_reachedAt {ς : H} {q : H × Fin M.blocks} : q ∈ reachedAt T M ς ↔ q.1 = ς ∧ T.Reached M q.1 q.2 := by
  simp [reachedAt]

/-- **The stations of a disc at a position** (Lemma 14.36, 'The list of the fold'): the reached pairs at its right
offset. -/
def plusStations {W A : Type} (stepLift : List Step → H) (_δ : Disc W A) (p : List Step) : List (H × Fin M.blocks) :=
  reachedAt T M (pathOffset stepLift p)

/-- **The stations of the root disc are one list**: the reached pairs at the lift `1`, whatever the disc and the lifts
of the steps. -/
theorem plusStations_root {W A : Type} (stepLift : List Step → H) (δ : Disc W A) :
    plusStations T M stepLift δ [] = reachedAt T M 1 := by
  simp [plusStations]

/-- **The base point is a station of the root disc**: the reading block at the lift `1`. -/
theorem mem_plusStations_root {W A : Type} (stepLift : List Step → H) (δ : Disc W A) :
    ((1 : H), M.readingBlock) ∈ plusStations T M stepLift δ [] := by
  rw [plusStations_root, mem_reachedAt]
  exact ⟨rfl, T.reached_readingBlock M⟩

/-- **The root at the base point lies in the list of the discs with these stations.** -/
theorem plusRootPos_lt_stations {W A : Type} (stepLift : List Step → H) (Δ : Disc W A) (leaf : Disc W A → Bool) :
    plusRootPos Δ leaf (plusStations T M stepLift) ((1 : H), M.readingBlock) <
      (plusDiscList Δ leaf (plusStations T M stepLift)).length :=
  plusRootPos_lt Δ leaf _ (mem_plusStations_root T M stepLift Δ)

/-- **The member of the list of the discs at the position of the root is the root disc at the base point.** -/
theorem plusDiscList_rootPos_stations {W A : Type} (stepLift : List Step → H) (Δ : Disc W A) (leaf : Disc W A → Bool) :
    (plusDiscList Δ leaf (plusStations T M stepLift))[plusRootPos Δ leaf (plusStations T M stepLift)
        ((1 : H), M.readingBlock)]'(plusRootPos_lt_stations T M stepLift Δ leaf) = (Δ, [], ((1 : H), M.readingBlock)) :=
  plusDiscList_rootPos Δ leaf _ (mem_plusStations_root T M stepLift Δ)

end Stations

end SymPlGH.Paper.Section14Record
