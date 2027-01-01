module

public import SymPlGH.Paper.Section14PlusDiscFamilySymbolic
public import SymPlGH.Paper.Section14PlusFoldEnvStations

/-! Uniqueness of rows by position and station in the list of the fold (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- Distinct positions separate the station lists of different discs. -/
theorem plusDiscList_pos_nodup {W A Ω : Type} (d : Disc W A) (leaf : Disc W A → Bool)
    (stations : Disc W A → List Step → List Ω) (hs : ∀ δ p, (stations δ p).Nodup) :
    ((plusDiscList d leaf stations).map Prod.snd).Nodup := by
  have aux (es : List (Disc W A × List Step)) (he : (es.map Prod.snd).Nodup) :
      (es.flatMap fun e => (stations e.1 e.2).map fun ω => (e.2, ω)).Nodup := by
    induction es with
    | nil => simp
    | cons e es ih =>
      rw [List.map_cons, List.nodup_cons] at he
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨(hs _ _).map (fun _ _ h => congrArg Prod.snd h), ih he.2, ?_⟩
      intro a ha b hb hab
      obtain ⟨ω, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨f, hf, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨ν, _, rfl⟩ := List.mem_map.mp hb
      exact he.1 (List.mem_map.mpr ⟨f, hf, (congrArg Prod.fst hab).symm⟩)
  simp only [plusDiscList, List.map_flatMap, List.map_map, Function.comp_def]
  apply aux
  rw [List.map_reverse]
  exact (nodup_discPrunedFamily leaf d).reverse.imp (fun h => Ne.symm h)

/-- A lift reaches each block at most once in the enumeration of stations. -/
theorem reachedAt_nodup {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    {n : ℕ} {H : Type} [Group H] [Fintype H] (T : LiftedLetters R n H)
    (M : MoritaLines R laws) (ρ : H) : (reachedAt T M ρ).Nodup := by
  unfold reachedAt
  exact (Finset.nodup_toList _).filter _


end SymPlGH.Paper.Section14Record
