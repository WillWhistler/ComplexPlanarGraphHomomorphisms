module

public import SymPlGH.Complexity.Structured.MalTsevFirstPinAvailableSemantic

/-!
# Exact row set of the source-paid one-round pin printer

When every input row has the marker-list arity, projection through
the marker indices is the identity. Deduplication by that key
therefore keeps exactly the seed rows and their one-step ternary
combinations. The final filter keeps exactly the pin.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

private theorem mem_projectedMap_iff_mem
    {d : ℕ} (default : Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = markers.length)
    (target : List (Fin d)) :
    target ∈ rows.map
      (malTsevProjectedKey default
        (malTsevMarkerIndices markers)) ↔
      target ∈ rows := by
  constructor
  · intro htarget
    obtain ⟨row, hrow, heq⟩ :=
      List.mem_map.mp htarget
    rw [malTsevProjectedKey_markerIndices default
      markers row (hrows row hrow)] at heq
    exact heq ▸ hrow
  · intro htarget
    exact List.mem_map.mpr
      ⟨target, htarget,
        (malTsevProjectedKey_markerIndices default
          markers target (hrows target htarget))⟩

/-- On complete rows, one physical projected round with all
coordinate markers has exactly the seed-plus-one-step row set. -/
theorem mem_malTsevProjectedWitnessRound_full_iff
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = markers.length)
    (target : List (Fin d)) :
    target ∈ malTsevProjectedWitnessRound default
      operation (malTsevMarkerIndices markers) rows ↔
      target ∈ rows ∨
        ∃ first ∈ rows, ∃ second ∈ rows,
          ∃ third ∈ rows,
            target =
              (malTsevPointwiseProgram d default
                operation).run
                  ((first, second), third) := by
  let output := malTsevProjectedWitnessRound default
    operation (malTsevMarkerIndices markers) rows
  have houtput : ∀ row ∈ output,
      row.length = markers.length :=
    projectedWitnessRound_row_length default
      operation (malTsevMarkerIndices markers)
        rows hrows
  have hmapOutput := mem_projectedMap_iff_mem
    default markers output houtput target
  have hmapInput := mem_projectedMap_iff_mem
    default markers rows hrows target
  rw [← hmapOutput,
    mem_projectedWitnessRound_key_iff, hmapInput]
  constructor
  · rintro (hsource | ⟨first, hfirst, second,
        hsecond, third, hthird, heq⟩)
    · exact Or.inl hsource
    · right
      refine ⟨first, hfirst, second, hsecond,
        third, hthird, ?_⟩
      have hlen :
          ((malTsevPointwiseProgram d default
            operation).run ((first, second),
              third)).length = markers.length := by
        rw [malTsevPointwiseProgram_length,
          hrows first hfirst]
      rw [malTsevProjectedKey_markerIndices default
        markers _ hlen] at heq
      exact heq
  · rintro (hsource | ⟨first, hfirst, second,
        hsecond, third, hthird, heq⟩)
    · exact Or.inl hsource
    · right
      refine ⟨first, hfirst, second, hsecond,
        third, hthird, ?_⟩
      have hlen :
          ((malTsevPointwiseProgram d default
            operation).run ((first, second),
              third)).length = markers.length := by
        rw [malTsevPointwiseProgram_length,
          hrows first hfirst]
      rw [malTsevProjectedKey_markerIndices default
        markers _ hlen]
      exact heq

end SymPlGH.Complexity.Structured
