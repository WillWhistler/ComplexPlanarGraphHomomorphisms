module

public import SymPlGH.Complexity.Structured.MalTsevProjectedWitnessRounds
public import SymPlGH.Encoding.Table

/-!
# Projected-key semantics of a physical witness round

On full-length rows and in-range projection indices, a projected
key of a pointwise Mal'tsev combination is the pointwise combination
of projected keys. This is the precise compatibility needed to
compare repeated source-paid witness rounds with the
finite key-only saturation theorem.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Projection commutes with a pointwise ternary operation on valid
equal-length rows. Every coordinate lookup is paid by the supplied
index list. -/
theorem malTsevProjectedKey_pointwise
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ)
    (hindices : ∀ index ∈ indices, index < n)
    (first second third : List (Fin d))
    (hfirst : first.length = n)
    (hsecond : second.length = n)
    (hthird : third.length = n) :
    malTsevProjectedKey default indices
      ((malTsevPointwiseProgram d default operation).run
        ((first, second), third)) =
      indices.map fun index =>
        operation (first[index]?.getD default)
          (second[index]?.getD default)
          (third[index]?.getD default) := by
  let tupleFirst := SymPlGH.Encoding.Table.entry first hfirst
  let tupleSecond := SymPlGH.Encoding.Table.entry second hsecond
  let tupleThird := SymPlGH.Encoding.Table.entry third hthird
  have hpoint := malTsevPointwiseProgram_eq_ofFn d n default
    operation first second third hfirst hsecond hthird
  rw [hpoint]
  unfold malTsevProjectedKey
  apply List.map_congr_left
  intro index hindex
  have hi : index < n := hindices index hindex
  have hfi : index < first.length := by omega
  have hsi : index < second.length := by omega
  have hti : index < third.length := by omega
  simp [tupleFirst, tupleSecond, tupleThird,
    SymPlGH.Encoding.Table.entry,
    hi,
    List.getElem?_eq_getElem hfi,
    List.getElem?_eq_getElem hsi,
    List.getElem?_eq_getElem hti]

/-- Exact all-input key update of one physical witness round. The
right disjunct still names full source rows, so it remains valid even
for malformed lengths and projection indices. -/
theorem mem_projectedWitnessRound_key_iff
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ) (rows : List (List (Fin d)))
    (target : List (Fin d)) :
    target ∈ (malTsevProjectedWitnessRound
      default operation indices rows).map
        (malTsevProjectedKey default indices) ↔
      target ∈ rows.map (malTsevProjectedKey default indices) ∨
      ∃ first ∈ rows, ∃ second ∈ rows, ∃ third ∈ rows,
        target = malTsevProjectedKey default indices
          ((malTsevPointwiseProgram d default operation).run
            ((first, second), third)) := by
  rw [mem_malTsevProjectedWitnessRound_key_iff]
  simp [malTsevProjectedRoundCandidates,
    List.mem_map, List.mem_flatMap, and_assoc]
  constructor
  · rintro (h | ⟨first, hfirst, second, hsecond,
        third, hthird, heq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨first, hfirst, second, hsecond,
        third, hthird, heq.symm⟩
  · rintro (h | ⟨first, hfirst, second, hsecond,
        third, hthird, heq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨first, hfirst, second, hsecond,
        third, hthird, heq.symm⟩

end SymPlGH.Complexity.Structured
