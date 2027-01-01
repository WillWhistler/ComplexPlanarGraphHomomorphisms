module

public import SymPlGH.Complexity.Structured.MalTsevWitnessSelectedStepProgram

/-!
# Interpreting a physical witness table as finite-index queries

Parallel encoded key and row frames can be read as an optional
finite-index witness function. An absent key, missing row, or row of the
wrong length returns `none`. This interpretation is independent of a
relation certificate; a later adapter can identify it with the `query`
field of a certified `MalTsevWitnessTable`.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Semantic interpretation of a physically stored first-occurrence
witness row. The row-length guard is needed to obtain a `Fin n` tuple. -/
noncomputable def physicalMalTsevWitnessQuery
    {d : ℕ} (n : ℕ)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d)))
    (index : ℕ) (value : Fin d) :
    Option (Fin n → Fin d) :=
  if (index, value) ∈ keys then
    match rows[keys.idxOf (index, value)]? with
    | none => none
    | some row =>
        if hlength : row.length = n then
          some (SymPlGH.Encoding.Table.entry row hlength)
        else none
  else none

/-- The query machine's validity bit is exactly definedness of the
finite-index physical interpretation, even on malformed parallel lists. -/
theorem malTsevWitnessQueryProgram_valid_iff_physical
    (d n index : ℕ) (value : Fin d)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d))) :
    ((malTsevWitnessQueryProgram d).run
      (n, ((index, value), (keys, rows)))).1 = true ↔
      (physicalMalTsevWitnessQuery n keys rows index value).isSome := by
  rw [malTsevWitnessQueryProgram_valid_iff]
  by_cases hkey : (index, value) ∈ keys
  · cases hrow : rows[keys.idxOf (index, value)]? with
    | none => simp [physicalMalTsevWitnessQuery, hkey, hrow]
    | some row =>
        by_cases hlength : row.length = n
        · simp [physicalMalTsevWitnessQuery, hkey, hrow, hlength]
        · simp [physicalMalTsevWitnessQuery, hkey, hrow, hlength]
  · simp [physicalMalTsevWitnessQuery, hkey]

/-- If the checked machine accepts, its printed row is exactly the
canonical list of the corresponding finite-index physical witness. -/
theorem malTsevWitnessQueryProgram_eq_ofFn_physical_of_valid
    (d n index : ℕ) (value : Fin d)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d)))
    (hvalid : ((malTsevWitnessQueryProgram d).run
      (n, ((index, value), (keys, rows)))).1 = true) :
    ∃ witness : Fin n → Fin d,
      physicalMalTsevWitnessQuery n keys rows index value =
        some witness ∧
      ((malTsevWitnessQueryProgram d).run
        (n, ((index, value), (keys, rows)))).2 =
          List.ofFn witness := by
  obtain ⟨hkey, row, hrow, hlength⟩ :=
    (malTsevWitnessQueryProgram_valid_iff
      d n index value keys rows).mp hvalid
  let witness : Fin n → Fin d :=
    SymPlGH.Encoding.Table.entry row hlength
  refine ⟨witness, ?_, ?_⟩
  · simp [physicalMalTsevWitnessQuery, hkey, hrow,
      hlength, witness]
  · obtain ⟨_, hselected, _, hvalue⟩ :=
      malTsevWitnessQueryProgram_value_of_valid
        d n index value keys rows hvalid
    have hsame : _ := hselected
    rw [hrow] at hsame
    cases Option.some.inj hsame
    simpa [witness] using hvalue

/-- A defined physical query makes the checked lookup accept and print
the canonical row of that exact witness. -/
theorem malTsevWitnessQueryProgram_of_physical_some
    (d n index : ℕ) (value : Fin d)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d)))
    (witness : Fin n → Fin d)
    (hquery : physicalMalTsevWitnessQuery n keys rows index value =
      some witness) :
    ((malTsevWitnessQueryProgram d).run
      (n, ((index, value), (keys, rows)))).1 = true ∧
    ((malTsevWitnessQueryProgram d).run
      (n, ((index, value), (keys, rows)))).2 =
        List.ofFn witness := by
  have hvalid := (malTsevWitnessQueryProgram_valid_iff_physical
    d n index value keys rows).mpr (by simp [hquery])
  obtain ⟨other, hother, hrow⟩ :=
    malTsevWitnessQueryProgram_eq_ofFn_physical_of_valid
      d n index value keys rows hvalid
  have heq : other = witness := Option.some.inj (hother.symm.trans hquery)
  exact ⟨hvalid, heq ▸ hrow⟩

end SymPlGH.Complexity.Structured
