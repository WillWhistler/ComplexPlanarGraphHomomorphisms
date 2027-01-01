module

public import SymPlGH.Bridge.PottsNumericOrbitPowerProgram
public import SymPlGH.Complexity.Structured.FramedListDedup

/-!
# Costed cyclic row from one numbered vertex seed

The caller supplies a complete successor table and a seed. We run
every source-paid orbit power, then remove repeated darts while
preserving their first occurrence. On a permutation table this is
the seed's cyclic orbit in successor order. The exact mathematical
orbit-list comparison is kept separate from the physical writer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev PottsNumericOrderedPortRowProgram.N := natBitEncoding
open PottsNumericOrderedPortRowProgram
abbrev PottsNumericOrderedPortRowProgram.NL := listBitEncoding N
abbrev PottsNumericOrderedPortRowProgram.NN := prodBitEncoding N N
abbrev PottsNumericOrderedPortRowProgram.Input := prodBitEncoding NL N

/-- One indexed source-table position becomes one bounded orbit
power of the retained seed. -/
noncomputable def numericIndexedOrderedPort :
    Program ((List ℕ × ℕ) × (ℕ × ℕ)) ℕ
      (prodBitEncoding Input NN) N := by
  let context : Program _ _ _ Input := projectFirst Input NN
  let indexed : Program _ _ _ NN := projectSecond Input NN
  let table : Program _ _ _ NL := (projectFirst NL N).comp context
  let seed : Program _ _ _ N := (projectSecond NL N).comp context
  let index : Program _ _ _ N := (projectFirst N N).comp indexed
  exact numericOrbitPowerCapped.comp
    (table.fanout (seed.fanout index))

/-- The ordered port program applies a capped power of the rotation to the seed. -/
@[simp] theorem numericIndexedOrderedPort_run
    (table : List ℕ) (seed index value : ℕ) :
    numericIndexedOrderedPort.run
        ((table, seed), (index, value)) =
      numericOrbitPowerCapped.run (table, (seed, index)) :=
  rfl

/-- A standard TM2 prints one source-paid cyclic port row from its
physical successor table and selected seed. -/
noncomputable def numericOrderedPortRow :
    Program (List ℕ × ℕ) (List ℕ) Input NL := by
  let table : Program _ _ Input NL := projectFirst NL N
  let indexed : Program _ _ Input (listBitEncoding NN) :=
    (enumerateFramedList N).comp table
  let powers : Program _ _ Input NL :=
    (retainedWordRow numericIndexedOrderedPort).comp
      ((Program.identity Input).fanout indexed)
  exact (dedupFramedList N).comp powers

/-- The ordered port row program lists the orbit of a seed. -/
theorem numericOrderedPortRow_run
    (table : List ℕ) (seed : ℕ) :
    numericOrderedPortRow.run (table, seed) =
      (dedupFramedList N).run
        (table.mapIdx fun index _ =>
          numericOrbitPowerCapped.run (table, (seed, index))) := by
  simp only [numericOrderedPortRow, Program.comp_run,
    Program.fanout_run, Program.identity_run,
    retainedWordRow_run, enumerateFramedList_run]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  rfl

end SymPlGH.Bridge
