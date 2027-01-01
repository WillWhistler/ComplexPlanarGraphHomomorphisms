module

public import SymPlGH.Problem.Medial.MedialStrandRootProgram
public import SymPlGH.Source.Map.MapCanonicalEdgeDarts
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Numeric crossing sites of a medial map

The pairing row determines one lower-numbered dart for each physical
edge. Its two numbered ports give the two crossing strand names. The
program writes one ordered endpoint pair per canonical dart, retaining
loop and parallel edge occurrences separately.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Complexity.Structured
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

abbrev N_medialCrossingSiteProgram := SymPlGH.natBitEncoding
abbrev MedialCrossingSiteProgram.L := SymPlGH.listBitEncoding N_medialCrossingSiteProgram
open MedialCrossingSiteProgram
abbrev MedialCrossingSiteProgram.NN := SymPlGH.prodBitEncoding N_medialCrossingSiteProgram N_medialCrossingSiteProgram
abbrev MedialCrossingSiteProgram.Tables := SymPlGH.prodBitEncoding L L
abbrev MedialCrossingSiteProgram.Cell := SymPlGH.prodBitEncoding Tables NN

/-- One numeric crossing pair, indexed by the lower-numbered dart of
its physical edge. -/
noncomputable def numericCrossingSitePair
    (tables : List ℕ × List ℕ) (dart : ℕ) : ℕ × ℕ :=
  (numericStrandRootProgram.run (tables, 2 * dart),
    numericStrandRootProgram.run (tables, 2 * dart + 1))

/-- The total crossing-site row on arbitrary source successor tables.
On a well-formed map each physical edge occurs once. -/
noncomputable def numericCrossingSitePairs
    (tables : List ℕ × List ℕ) : List (ℕ × ℕ) :=
  ((tables.2.mapIdx fun dart mate => (dart, mate)).filter
    fun cell => cell.1 < cell.2).map
      fun cell => numericCrossingSitePair tables cell.1

/-- Costed lookup of the two strand names at one physical dart. -/
noncomputable def numericCrossingSitePairProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ)) (ℕ × ℕ)
      Cell NN := by
  let tables : Program _ _ Cell Tables :=
    projectFirst Tables NN
  let cell : Program _ _ Cell NN :=
    projectSecond Tables NN
  let dart : Program _ _ Cell N_medialCrossingSiteProgram :=
    (projectFirst N_medialCrossingSiteProgram N_medialCrossingSiteProgram).comp cell
  let even := add.comp (dart.fanout dart)
  let odd := twoMulAddOne.comp dart
  exact (numericStrandRootProgram.comp
      (tables.fanout even)).fanout
    (numericStrandRootProgram.comp
      (tables.fanout odd))

/-- Running `numericCrossingSitePairProgram` on `(tables, (dart, mate))` returns
    `numericCrossingSitePair tables dart`. -/
@[simp] theorem numericCrossingSitePairProgram_run
    (tables : List ℕ × List ℕ) (dart mate : ℕ) :
    numericCrossingSitePairProgram.run (tables, (dart, mate)) =
      numericCrossingSitePair tables dart := by
  simp [numericCrossingSitePairProgram,
    numericCrossingSitePair, two_mul]

/-- Standard TM2 crossing-pair row, with one output per actual
pairing-orbit occurrence. -/
noncomputable def numericCrossingSitePairsProgram :
    Program (List ℕ × List ℕ) (List (ℕ × ℕ))
      Tables (SymPlGH.listBitEncoding NN) := by
  let pairing : Program _ _ Tables L :=
    projectSecond L L
  let indexed := (enumerateFramedList N_medialCrossingSiteProgram).comp pairing
  let canonical := (filterFramedList lessThan).comp indexed
  exact (retainedWordRow numericCrossingSitePairProgram).comp
    ((Program.identity Tables).fanout canonical)

/-- Running `numericCrossingSitePairsProgram` on `tables` returns `numericCrossingSitePairs
    tables`. -/
@[simp] theorem numericCrossingSitePairsProgram_run
    (tables : List ℕ × List ℕ) :
    numericCrossingSitePairsProgram.run tables =
      numericCrossingSitePairs tables := by
  simp [numericCrossingSitePairsProgram,
    numericCrossingSitePairs, List.mapIdx_eq_ofFn]
  have hpred : lessThan.run =
      (fun cell : ℕ × ℕ => decide (cell.1 < cell.2)) := by
    funext cell
    rcases cell with ⟨first, second⟩
    exact lessThan_run first second
  rw [hpred]
  apply List.map_congr_left
  intro cell _
  rcases cell with ⟨dart, mate⟩
  exact numericCrossingSitePairProgram_run tables dart mate

end SymPlGH.Medial
