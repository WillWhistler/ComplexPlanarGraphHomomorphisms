module

public import SymPlGH.Statement.FieldBoundedPowerProgram
public import SymPlGH.Complexity.Structured.Natural

/-!
# Indexed quadratic-word packet readers

These local standard-TM2 clients read generator phase and
polarization entries from physically framed field rows. Their
indices come from a separate coefficient-word enumeration, so later
source-paid hosts can build all self and strict upper-triangular
cross packets without trusting a claimed dimension.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

abbrev FieldQuadraticWordIndexedPackets.N := natBitEncoding
open FieldQuadraticWordIndexedPackets
noncomputable abbrev FieldQuadraticWordIndexedPackets.E (P : Presentation d) := P.bitEncoding
noncomputable abbrev FieldQuadraticWordIndexedPackets.FRow (P : Presentation d) :=
  listBitEncoding (E P)
noncomputable abbrev FieldQuadraticWordIndexedPackets.FRows (P : Presentation d) :=
  listBitEncoding (FRow P)
noncomputable abbrev FieldQuadraticWordIndexedPackets.Indexed :=
  prodBitEncoding N N
noncomputable abbrev FieldQuadraticWordIndexedPackets.IndexedPair :=
  prodBitEncoding Indexed Indexed
noncomputable abbrev SelfSource
    (P : Presentation d) :=
  prodBitEncoding (prodBitEncoding (FRow P) (FRows P))
    Indexed
noncomputable abbrev SelfTarget
    (P : Presentation d) :=
  prodBitEncoding (prodBitEncoding (E P) (E P)) N
noncomputable abbrev CrossSource
    (P : Presentation d) :=
  prodBitEncoding (FRows P) IndexedPair
noncomputable abbrev CrossTarget
    (P : Presentation d) :=
  prodBitEncoding (E P) (prodBitEncoding N N)

/-- Read one generator's normalized phase and self-polarization at
its physical coefficient-word index. Missing cells default to one;
well-shaped official source tables never use that branch. -/
noncomputable def Presentation.fieldQuadraticIndexedSelfPacketProgram :
    Program
      ((List P.K × List (List P.K)) × (ℕ × ℕ))
      ((P.K × P.K) × ℕ)
      (SelfSource P) (SelfTarget P) := by
  let table : Program _ (List P.K × List (List P.K))
      (SelfSource P)
      (prodBitEncoding (FRow P) (FRows P)) :=
    projectFirst (prodBitEncoding (FRow P) (FRows P))
      Indexed
  let indexed : Program _ (ℕ × ℕ)
      (SelfSource P) Indexed :=
    projectSecond
      (prodBitEncoding (FRow P) (FRows P)) Indexed
  let phases : Program _ (List P.K)
      (SelfSource P) (FRow P) :=
    (projectFirst (FRow P) (FRows P)).comp table
  let polarRows : Program _ (List (List P.K))
      (SelfSource P) (FRows P) :=
    (projectSecond (FRow P) (FRows P)).comp table
  let index : Program _ ℕ (SelfSource P) N :=
    (projectFirst N N).comp indexed
  let coefficient : Program _ ℕ (SelfSource P) N :=
    (projectSecond N N).comp indexed
  let phase : Program _ P.K (SelfSource P) (E P) :=
    (selectFramedListGetD (E P) 1).comp
      (index.fanout phases)
  let polarRow : Program _ (List P.K)
      (SelfSource P) (FRow P) :=
    (selectFramedListGetD (FRow P) []).comp
      (index.fanout polarRows)
  let diagonal : Program _ P.K
      (SelfSource P) (E P) :=
    (selectFramedListGetD (E P) 1).comp
      (index.fanout polarRow)
  exact (phase.fanout diagonal).fanout coefficient

/-- Running `P.fieldQuadraticIndexedSelfPacketProgram` on `((phases, polarRows), (index,
    coefficient))` returns `((phases[index]?.getD 1, ((polarRows[index]?.getD [])[index]?).getD 1),
    coefficient)`. -/
@[simp] theorem Presentation.fieldQuadraticIndexedSelfPacketProgram_run
    (phases : List P.K) (polarRows : List (List P.K))
    (index coefficient : ℕ) :
    P.fieldQuadraticIndexedSelfPacketProgram.run
      ((phases, polarRows), (index, coefficient)) =
        ((phases[index]?.getD 1,
          ((polarRows[index]?.getD [])[index]?).getD 1),
          coefficient) := by
  simp [fieldQuadraticIndexedSelfPacketProgram]

/-- Keep precisely the strict-upper-triangular indexed pairs. -/
noncomputable def quadraticCrossPairPredicateProgram :
    Program ((ℕ × ℕ) × (ℕ × ℕ)) Bool
      IndexedPair boolBitEncoding := by
  let left : Program _ (ℕ × ℕ)
      IndexedPair Indexed :=
    projectFirst Indexed Indexed
  let right : Program _ (ℕ × ℕ)
      IndexedPair Indexed :=
    projectSecond Indexed Indexed
  let first : Program _ ℕ IndexedPair N :=
    (projectFirst N N).comp left
  let second : Program _ ℕ IndexedPair N :=
    (projectFirst N N).comp right
  exact lessThan.comp (first.fanout second)

/-- The cross pair predicate holds when the first index is smaller. -/
@[simp] theorem quadraticCrossPairPredicateProgram_run
    (first firstCoefficient second secondCoefficient : ℕ) :
    quadraticCrossPairPredicateProgram.run
      ((first, firstCoefficient),
        (second, secondCoefficient)) =
      decide (first < second) := by
  simp [quadraticCrossPairPredicateProgram]

/-- Read one field polarization entry and retain the two natural
coefficients from the indexed pair. -/
noncomputable def Presentation.fieldQuadraticIndexedCrossPacketProgram :
    Program
      (List (List P.K) ×
        ((ℕ × ℕ) × (ℕ × ℕ)))
      (P.K × (ℕ × ℕ))
      (CrossSource P) (CrossTarget P) := by
  let rows : Program _ (List (List P.K))
      (CrossSource P) (FRows P) :=
    projectFirst (FRows P) IndexedPair
  let pair : Program _ ((ℕ × ℕ) × (ℕ × ℕ))
      (CrossSource P) IndexedPair :=
    projectSecond (FRows P) IndexedPair
  let left : Program _ (ℕ × ℕ)
      (CrossSource P) Indexed :=
    (projectFirst Indexed Indexed).comp pair
  let right : Program _ (ℕ × ℕ)
      (CrossSource P) Indexed :=
    (projectSecond Indexed Indexed).comp pair
  let first : Program _ ℕ (CrossSource P) N :=
    (projectFirst N N).comp left
  let second : Program _ ℕ (CrossSource P) N :=
    (projectFirst N N).comp right
  let firstCoefficient : Program _ ℕ
      (CrossSource P) N :=
    (projectSecond N N).comp left
  let secondCoefficient : Program _ ℕ
      (CrossSource P) N :=
    (projectSecond N N).comp right
  let row : Program _ (List P.K)
      (CrossSource P) (FRow P) :=
    (selectFramedListGetD (FRow P) []).comp
      (first.fanout rows)
  let polar : Program _ P.K
      (CrossSource P) (E P) :=
    (selectFramedListGetD (E P) 1).comp
      (second.fanout row)
  exact polar.fanout
    (firstCoefficient.fanout secondCoefficient)

/-- The cross packet reads the polar entry at the two indices with the two coefficients. -/
@[simp] theorem Presentation.fieldQuadraticIndexedCrossPacketProgram_run
    (polarRows : List (List P.K))
    (first firstCoefficient second secondCoefficient : ℕ) :
    P.fieldQuadraticIndexedCrossPacketProgram.run
      (polarRows,
        ((first, firstCoefficient),
          (second, secondCoefficient))) =
        (((polarRows[first]?.getD [])[second]?).getD 1,
          (firstCoefficient, secondCoefficient)) := by
  simp [fieldQuadraticIndexedCrossPacketProgram]

end SymPlGH.Statement
