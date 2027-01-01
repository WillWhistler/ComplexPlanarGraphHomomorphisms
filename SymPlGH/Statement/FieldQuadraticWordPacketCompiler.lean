module

public import SymPlGH.Statement.FieldQuadraticWordIndexedPackets
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid quadratic coefficient-word packets

The coefficient word itself supplies every loop frame. The program
enumerates its physical positions, reads the corresponding field
phase and diagonal Gram entries, forms all ordered position pairs,
keeps only the strict upper triangle, and reads each cross Gram
entry. Missing table entries default to one; completeness theorems
for official phase tables justify the exact branch later.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

abbrev FieldQuadraticWordPacketCompiler.N := natBitEncoding
open FieldQuadraticWordPacketCompiler
abbrev FieldQuadraticWordPacketCompiler.NRow := listBitEncoding N
abbrev FieldQuadraticWordPacketCompiler.Indexed := prodBitEncoding N N
abbrev FieldQuadraticWordPacketCompiler.IndexedRow := listBitEncoding Indexed
abbrev FieldQuadraticWordPacketCompiler.IndexedPair := prodBitEncoding Indexed Indexed
abbrev IndexedPairs := listBitEncoding IndexedPair
noncomputable abbrev FieldQuadraticWordPacketCompiler.E (P : Presentation d) := P.bitEncoding
noncomputable abbrev FieldQuadraticWordPacketCompiler.FRow (P : Presentation d) :=
  listBitEncoding (E P)
noncomputable abbrev FieldQuadraticWordPacketCompiler.FRows (P : Presentation d) :=
  listBitEncoding (FRow P)
noncomputable abbrev FieldQuadraticWordPacketCompiler.Tables (P : Presentation d) :=
  prodBitEncoding (FRow P) (FRows P)
noncomputable abbrev FieldQuadraticWordPacketCompiler.Source (P : Presentation d) :=
  prodBitEncoding NRow (Tables P)
noncomputable abbrev SelfEntry (P : Presentation d) :=
  prodBitEncoding (prodBitEncoding (E P) (E P)) N
noncomputable abbrev CrossEntry (P : Presentation d) :=
  prodBitEncoding (E P) (prodBitEncoding N N)
noncomputable abbrev FieldQuadraticWordPacketCompiler.Target (P : Presentation d) :=
  prodBitEncoding
    (listBitEncoding (SelfEntry P))
    (listBitEncoding (CrossEntry P))

/-- Physical coefficient indices used by both packet rows. -/
def quadraticIndexedCoefficients (coefficients : List ℕ) :
    List (ℕ × ℕ) :=
  coefficients.mapIdx fun index coefficient =>
    (index, coefficient)

/-- One self term for every physically printed coefficient. -/
def quadraticWordSelfPackets
    {K : Type*} [One K]
    (coefficients : List ℕ)
    (phases : List K) (polarRows : List (List K)) :
    List ((K × K) × ℕ) :=
  (quadraticIndexedCoefficients coefficients).map
    fun entry =>
      ((phases[entry.1]?.getD 1,
        ((polarRows[entry.1]?.getD [])[entry.1]?).getD 1),
        entry.2)

/-- Every strict-upper-triangular cross term in left-major physical
index order. -/
def quadraticWordCrossPackets
    {K : Type*} [One K]
    (coefficients : List ℕ)
    (polarRows : List (List K)) :
    List (K × (ℕ × ℕ)) :=
  let indexed := quadraticIndexedCoefficients coefficients
  (indexed.flatMap fun left =>
      indexed.map fun right => (left, right)).filter
        (fun pair => decide (pair.1.1 < pair.2.1)) |>.map
          fun pair =>
            (((polarRows[pair.1.1]?.getD [])[pair.2.1]?).getD 1,
              (pair.1.2, pair.2.2))

/-- The complete standard-TM2 packet compiler for one coefficient
word against physically framed field phase and polarization rows. -/
noncomputable def Presentation.fieldQuadraticWordPacketProgram :
    Program
      (List ℕ × (List P.K × List (List P.K)))
      (List ((P.K × P.K) × ℕ) ×
        List (P.K × (ℕ × ℕ)))
      (Source P) (Target P) := by
  let coefficients : Program _ (List ℕ)
      (Source P) NRow :=
    projectFirst NRow (Tables P)
  let tables : Program _ (List P.K × List (List P.K))
      (Source P) (Tables P) :=
    projectSecond NRow (Tables P)
  let phases : Program _ (List P.K)
      (Source P) (FRow P) :=
    (projectFirst (FRow P) (FRows P)).comp tables
  let polarRows : Program _ (List (List P.K))
      (Source P) (FRows P) :=
    (projectSecond (FRow P) (FRows P)).comp tables
  let indexed : Program _ (List (ℕ × ℕ))
      (Source P) IndexedRow :=
    (enumerateFramedList N).comp coefficients
  let selfPackets : Program _
      (List ((P.K × P.K) × ℕ))
      (Source P) (listBitEncoding (SelfEntry P)) :=
    (retainedWordRow
      P.fieldQuadraticIndexedSelfPacketProgram).comp
        (tables.fanout indexed)
  let pairs : Program _
      (List ((ℕ × ℕ) × (ℕ × ℕ)))
      (Source P) IndexedPairs :=
    (cartesianFramedList Indexed Indexed).comp
      (indexed.fanout indexed)
  let upperPairs : Program _
      (List ((ℕ × ℕ) × (ℕ × ℕ)))
      (Source P) IndexedPairs :=
    (filterFramedList
      quadraticCrossPairPredicateProgram).comp pairs
  let crossPackets : Program _
      (List (P.K × (ℕ × ℕ)))
      (Source P) (listBitEncoding (CrossEntry P)) :=
    (retainedWordRow
      P.fieldQuadraticIndexedCrossPacketProgram).comp
        (polarRows.fanout upperPairs)
  exact selfPackets.fanout crossPackets

/-- The packet program writes the self and cross packets. -/
@[simp] theorem Presentation.fieldQuadraticWordPacketProgram_run
    (coefficients : List ℕ)
    (phases : List P.K)
    (polarRows : List (List P.K)) :
    P.fieldQuadraticWordPacketProgram.run
        (coefficients, (phases, polarRows)) =
      (quadraticWordSelfPackets
          coefficients phases polarRows,
        quadraticWordCrossPackets
          coefficients polarRows) := by
  have hpredicate
      (entry : (ℕ × ℕ) × (ℕ × ℕ)) :
      quadraticCrossPairPredicateProgram.run entry =
        decide (entry.1.1 < entry.2.1) := by
    rcases entry with ⟨⟨first, firstCoefficient⟩,
      ⟨second, secondCoefficient⟩⟩
    exact quadraticCrossPairPredicateProgram_run
      first firstCoefficient second secondCoefficient
  have hcross
      (entry : (ℕ × ℕ) × (ℕ × ℕ)) :
      P.fieldQuadraticIndexedCrossPacketProgram.run
          (polarRows, entry) =
        (((polarRows[entry.1.1]?.getD [])[entry.2.1]?).getD 1,
          (entry.1.2, entry.2.2)) := by
    rcases entry with ⟨⟨first, firstCoefficient⟩,
      ⟨second, secondCoefficient⟩⟩
    exact P.fieldQuadraticIndexedCrossPacketProgram_run
      polarRows first firstCoefficient
        second secondCoefficient
  have hpredicateEq :
      quadraticCrossPairPredicateProgram.run =
        (fun entry : (ℕ × ℕ) × (ℕ × ℕ) =>
          decide (entry.1.1 < entry.2.1)) :=
    funext hpredicate
  simp [fieldQuadraticWordPacketProgram,
    quadraticWordSelfPackets,
    quadraticWordCrossPackets,
    quadraticIndexedCoefficients, hcross]
  rw [hpredicateEq]

end SymPlGH.Statement
