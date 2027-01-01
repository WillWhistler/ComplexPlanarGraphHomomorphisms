module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicNetworkSmithPacket
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetAllPairIndicesProgram
public import SymPlGH.Bridge.Presented.PresentedQuadraticSmithPhaseTableProgram
public import SymPlGH.Statement.FieldInverseProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.OptionMapWithRetained

/-!
# Paid quadratic phase table on generic Smith generators

For one printed Smith coset and an ambient fixed-field quadratic
coordinate table, the four-word coset printer supplies the offset,
its two single-generator translates, and its double translate. Each
word is evaluated by the fixed-modulus field machine.
Division by the base phase produces normalized generator phases and
polarization entries, retaining the even-order phase information.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith

abbrev N_presentedQuadraticFixedCyclicCosetPhaseTriples := natBitEncoding
abbrev NL_presentedQuadraticFixedCyclicCosetPhaseTriples := listBitEncoding N_presentedQuadraticFixedCyclicCosetPhaseTriples
abbrev NLL_presentedQuadraticFixedCyclicCosetPhaseTriples := listBitEncoding NL_presentedQuadraticFixedCyclicCosetPhaseTriples
abbrev Pair_presentedQuadraticFixedCyclicCosetPhaseTriples := prodBitEncoding N_presentedQuadraticFixedCyclicCosetPhaseTriples N_presentedQuadraticFixedCyclicCosetPhaseTriples
abbrev Pairs_presentedQuadraticFixedCyclicCosetPhaseTriples := listBitEncoding Pair_presentedQuadraticFixedCyclicCosetPhaseTriples
noncomputable abbrev PresentedQuadraticFixedCyclicCosetPhaseTriples.Table {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (listBitEncoding P.bitEncoding)
    (listBitEncoding (listBitEncoding P.bitEncoding))
open PresentedQuadraticFixedCyclicCosetPhaseTriples
noncomputable abbrev Triple_presentedQuadraticFixedCyclicCosetPhaseTriples {d : ℕ} (P : Presentation d) :=
  prodBitEncoding P.bitEncoding
    (prodBitEncoding P.bitEncoding P.bitEncoding)
noncomputable abbrev Triples_presentedQuadraticFixedCyclicCosetPhaseTriples {d : ℕ} (P : Presentation d) :=
  listBitEncoding (Triple_presentedQuadraticFixedCyclicCosetPhaseTriples P)
noncomputable abbrev PresentedQuadraticFixedCyclicCosetPhaseTriples.CosetTable {d : ℕ} (P : Presentation d) :=
  prodBitEncoding cosetEncoding (Table P)
noncomputable abbrev PairSource {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (CosetTable P) Pair_presentedQuadraticFixedCyclicCosetPhaseTriples
abbrev FlatWords :=
  prodBitEncoding NL_presentedQuadraticFixedCyclicCosetPhaseTriples (prodBitEncoding NL_presentedQuadraticFixedCyclicCosetPhaseTriples (prodBitEncoding NL_presentedQuadraticFixedCyclicCosetPhaseTriples NL_presentedQuadraticFixedCyclicCosetPhaseTriples))

variable {d : ℕ} (P : Presentation d) (modulus : ℕ)

/-- Four exact field evaluations from a physical Smith pair packet.
The normalized phase triple is ordered as sum, first, second. -/
noncomputable def fixedCyclicCosetPairPhaseTripleProgram :
    Program
      ((CosetWord × (List P.K × List (List P.K))) × (ℕ × ℕ))
      (P.K × (P.K × P.K))
      (PairSource P) (Triple_presentedQuadraticFixedCyclicCosetPhaseTriples P) := by
  let I := PairSource P
  let context : Program _ (CosetWord × (List P.K × List (List P.K)))
      I (CosetTable P) := projectFirst (CosetTable P) Pair_presentedQuadraticFixedCyclicCosetPhaseTriples
  let pair : Program _ (ℕ × ℕ) I Pair_presentedQuadraticFixedCyclicCosetPhaseTriples :=
    projectSecond (CosetTable P) Pair_presentedQuadraticFixedCyclicCosetPhaseTriples
  let coset : Program _ CosetWord I cosetEncoding :=
    (projectFirst cosetEncoding (Table P)).comp context
  let table : Program _ (List P.K × List (List P.K))
      I (Table P) :=
    (projectSecond cosetEncoding (Table P)).comp context
  let words : Program _
      (List ℕ × (List ℕ × (List ℕ × List ℕ)))
      I FlatWords :=
    (cosetGeneratorPairFlatPacketProgram modulus).comp
      (coset.fanout pair)
  let baseWord : Program _ (List ℕ) I NL_presentedQuadraticFixedCyclicCosetPhaseTriples :=
    (projectFirst NL_presentedQuadraticFixedCyclicCosetPhaseTriples
      (prodBitEncoding NL_presentedQuadraticFixedCyclicCosetPhaseTriples (prodBitEncoding NL_presentedQuadraticFixedCyclicCosetPhaseTriples NL_presentedQuadraticFixedCyclicCosetPhaseTriples))).comp words
  let rest : Program _ (List ℕ × (List ℕ × List ℕ)) I
      (prodBitEncoding NL_presentedQuadraticFixedCyclicCosetPhaseTriples (prodBitEncoding NL_presentedQuadraticFixedCyclicCosetPhaseTriples NL_presentedQuadraticFixedCyclicCosetPhaseTriples)) :=
    (projectSecond NL_presentedQuadraticFixedCyclicCosetPhaseTriples
      (prodBitEncoding NL_presentedQuadraticFixedCyclicCosetPhaseTriples (prodBitEncoding NL_presentedQuadraticFixedCyclicCosetPhaseTriples NL_presentedQuadraticFixedCyclicCosetPhaseTriples))).comp words
  let sumWord : Program _ (List ℕ) I NL_presentedQuadraticFixedCyclicCosetPhaseTriples :=
    (projectFirst NL_presentedQuadraticFixedCyclicCosetPhaseTriples (prodBitEncoding NL_presentedQuadraticFixedCyclicCosetPhaseTriples NL_presentedQuadraticFixedCyclicCosetPhaseTriples)).comp rest
  let singles : Program _ (List ℕ × List ℕ) I
      (prodBitEncoding NL_presentedQuadraticFixedCyclicCosetPhaseTriples NL_presentedQuadraticFixedCyclicCosetPhaseTriples) :=
    (projectSecond NL_presentedQuadraticFixedCyclicCosetPhaseTriples (prodBitEncoding NL_presentedQuadraticFixedCyclicCosetPhaseTriples NL_presentedQuadraticFixedCyclicCosetPhaseTriples)).comp rest
  let firstWord : Program _ (List ℕ) I NL_presentedQuadraticFixedCyclicCosetPhaseTriples :=
    (projectFirst NL_presentedQuadraticFixedCyclicCosetPhaseTriples NL_presentedQuadraticFixedCyclicCosetPhaseTriples).comp singles
  let secondWord : Program _ (List ℕ) I NL_presentedQuadraticFixedCyclicCosetPhaseTriples :=
    (projectSecond NL_presentedQuadraticFixedCyclicCosetPhaseTriples NL_presentedQuadraticFixedCyclicCosetPhaseTriples).comp singles
  let qBase : Program _ P.K I P.bitEncoding :=
    (P.fieldQuadraticCoefficientWordProgram modulus).comp
      (baseWord.fanout table)
  let qSum : Program _ P.K I P.bitEncoding :=
    (P.fieldQuadraticCoefficientWordProgram modulus).comp
      (sumWord.fanout table)
  let qFirst : Program _ P.K I P.bitEncoding :=
    (P.fieldQuadraticCoefficientWordProgram modulus).comp
      (firstWord.fanout table)
  let qSecond : Program _ P.K I P.bitEncoding :=
    (P.fieldQuadraticCoefficientWordProgram modulus).comp
      (secondWord.fanout table)
  let phaseSum := P.divisionProgram.comp (qSum.fanout qBase)
  let phaseFirst := P.divisionProgram.comp (qFirst.fanout qBase)
  let phaseSecond := P.divisionProgram.comp (qSecond.fanout qBase)
  exact phaseSum.fanout (phaseFirst.fanout phaseSecond)

/-- The pair phase triple program computes the phase triple of two generators. -/
@[simp] theorem fixedCyclicCosetPairPhaseTripleProgram_run
    (coset : CosetWord)
    (field : List P.K × List (List P.K))
    (first second : ℕ) :
    let words := (cosetGeneratorPairFlatPacketProgram modulus).run
      (coset, (first, second))
    let q := fun word : List ℕ =>
      (P.fieldQuadraticCoefficientWordProgram modulus).run
        (word, field)
    (fixedCyclicCosetPairPhaseTripleProgram P modulus).run
      ((coset, field), (first, second)) =
      (q words.2.1 / q words.1,
        (q words.2.2.1 / q words.1,
          q words.2.2.2 / q words.1)) := by
  simp [fixedCyclicCosetPairPhaseTripleProgram]

/-- Complete left-major square of paid phase triples for every
printed Smith generator pair. -/
noncomputable def fixedCyclicCosetAllPhaseTriplesProgram :
    Program (CosetWord × (List P.K × List (List P.K)))
      (List (P.K × (P.K × P.K)))
      (CosetTable P) (Triples_presentedQuadraticFixedCyclicCosetPhaseTriples P) := by
  let I := CosetTable P
  let coset : Program _ CosetWord I cosetEncoding :=
    projectFirst cosetEncoding (Table P)
  let pairs : Program _ (List (ℕ × ℕ)) I Pairs_presentedQuadraticFixedCyclicCosetPhaseTriples :=
    cosetAllGeneratorPairsProgram.comp coset
  exact (retainedWordRow
    (fixedCyclicCosetPairPhaseTripleProgram P modulus)).comp
      ((Program.identity I).fanout pairs)

/-- The phase triples program computes the phase triples of all generator pairs. -/
@[simp] theorem fixedCyclicCosetAllPhaseTriplesProgram_run
    (coset : CosetWord)
    (field : List P.K × List (List P.K)) :
    (fixedCyclicCosetAllPhaseTriplesProgram P modulus).run
      (coset, field) =
      (cosetAllGeneratorPairsProgram.run coset).map fun pair =>
        (fixedCyclicCosetPairPhaseTripleProgram P modulus).run
          ((coset, field), pair) := by
  simp [fixedCyclicCosetAllPhaseTriplesProgram]

/-- A coset with `k` generators has `k * k` phase triples. -/
@[simp] theorem fixedCyclicCosetAllPhaseTriplesProgram_length
    (coset : CosetWord)
    (field : List P.K × List (List P.K)) :
    ((fixedCyclicCosetAllPhaseTriplesProgram P modulus).run
      (coset, field)).length =
      coset.2.2.length * coset.2.2.length := by
  rw [fixedCyclicCosetAllPhaseTriplesProgram_run]
  simp

/-- Physical Smith generator rows and all computed phase triples
become a square polarization table plus the separate phase row. -/
noncomputable def fixedCyclicCosetFieldPhaseTableProgram :
    Program (CosetWord × (List P.K × List (List P.K)))
      (List (List P.K) × List P.K)
      (CosetTable P)
      (prodBitEncoding
        (listBitEncoding (listBitEncoding P.bitEncoding))
        (listBitEncoding P.bitEncoding)) := by
  let I := CosetTable P
  let coset : Program _ CosetWord I cosetEncoding :=
    projectFirst cosetEncoding (Table P)
  let tail : Program _ (List ℕ × List (List ℕ)) I
      (prodBitEncoding NL_presentedQuadraticFixedCyclicCosetPhaseTriples NLL_presentedQuadraticFixedCyclicCosetPhaseTriples) :=
    (projectSecond N_presentedQuadraticFixedCyclicCosetPhaseTriples (prodBitEncoding NL_presentedQuadraticFixedCyclicCosetPhaseTriples NLL_presentedQuadraticFixedCyclicCosetPhaseTriples)).comp coset
  let generators : Program _ (List (List ℕ)) I NLL_presentedQuadraticFixedCyclicCosetPhaseTriples :=
    (projectSecond NL_presentedQuadraticFixedCyclicCosetPhaseTriples NLL_presentedQuadraticFixedCyclicCosetPhaseTriples).comp tail
  let triples := fixedCyclicCosetAllPhaseTriplesProgram P modulus
  exact P.quadraticSmithPhaseTableProgram.comp
    (generators.fanout triples)

/-- The field phase table program computes the phase table of a coset. -/
@[simp] theorem fixedCyclicCosetFieldPhaseTableProgram_run
    (coset : CosetWord)
    (field : List P.K × List (List P.K)) :
    (fixedCyclicCosetFieldPhaseTableProgram P modulus).run
      (coset, field) =
      P.quadraticSmithPhaseTableProgram.run
        (coset.2.2,
          (fixedCyclicCosetAllPhaseTriplesProgram P modulus).run
            (coset, field)) := by
  simp [fixedCyclicCosetFieldPhaseTableProgram]

/-- The computed field table is square even when Smith prints
redundant generators. -/
theorem fixedCyclicCosetFieldPhaseTableProgram_shape
    (coset : CosetWord)
    (field : List P.K × List (List P.K)) :
    let output :=
      (fixedCyclicCosetFieldPhaseTableProgram P modulus).run
        (coset, field)
    output.1.length = coset.2.2.length ∧
      (∀ row ∈ output.1,
        row.length = coset.2.2.length) ∧
      output.2.length = coset.2.2.length := by
  rw [fixedCyclicCosetFieldPhaseTableProgram_run]
  exact P.quadraticSmithPhaseTableProgram_shape
    coset.2.2
    ((fixedCyclicCosetAllPhaseTriplesProgram P modulus).run
      (coset, field))
    (fixedCyclicCosetAllPhaseTriplesProgram_length
      P modulus coset field)

/-- From the generic sparse affine-quadratic input, print either
infeasibility or the exact Smith coset and its shifted field table.
The source field table is retained physically during the pair scan. -/
noncomputable def fixedCyclicQuadraticSmithFieldTableProgram
    (hpositive : 0 < modulus) :
    Program (FixedCyclicQuadraticNetworkWord P)
      (Option (CosetWord × (List (List P.K) × List P.K)))
      (fixedCyclicQuadraticNetworkEncoding P)
      (optionBitEncoding
        (prodBitEncoding cosetEncoding
          (prodBitEncoding
            (listBitEncoding (listBitEncoding P.bitEncoding))
            (listBitEncoding P.bitEncoding)))) := by
  let I := fixedCyclicQuadraticNetworkEncoding P
  let metadata : Program _
      (P.K × (List P.K × List (List P.K))) I
      (prodBitEncoding P.bitEncoding (Table P)) :=
    projectSecond sizedSystemEncoding
      (prodBitEncoding P.bitEncoding (Table P))
  let field : Program _ (List P.K × List (List P.K))
      I (Table P) :=
    (projectSecond P.bitEncoding (Table P)).comp metadata
  let support :=
    fixedCyclicQuadraticSupportProgram P modulus hpositive
  exact
    (mapOptionWithRetained
      (fixedCyclicCosetFieldPhaseTableProgram P modulus)
      (0, ([], []))).comp (support.fanout field)

/-- The Smith field table program computes the field phase table. -/
@[simp] theorem fixedCyclicQuadraticSmithFieldTableProgram_run
    (hpositive : 0 < modulus)
    (input : FixedCyclicQuadraticNetworkWord P) :
    (fixedCyclicQuadraticSmithFieldTableProgram P modulus
      hpositive).run input =
      ((cyclicSizedAllPositiveSolver modulus hpositive).solve.run
        input.1).map fun coset =>
          (coset,
            (fixedCyclicCosetFieldPhaseTableProgram P modulus).run
              (coset, input.2.2)) := by
  rcases input with ⟨system, ⟨scalar, field⟩⟩
  simp [fixedCyclicQuadraticSmithFieldTableProgram]

end SymPlGH.Bridge
