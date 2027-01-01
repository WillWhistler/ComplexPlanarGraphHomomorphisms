module

public import SymPlGH.Hardness.Sorted.Writer.Geometry
public import SymPlGH.Problem.Planar.PlanarPottsDartExpansionNumericProgram
public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumNumericTables

/-!
# The numeric printer of the graph writer

The written code (`writerCode`) as a proof-free numeric code, read from the
numeric rotation and pairing tables of the rotation system and the list of
edge labels (`writerNumeric`, `writerNumeric_tables`), printed by a
polynomial-time program (`writerNumericProgram`). The rows of the equalities
and of the rotation identities are those of the Potts dart expansion with
other labels.
-/

@[expose] public section

namespace SymPlGH.Hardness.Sorted.Writer

open SymPlGH.Statement SymPlGH.Source
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.Potts

abbrev N_numeric := natBitEncoding
abbrev NL_numeric := listBitEncoding N_numeric
abbrev Tables_numeric := prodBitEncoding NL_numeric NL_numeric
abbrev Entry_numeric := prodBitEncoding Tables_numeric (prodBitEncoding N_numeric N_numeric)
abbrev NR_numeric := numericRowBitEncoding

/-- Numeric equality row of a dart. -/
def numEqRow (c : ℕ) (tables : List ℕ × List ℕ) (d : ℕ) : NumericRow :=
  (c, [d, 2 * tables.1.length + d, tables.1.length + numericPreviousDart tables d])

/-- Numeric label row of the edge `e` with label `l`. -/
def numLabRow (tables : List ℕ × List ℕ) (e l : ℕ) : NumericRow :=
  (l, [3 * tables.1.length + (2 * e + 1), 3 * tables.1.length + 2 * e])

/-- Numeric identity row joining tail and head. -/
def numRotRow (c : ℕ) (tables : List ℕ × List ℕ) (d : ℕ) : NumericRow :=
  (c, [d, tables.1.length + d])

/-- Numeric identity row joining interaction and label edges. -/
def numIntRow (c : ℕ) (tables : List ℕ × List ℕ) (d : ℕ) : NumericRow :=
  (c, [2 * tables.1.length + d, 3 * tables.1.length + d])

/-- The numeric written code. -/
def writerNumeric (eqL idL : ℕ) (tables : List ℕ × List ℕ) (labs : List ℕ) : NumericCode :=
  (4 * tables.1.length,
    ((List.range tables.1.length).map (numEqRow eqL tables) ++ labs.mapIdx (numLabRow tables),
      (List.range tables.1.length).map (numRotRow idL tables) ++
        (List.range tables.1.length).map (numIntRow idL tables)))

variable {m : ℕ} (rot : Equiv.Perm (Fin (2 * m)))

/-- The rotation table of a dart map has `2 m` entries. -/
theorem rawPottsTables_dartMap_length : (rawPottsTables (dartMap rot)).1.length = 2 * m := by
  simp [rawPottsTables, dartMap]

/-- The numeric previous dart is the inverse rotation. -/
theorem numericPreviousDart_dartMap (d : Fin (2 * m)) :
    numericPreviousDart (rawPottsTables (dartMap rot)) d.val = (rot.symm d).val := by
  have hnodup : (rawPottsTables (dartMap rot)).1.Nodup := by
    change (List.ofFn (fun dart : Fin (2 * m) => (rot dart).val)).Nodup
    rw [List.nodup_ofFn]
    intro a c h
    exact rot.injective (Fin.ext h)
  have hindex := List.get_idxOf hnodup
    (⟨(rot.symm d).val, by simp [rawPottsTables, dartMap]⟩ :
      Fin (rawPottsTables (dartMap rot)).1.length)
  simpa [numericPreviousDart, rawPottsTables, dartMap] using hindex

/-- A map over `range n` is the list of a tuple. -/
theorem map_range_fin {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- The numeric printer applied to the tables of a rotation gives the numeric form of the written
    code. -/
theorem writerNumeric_tables (eqL idL : ℕ) (lab : Fin m → ℕ) :
    writerNumeric eqL idL (rawPottsTables (dartMap rot)) (List.ofFn lab) =
      (writerCode eqL idL rot lab).toNumeric := by
  have hn := rawPottsTables_dartMap_length rot
  simp only [writerNumeric, hn, RawCode.toNumeric, writerCode, List.map_append, List.map_ofFn]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · simp only
    congr 1
    · rw [map_range_fin]
      congr 1
      funext d
      simp [numEqRow, eqRow, Row.toNumeric, hn, numericPreviousDart_dartMap, tailE, interE, headE]
    · rw [List.mapIdx_eq_ofFn]
      simp only [List.length_ofFn]
      congr 1
      funext e
      simp [numLabRow, labRow, Row.toNumeric, hn, sideE]
  · simp only
    congr 1
    · rw [map_range_fin]
      congr 1
      funext d
      simp [numRotRow, rotRow, Row.toNumeric, hn, tailE, headE]
    · rw [map_range_fin]
      congr 1
      funext d
      simp [numIntRow, intRow, Row.toNumeric, hn, interE, sideE]

/-! ## The program -/

/-- The value of an indexed entry. -/
noncomputable def entryValueProgram : Program ((List ℕ × List ℕ) × (ℕ × ℕ)) ℕ Entry_numeric N_numeric :=
  (projectSecond N_numeric N_numeric).comp (projectSecond Tables_numeric (prodBitEncoding N_numeric N_numeric))

/-- `3 n` from the entry context. -/
noncomputable def entryTripleCountProgram : Program ((List ℕ × List ℕ) × (ℕ × ℕ)) ℕ Entry_numeric N_numeric :=
  add.comp ((numericDoubleProgram.comp numericEntryCountProgram).fanout numericEntryCountProgram)

/-- The program returns three times the number of darts. -/
theorem entryTripleCountProgram_run (tables : List ℕ × List ℕ) (i v : ℕ) :
    entryTripleCountProgram.run (tables, (i, v)) = 3 * tables.1.length := by
  simp [entryTripleCountProgram, numericEntryCountProgram, numericRotationTableProgram,
    numericEntryTablesProgram]
  omega

/-- The program printing, from the entry context, the numeric form of the row `eqRow` of the written code. -/
noncomputable def eqRowProgram (c : ℕ) :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ)) NumericRow Entry_numeric NR_numeric := by
  let ports := numericTriplePortsProgram.comp
    (numericEntryDartProgram.fanout (numericEntryInteractionProgram.fanout numericEntryHeadProgram))
  exact ((constant Entry_numeric N_numeric c).fanout ports).transport
    (fun input => numEqRow c input.1 input.2.1)
    (by
      intro input
      rcases input with ⟨tables, dart, value⟩
      simp [ports, numEqRow, numericEntryInteractionProgram, numericEntryHeadProgram,
        numericEntryCountProgram, numericEntryDartProgram, numericEntryTablesProgram,
        numericRotationTableProgram, numericPreviousDart])

/-- The program printing, from the entry context, the numeric form of the row `rotRow` of the written code. -/
noncomputable def rotRowProgram (c : ℕ) :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ)) NumericRow Entry_numeric NR_numeric := by
  let head := add.comp (numericEntryCountProgram.fanout numericEntryDartProgram)
  let ports := numericPairPortsProgram.comp (numericEntryDartProgram.fanout head)
  exact ((constant Entry_numeric N_numeric c).fanout ports).transport
    (fun input => numRotRow c input.1 input.2.1)
    (by
      intro input
      rcases input with ⟨tables, dart, value⟩
      simp [head, ports, numRotRow, numericEntryCountProgram, numericEntryDartProgram,
        numericEntryTablesProgram, numericRotationTableProgram])

/-- The program printing, from the entry context, the numeric form of the row `intRow` of the written code. -/
noncomputable def intRowProgram (c : ℕ) :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ)) NumericRow Entry_numeric NR_numeric := by
  let side := add.comp (entryTripleCountProgram.fanout numericEntryDartProgram)
  let ports := numericPairPortsProgram.comp (numericEntryInteractionProgram.fanout side)
  exact ((constant Entry_numeric N_numeric c).fanout ports).transport
    (fun input => numIntRow c input.1 input.2.1)
    (by
      intro input
      rcases input with ⟨tables, dart, value⟩
      simp [side, ports, numIntRow, entryTripleCountProgram_run, numericEntryInteractionProgram,
        numericEntryCountProgram, numericEntryDartProgram, numericEntryTablesProgram,
        numericRotationTableProgram])

/-- The program printing, from the entry context, the numeric form of the row `labRow` of the written code. -/
noncomputable def labRowProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ)) NumericRow Entry_numeric NR_numeric := by
  let twice := numericDoubleProgram.comp numericEntryDartProgram
  let first := add.comp (entryTripleCountProgram.fanout (successor.comp twice))
  let second := add.comp (entryTripleCountProgram.fanout twice)
  let ports := numericPairPortsProgram.comp (first.fanout second)
  exact (entryValueProgram.fanout ports).transport
    (fun input => numLabRow input.1 input.2.1 input.2.2)
    (by
      intro input
      rcases input with ⟨tables, e, l⟩
      simp [twice, first, second, ports, numLabRow, entryTripleCountProgram_run,
        entryValueProgram, numericEntryDartProgram])

/-- Map an indexed row client over the darts of the rotation table. -/
noncomputable def dartRowsProgram
    (client : Program ((List ℕ × List ℕ) × (ℕ × ℕ)) NumericRow Entry_numeric NR_numeric) :
    Program (List ℕ × List ℕ) (List NumericRow) Tables_numeric (listBitEncoding NR_numeric) :=
  (indexedRetainedWordRow client).comp ((Program.identity Tables_numeric).fanout numericRotationTableProgram)

/-- An indexed map that ignores the entries is a map over the range. -/
theorem mapIdx_ignore {α β : Type} (entries : List α) (function : ℕ → β) :
    (entries.mapIdx fun index _ => function index) = (List.range entries.length).map function := by
  rw [List.mapIdx_eq_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- The dart-row program maps the client over the dart range. -/
theorem dartRowsProgram_run
    (client : Program ((List ℕ × List ℕ) × (ℕ × ℕ)) NumericRow Entry_numeric NR_numeric)
    (f : (List ℕ × List ℕ) → ℕ → NumericRow) (hf : ∀ t i v, client.run (t, (i, v)) = f t i)
    (tables : List ℕ × List ℕ) :
    (dartRowsProgram client).run tables = (List.range tables.1.length).map (f tables) := by
  simp only [dartRowsProgram, Program.comp_run, Program.fanout_run, Program.identity_run,
    numericRotationTableProgram, projectFirst_run, indexedRetainedWordRow_run, hf]
  exact mapIdx_ignore tables.1 (f tables)

/-- **The numeric printer** of the written code. -/
noncomputable def writerNumericProgram (eqL idL : ℕ) :
    Program ((List ℕ × List ℕ) × List ℕ) NumericCode (prodBitEncoding Tables_numeric NL_numeric)
      numericCodeBitEncoding := by
  let tables := projectFirst Tables_numeric NL_numeric
  let count := (lengthFramedList N_numeric).comp (numericRotationTableProgram.comp tables)
  let four := add.comp ((numericDoubleProgram.comp count).fanout (numericDoubleProgram.comp count))
  let eqRows := (dartRowsProgram (eqRowProgram eqL)).comp tables
  let labRows := indexedRetainedWordRow labRowProgram
  let rotRows := (dartRowsProgram (rotRowProgram idL)).comp tables
  let intRows := (dartRowsProgram (intRowProgram idL)).comp tables
  let left := (appendFramedList NR_numeric).comp (eqRows.fanout labRows)
  let right := (appendFramedList NR_numeric).comp (rotRows.fanout intRows)
  exact (four.fanout (left.fanout right)).transport
    (fun input => writerNumeric eqL idL input.1 input.2)
    (by
      intro input
      rcases input with ⟨tabs, labs⟩
      simp only [four, count, left, right, eqRows, labRows, rotRows, intRows, tables,
        Program.comp_run, Program.fanout_run, projectFirst_run, lengthFramedList_run,
        numericRotationTableProgram, numericDoubleProgram_run, add_run, appendFramedList_run,
        indexedRetainedWordRow_run, writerNumeric]
      rw [dartRowsProgram_run _ (numEqRow eqL) (fun _ _ _ => rfl),
        dartRowsProgram_run _ (numRotRow idL) (fun _ _ _ => rfl),
        dartRowsProgram_run _ (numIntRow idL) (fun _ _ _ => rfl)]
      congr 1
      omega)

/-- The program computes the numeric written code. -/
@[simp] theorem writerNumericProgram_run (eqL idL : ℕ) (input : (List ℕ × List ℕ) × List ℕ) :
    (writerNumericProgram eqL idL).run input = writerNumeric eqL idL input.1 input.2 := rfl

end SymPlGH.Hardness.Sorted.Writer
