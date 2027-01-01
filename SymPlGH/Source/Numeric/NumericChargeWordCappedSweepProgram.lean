module

public import SymPlGH.Source.Numeric.NumericChargeWordRoundProgram
public import SymPlGH.Source.Numeric.NumericPhysicalChargeWordRowsProgram
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListCartesian

/-!
# Source-paid capped symbolic charge-word sweep

The physical rotation row pays for one initial empty word per dart
and for one more iteration than the dart count. Each iteration runs
the root-aware, marker-length-capped word round. A supplied unary
state-size cap guards the complete repeated fold on malformed input;
exactness under a sufficient cap is a separate theorem.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_numericChargeWordCappedSweepProgram := natBitEncoding
abbrev NumericChargeWordCappedSweepProgram.U := unaryNatBitEncoding
open NumericChargeWordCappedSweepProgram
abbrev LN_numericChargeWordCappedSweepProgram := listBitEncoding N_numericChargeWordCappedSweepProgram
abbrev NumericChargeWordCappedSweepProgram.LLN := listBitEncoding LN_numericChargeWordCappedSweepProgram
abbrev NumericChargeWordCappedSweepProgram.Row := List ℕ × ℕ
abbrev Rows_numericChargeWordCappedSweepProgram := List Row
abbrev RowsEncoding_numericChargeWordCappedSweepProgram :=
  listBitEncoding (prodBitEncoding LN_numericChargeWordCappedSweepProgram N_numericChargeWordCappedSweepProgram)
abbrev NumericChargeWordCappedSweepProgram.Fixed := (Rows_numericChargeWordCappedSweepProgram × ℕ) × List ℕ
abbrev NumericChargeWordCappedSweepProgram.FixedEncoding :=
  prodBitEncoding (prodBitEncoding RowsEncoding_numericChargeWordCappedSweepProgram N_numericChargeWordCappedSweepProgram) LN_numericChargeWordCappedSweepProgram
abbrev NumericChargeWordCappedSweepProgram.State := Fixed × List (List ℕ)
abbrev NumericChargeWordCappedSweepProgram.StateEncoding :=
  prodBitEncoding FixedEncoding LLN

/-- The retained physical rows, root and marker row together with
the current dart-indexed word table. -/
abbrev NumericChargeWordSweepState := State

/-- Exact bit encoding of the complete symbolic sweep state. -/
noncomputable def numericChargeWordSweepStateEncoding :
    BitEncoding NumericChargeWordSweepState := StateEncoding
abbrev NumericChargeWordCappedSweepProgram.Header := (List ℕ × List ℕ) × ℕ
abbrev NumericChargeWordCappedSweepProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN_numericChargeWordCappedSweepProgram LN_numericChargeWordCappedSweepProgram) N_numericChargeWordCappedSweepProgram
abbrev NumericChargeWordCappedSweepProgram.SourceInput := Header × List ℕ
abbrev NumericChargeWordCappedSweepProgram.SourceEncoding :=
  prodBitEncoding HeaderEncoding LN_numericChargeWordCappedSweepProgram

/-- One simultaneous word-table update; the physical marker entry
counts an iteration and is otherwise ignored. -/
noncomputable def numericChargeWordMarkerStepProgram :
    Program (State × ℕ) State
      (prodBitEncoding StateEncoding N_numericChargeWordCappedSweepProgram) StateEncoding := by
  let state : Program _ _ (prodBitEncoding StateEncoding N_numericChargeWordCappedSweepProgram)
      StateEncoding :=
    projectFirst StateEncoding N_numericChargeWordCappedSweepProgram
  let fixed : Program _ _ (prodBitEncoding StateEncoding N_numericChargeWordCappedSweepProgram)
      FixedEncoding :=
    (projectFirst FixedEncoding LLN).comp state
  let table : Program _ _ (prodBitEncoding StateEncoding N_numericChargeWordCappedSweepProgram)
      LLN :=
    (projectSecond FixedEncoding LLN).comp state
  let rowsAndRoot : Program _ _ (prodBitEncoding StateEncoding N_numericChargeWordCappedSweepProgram)
      (prodBitEncoding RowsEncoding_numericChargeWordCappedSweepProgram N_numericChargeWordCappedSweepProgram) :=
    (projectFirst (prodBitEncoding RowsEncoding_numericChargeWordCappedSweepProgram N_numericChargeWordCappedSweepProgram) LN_numericChargeWordCappedSweepProgram).comp fixed
  let rows : Program _ _ (prodBitEncoding StateEncoding N_numericChargeWordCappedSweepProgram)
      RowsEncoding_numericChargeWordCappedSweepProgram :=
    (projectFirst RowsEncoding_numericChargeWordCappedSweepProgram N_numericChargeWordCappedSweepProgram).comp rowsAndRoot
  let root : Program _ _ (prodBitEncoding StateEncoding N_numericChargeWordCappedSweepProgram)
      N_numericChargeWordCappedSweepProgram :=
    (projectSecond RowsEncoding_numericChargeWordCappedSweepProgram N_numericChargeWordCappedSweepProgram).comp rowsAndRoot
  let markers : Program _ _ (prodBitEncoding StateEncoding N_numericChargeWordCappedSweepProgram)
      LN_numericChargeWordCappedSweepProgram :=
    (projectSecond (prodBitEncoding RowsEncoding_numericChargeWordCappedSweepProgram N_numericChargeWordCappedSweepProgram) LN_numericChargeWordCappedSweepProgram).comp fixed
  let nextTable : Program _ _ (prodBitEncoding StateEncoding N_numericChargeWordCappedSweepProgram)
      LLN :=
    numericChargeWordRoundProgram.comp
      (((table.fanout root).fanout markers).fanout rows)
  exact fixed.fanout nextTable

/-- One marker step of the capped sweep replaces the table by one charge word round. -/
@[simp] theorem numericChargeWordMarkerStepProgram_run
    (rows : Rows_numericChargeWordCappedSweepProgram) (root : ℕ) (markers : List ℕ)
    (table : List (List ℕ)) (marker : ℕ) :
    numericChargeWordMarkerStepProgram.run
      ((((rows, root), markers), table), marker) =
    (((rows, root), markers),
      numericChargeWordRoundProgram.run
        (((table, root), markers), rows)) := by
  simp [numericChargeWordMarkerStepProgram]

/-- A total standard-TM2 guarded iteration. The cap is encoded in
unary and checked after every complete table update. -/
noncomputable def numericChargeWordCappedFoldProgram :
    Program ((ℕ × State) × List ℕ) (ℕ × State)
      (prodBitEncoding
        (cappedThreadStateEncoding StateEncoding) LN_numericChargeWordCappedSweepProgram)
      (cappedThreadStateEncoding StateEncoding) :=
  cappedThreadFold StateEncoding N_numericChargeWordCappedSweepProgram
    numericChargeWordMarkerStepProgram
    ((([], 0), []), [])

abbrev PublicInput := ℕ × SourceInput
abbrev PublicEncoding :=
  prodBitEncoding U SourceEncoding

/-- The physical empty-word table used before the first round. -/
noncomputable def numericPhysicalChargeWordInitialState
    (pairings selected : List ℕ) (root : ℕ)
    (rotation : List ℕ) : NumericChargeWordSweepState :=
  (((numericPhysicalChargeWordRowsProgram.run
      (((pairings, selected), root), rotation), root), rotation),
    rotation.map fun _ => [])

/-- Print a capped symbolic word table from a unary size cap and
physical pairing, selected-dart, root and rotation tables. -/
noncomputable def numericPhysicalChargeWordCappedSweepProgram :
    Program PublicInput (List (List ℕ))
      PublicEncoding LLN := by
  let source : Program _ _ PublicEncoding SourceEncoding :=
    projectSecond U SourceEncoding
  let cap : Program _ _ PublicEncoding U :=
    projectFirst U SourceEncoding
  let header : Program _ _ PublicEncoding HeaderEncoding :=
    (projectFirst HeaderEncoding LN_numericChargeWordCappedSweepProgram).comp source
  let root : Program _ _ PublicEncoding N_numericChargeWordCappedSweepProgram :=
    (projectSecond (prodBitEncoding LN_numericChargeWordCappedSweepProgram LN_numericChargeWordCappedSweepProgram) N_numericChargeWordCappedSweepProgram).comp header
  let rotation : Program _ _ PublicEncoding LN_numericChargeWordCappedSweepProgram :=
    (projectSecond HeaderEncoding LN_numericChargeWordCappedSweepProgram).comp source
  let rows : Program _ _ PublicEncoding RowsEncoding_numericChargeWordCappedSweepProgram :=
    numericPhysicalChargeWordRowsProgram.comp source
  let initialTable : Program _ _ PublicEncoding LLN :=
    (mapFramedList (constant N_numericChargeWordCappedSweepProgram LN_numericChargeWordCappedSweepProgram [])).comp rotation
  let fixed : Program _ _ PublicEncoding FixedEncoding :=
    (rows.fanout root).fanout rotation
  let initial : Program _ _ PublicEncoding StateEncoding :=
    fixed.fanout initialTable
  let zero : Program _ _ PublicEncoding N_numericChargeWordCappedSweepProgram :=
    constant PublicEncoding N_numericChargeWordCappedSweepProgram 0
  let rounds : Program _ _ PublicEncoding LN_numericChargeWordCappedSweepProgram :=
    (appendSingletonFramedList N_numericChargeWordCappedSweepProgram).comp (rotation.fanout zero)
  let folded : Program _ _ PublicEncoding
      (cappedThreadStateEncoding StateEncoding) :=
    numericChargeWordCappedFoldProgram.comp
      ((cap.fanout initial).fanout rounds)
  let finalState : Program _ _ PublicEncoding StateEncoding :=
    (projectSecond U StateEncoding).comp folded
  exact (projectSecond FixedEncoding LLN).comp finalState

/-- The capped sweep folds the charge word rounds over the physical rows. -/
@[simp] theorem numericPhysicalChargeWordCappedSweepProgram_run
    (cap : ℕ) (pairings selected : List ℕ)
    (root : ℕ) (rotation : List ℕ) :
    numericPhysicalChargeWordCappedSweepProgram.run
      (cap, (((pairings, selected), root), rotation)) =
    ((numericChargeWordCappedFoldProgram.run
      ((cap,
        (((numericPhysicalChargeWordRowsProgram.run
            (((pairings, selected), root), rotation),
          root), rotation),
          rotation.map fun _ => [])),
        rotation ++ [0])).2).2 := by
  rfl

end SymPlGH.Source
