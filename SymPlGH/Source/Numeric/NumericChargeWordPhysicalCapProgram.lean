module

public import SymPlGH.Source.Numeric.NumericChargeWordStateSize
public import SymPlGH.Complexity.Structured.FixedNaturalPolynomialEval
public import SymPlGH.Complexity.Structured.PhysicalEncodingSize

/-!
# A source-computable cap for the symbolic charge-word sweep

The physical input first prints its complete initial sweep state.
Its literal encoded size is then raised to a fixed fourth power in
unary. This cap pays for every bounded intermediate word table while
the fixed rows, root, and rotation data remain in the state.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_numericChargeWordPhysicalCapProgram := natBitEncoding
abbrev U_numericChargeWordPhysicalCapProgram := unaryNatBitEncoding
abbrev LN_numericChargeWordPhysicalCapProgram := listBitEncoding N_numericChargeWordPhysicalCapProgram
abbrev NumericChargeWordPhysicalCapProgram.LLN := listBitEncoding LN_numericChargeWordPhysicalCapProgram
open NumericChargeWordPhysicalCapProgram
abbrev RowsEncoding_numericChargeWordPhysicalCapProgram :=
  listBitEncoding (prodBitEncoding LN_numericChargeWordPhysicalCapProgram N_numericChargeWordPhysicalCapProgram)
private abbrev FixedEncoding :=
  prodBitEncoding (prodBitEncoding RowsEncoding_numericChargeWordPhysicalCapProgram N_numericChargeWordPhysicalCapProgram) LN_numericChargeWordPhysicalCapProgram
noncomputable abbrev NumericChargeWordPhysicalCapProgram.StateEncoding :=
  numericChargeWordSweepStateEncoding
abbrev NumericChargeWordPhysicalCapProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN_numericChargeWordPhysicalCapProgram LN_numericChargeWordPhysicalCapProgram) N_numericChargeWordPhysicalCapProgram
abbrev InputEncoding_numericChargeWordPhysicalCapProgram :=
  prodBitEncoding HeaderEncoding LN_numericChargeWordPhysicalCapProgram
abbrev NumericChargeWordPhysicalCapProgram.Input := ((List ℕ × List ℕ) × ℕ) × List ℕ

/-- Costed construction of the exact initial state from the public
numeric pairing, selected-dart, root, and rotation tables. -/
noncomputable def numericPhysicalChargeWordInitialStateProgram :
    Program Input NumericChargeWordSweepState
      InputEncoding_numericChargeWordPhysicalCapProgram StateEncoding := by
  let header : Program _ _ InputEncoding_numericChargeWordPhysicalCapProgram HeaderEncoding :=
    projectFirst HeaderEncoding LN_numericChargeWordPhysicalCapProgram
  let root : Program _ _ InputEncoding_numericChargeWordPhysicalCapProgram N_numericChargeWordPhysicalCapProgram :=
    (projectSecond (prodBitEncoding LN_numericChargeWordPhysicalCapProgram LN_numericChargeWordPhysicalCapProgram) N_numericChargeWordPhysicalCapProgram).comp header
  let rotation : Program _ _ InputEncoding_numericChargeWordPhysicalCapProgram LN_numericChargeWordPhysicalCapProgram :=
    projectSecond HeaderEncoding LN_numericChargeWordPhysicalCapProgram
  let rows : Program _ _ InputEncoding_numericChargeWordPhysicalCapProgram RowsEncoding_numericChargeWordPhysicalCapProgram :=
    numericPhysicalChargeWordRowsProgram
  let emptyTable : Program _ _ InputEncoding_numericChargeWordPhysicalCapProgram LLN :=
    (mapFramedList (constant N_numericChargeWordPhysicalCapProgram LN_numericChargeWordPhysicalCapProgram [])).comp rotation
  exact ((rows.fanout root).fanout rotation).fanout emptyTable

/-- Running `numericPhysicalChargeWordInitialStateProgram` on `(((pairings, selected), root),
    rotation)` returns `numericPhysicalChargeWordInitialState pairings selected root rotation`. -/
@[simp] theorem numericPhysicalChargeWordInitialStateProgram_run
    (pairings selected : List ℕ) (root : ℕ)
    (rotation : List ℕ) :
    numericPhysicalChargeWordInitialStateProgram.run
      (((pairings, selected), root), rotation) =
    numericPhysicalChargeWordInitialState
      pairings selected root rotation := by
  simp [numericPhysicalChargeWordInitialStateProgram,
    numericPhysicalChargeWordInitialState]
  have hconstant :
      (constant N_numericChargeWordPhysicalCapProgram LN_numericChargeWordPhysicalCapProgram ([] : List ℕ)).run =
        (fun _ : ℕ => ([] : List ℕ)) := by
    funext value
    exact constant_run N_numericChargeWordPhysicalCapProgram LN_numericChargeWordPhysicalCapProgram [] value
  rw [hconstant]
  simp

/-- One fixed polynomial bounds every genuine intermediate state
from the complete initial physical state size. -/
noncomputable def numericChargeWordStateCapPolynomial : Polynomial ℕ :=
  Polynomial.C 21 * (Polynomial.X + 1) ^ 4

/-- The state cap polynomial is `21 (size + 1) ^ 4`. -/
@[simp] theorem numericChargeWordStateCapPolynomial_eval
    (size : ℕ) :
    numericChargeWordStateCapPolynomial.eval size =
      21 * (size + 1) ^ 4 := by
  simp [numericChargeWordStateCapPolynomial]

/-- Standard TM2 printing a unary state-size cap from the public
physical source alone. -/
noncomputable def numericPhysicalChargeWordCapProgram :
    Program Input ℕ InputEncoding_numericChargeWordPhysicalCapProgram U_numericChargeWordPhysicalCapProgram :=
  (fixedNaturalPolynomialEval numericChargeWordStateCapPolynomial).comp
    ((physicalEncodingSizeUnary StateEncoding).comp
      numericPhysicalChargeWordInitialStateProgram)

/-- The sweep cap is 21 times the fourth power of the encoded initial state size plus one. -/
@[simp] theorem numericPhysicalChargeWordCapProgram_run
    (pairings selected : List ℕ) (root : ℕ)
    (rotation : List ℕ) :
    numericPhysicalChargeWordCapProgram.run
      (((pairings, selected), root), rotation) =
      21 * (numericChargeWordSweepStateEncoding.size
        (numericPhysicalChargeWordInitialState
          pairings selected root rotation) + 1) ^ 4 := by
  simp [numericPhysicalChargeWordCapProgram]

/-- A total source-paid symbolic sweep, with the cap calculated by
the machine from its own physical input. -/
noncomputable def numericPhysicalChargeWordSweepProgram :
    Program Input (List (List ℕ)) InputEncoding_numericChargeWordPhysicalCapProgram LLN :=
  numericPhysicalChargeWordCappedSweepProgram.comp
    (numericPhysicalChargeWordCapProgram.fanout
      (Program.identity InputEncoding_numericChargeWordPhysicalCapProgram))

/-- The physical charge word sweep is the capped sweep with the computed cap. -/
@[simp] theorem numericPhysicalChargeWordSweepProgram_run
    (pairings selected : List ℕ) (root : ℕ)
    (rotation : List ℕ) :
    numericPhysicalChargeWordSweepProgram.run
      (((pairings, selected), root), rotation) =
      numericPhysicalChargeWordCappedSweepProgram.run
        (numericPhysicalChargeWordCapProgram.run
          (((pairings, selected), root), rotation),
          (((pairings, selected), root), rotation)) := by
  rfl

end SymPlGH.Source
