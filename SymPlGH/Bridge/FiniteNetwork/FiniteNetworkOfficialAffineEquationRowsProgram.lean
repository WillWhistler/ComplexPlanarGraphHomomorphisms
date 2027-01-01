module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialAffineTemplatesProgram
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineOccurrenceEquationRowProgram

/-!
# Official source-paid affine equation rows

For every official occurrence, this writer compiles each fixed numeric
equation template into optional physical wire terms. The nested output
keeps occurrence order and template order. Its complete source word is
the official planar input; the fixed palette table is compiled into
the program.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkOfficialAffineEquationRowsProgram := natBitEncoding
abbrev FiniteNetworkOfficialAffineEquationRowsProgram.Term := prodBitEncoding N_finiteNetworkOfficialAffineEquationRowsProgram N_finiteNetworkOfficialAffineEquationRowsProgram
open FiniteNetworkOfficialAffineEquationRowsProgram
abbrev FiniteNetworkOfficialAffineEquationRowsProgram.Terms := listBitEncoding Term
abbrev FiniteNetworkOfficialAffineEquationRowsProgram.Block := listBitEncoding Terms
abbrev FiniteNetworkOfficialAffineEquationRowsProgram.MaybeTerm := optionBitEncoding Term
abbrev PrintedRow := listBitEncoding MaybeTerm
abbrev PrintedBlock := listBitEncoding PrintedRow
abbrev FiniteNetworkOfficialAffineEquationRowsProgram.RawVertex := prodBitEncoding rawCodeBitEncoding N_finiteNetworkOfficialAffineEquationRowsProgram
abbrev RawVertexTerms := prodBitEncoding RawVertex Terms
abbrev FiniteNetworkOfficialAffineEquationRowsProgram.IndexedBlock := prodBitEncoding N_finiteNetworkOfficialAffineEquationRowsProgram Block
abbrev IndexedPrinted := prodBitEncoding N_finiteNetworkOfficialAffineEquationRowsProgram PrintedBlock
abbrev FiniteNetworkOfficialAffineEquationRowsProgram.RawIndexedBlock := prodBitEncoding rawCodeBitEncoding
  IndexedBlock

/-- Reassociate one retained raw code and occurrence number with a
single equation template, then apply the checked physical row writer. -/
noncomputable def rawAffineOccurrenceRowClient :
    Program ((RawCode × ℕ) × List (ℕ × ℕ))
      (List (Option (ℕ × ℕ)))
      RawVertexTerms PrintedRow := by
  let retained : Program _ (RawCode × ℕ)
      RawVertexTerms RawVertex :=
    projectFirst RawVertex Terms
  let code : Program _ RawCode RawVertexTerms rawCodeBitEncoding :=
    (projectFirst rawCodeBitEncoding N_finiteNetworkOfficialAffineEquationRowsProgram).comp retained
  let vertex : Program _ ℕ RawVertexTerms N_finiteNetworkOfficialAffineEquationRowsProgram :=
    (projectSecond rawCodeBitEncoding N_finiteNetworkOfficialAffineEquationRowsProgram).comp retained
  let terms : Program _ (List (ℕ × ℕ))
      RawVertexTerms Terms :=
    projectSecond RawVertex Terms
  exact rawAffineOccurrenceEquationRowProgram.comp
    (code.fanout (vertex.fanout terms))

/-- The occurrence row client computes the equation row of an occurrence. -/
@[simp] theorem rawAffineOccurrenceRowClient_run
    (code : RawCode) (vertex : ℕ)
    (terms : List (ℕ × ℕ)) :
    rawAffineOccurrenceRowClient.run ((code, vertex), terms) =
      rawAffineOccurrenceEquationRowProgram.run
        (code, (vertex, terms)) := by
  rfl

/-- Compile all fixed equation templates at one numbered occurrence. -/
noncomputable def rawAffineOccurrenceRowsProgram :
    Program (RawCode × (ℕ × List (List (ℕ × ℕ))))
      (ℕ × List (List (Option (ℕ × ℕ))))
      RawIndexedBlock IndexedPrinted := by
  let code : Program _ RawCode RawIndexedBlock
      rawCodeBitEncoding :=
    projectFirst rawCodeBitEncoding IndexedBlock
  let indexed : Program _ (ℕ × List (List (ℕ × ℕ)))
      RawIndexedBlock IndexedBlock :=
    projectSecond rawCodeBitEncoding IndexedBlock
  let vertex : Program _ ℕ RawIndexedBlock N_finiteNetworkOfficialAffineEquationRowsProgram :=
    (projectFirst N_finiteNetworkOfficialAffineEquationRowsProgram Block).comp indexed
  let rows : Program _ (List (List (ℕ × ℕ)))
      RawIndexedBlock Block :=
    (projectSecond N_finiteNetworkOfficialAffineEquationRowsProgram Block).comp indexed
  let retained : Program _ (RawCode × ℕ)
      RawIndexedBlock RawVertex :=
    code.fanout vertex
  let printed : Program _ (List (List (Option (ℕ × ℕ))))
      RawIndexedBlock PrintedBlock :=
    (retainedWordRow rawAffineOccurrenceRowClient).comp
      (retained.fanout rows)
  exact vertex.fanout printed

/-- The occurrence rows program computes the equation rows of an occurrence. -/
@[simp] theorem rawAffineOccurrenceRowsProgram_run
    (code : RawCode) (vertex : ℕ)
    (rows : List (List (ℕ × ℕ))) :
    rawAffineOccurrenceRowsProgram.run
        (code, (vertex, rows)) =
      (vertex, rows.map fun terms =>
        rawAffineOccurrenceEquationRowProgram.run
          (code, (vertex, terms))) := by
  simp [rawAffineOccurrenceRowsProgram,
    retainedWordRow_run, rawAffineOccurrenceRowClient_run]

/-- The complete fixed-palette source-paid affine equation-row
compiler on an official closed planar input. -/
noncomputable def finiteNetworkOfficialAffineEquationRowsProgram
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkFixedAffineTemplateTables) :
    Program (PlaneInput P)
      (List (ℕ × List (List (Option (ℕ × ℕ)))))
      (planeInputBitEncoding P)
      (listBitEncoding IndexedPrinted) := by
  let erase : Program (PlaneInput P) RawCode
      (planeInputBitEncoding P) rawCodeBitEncoding :=
    { run := Subtype.val
      outputSize := ClosedOfficialEncoding.planeInput_rawCode_outputSize P
      polytime := ClosedOfficialEncoding.planeInput_rawCode_polytime P }
  let templates : Program _
      (List (ℕ × List (List (ℕ × ℕ))))
      (planeInputBitEncoding P)
      (listBitEncoding IndexedBlock) :=
    finiteNetworkOfficialAffineTemplatesProgram P tables
  exact (retainedWordRow rawAffineOccurrenceRowsProgram).comp
    (erase.fanout templates)

/-- The equation rows program computes the equation rows of all vertices. -/
@[simp] theorem finiteNetworkOfficialAffineEquationRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkFixedAffineTemplateTables)
    (input : PlaneInput P) :
    (finiteNetworkOfficialAffineEquationRowsProgram P tables).run
      input =
      (closedRawLabelRows input.val).mapIdx fun vertex label =>
        (vertex,
          (finiteNetworkFixedAffineTemplateAt tables label).map
            fun terms => rawAffineOccurrenceEquationRowProgram.run
              (input.val, (vertex, terms))) := by
  rw [finiteNetworkOfficialAffineEquationRowsProgram,
    Program.comp_run, retainedWordRow_run]
  simp only [Program.fanout_run,
    finiteNetworkOfficialAffineTemplatesProgram_run]
  simp only [List.mapIdx_eq_ofFn, List.map_ofFn]
  congr 1

end SymPlGH.Bridge
