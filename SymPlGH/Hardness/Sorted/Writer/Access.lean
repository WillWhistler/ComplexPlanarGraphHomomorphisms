module

public import SymPlGH.Hardness.Sorted.Writer.Isolated
public import SymPlGH.Hardness.Sorted.Writer.Numeric
public import SymPlGH.Hardness.Sorted.FrameAccess
public import SymPlGH.Problem.ComputedRotationTableProgram
public import SymPlGH.Statement.LabelTableMachine
public import SymPlGH.Bridge.Challenge.ChallengeOfficialOutputEncoding
public import SymPlGH.Statement.FieldPowerProgram
public import SymPlGH.Bridge.PlanarHomFieldAnswerReverse
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Reduction.StructuredFiniteQueryRecodeValues
public import PlanarHom.LocalProgramBridge
public import PlanarHom.LocalUnaryRecode
public import PlanarHom.LocalListRecode
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# The graph writer

Lemma 21.5, Theorem 28.6 and Section 37: balanced plane
graphs over binary labels on the cube reduce to the plane Holant problem of every palette whose left
side holds the labels and the equality `eq3` and whose right side holds the identity binary
(`graphHolantWriter`). The query is the written code of the graph read from its computed rotation
(`writerCode`, `rotOf`); the answer is multiplied by `|colours|` for every isolated vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Writer

open SymPlGH.Statement SymPlGH.Bridge
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Boolean (Cube)
open SymPlGH.Medial
open scoped Classical

/-! ## Relabelling the written code -/

/-- Relabelling the written code is writing with relabelled labels. -/
theorem writerCode_mapLabels {m : ℕ} (eqL idL : ℕ) (rot : Equiv.Perm (Fin (2 * m)))
    (lab : Fin m → ℕ) (f h : ℕ → ℕ) :
    (writerCode eqL idL rot lab).mapLabels f h = writerCode (f eqL) (h idL) rot (f ∘ lab) := by
  simp [RawCode.mapLabels, writerCode, List.map_ofFn, Function.comp_def, Row.mapLabel, eqRow,
    labRow, rotRow, intRow]
  constructor <;> rfl

/-! ## Row values from signatures -/

/-- A row of label `i` has the table value of the `i`-th signature at its ports. -/
theorem rowValue_eq_table {K : Type} [Zero K] {q E : ℕ} (side : List (SymPlGH.Statement.Signature K q)) (i : ℕ)
    (hi : i < side.length) {n : ℕ} (hσ : (side.get ⟨i, hi⟩).arity = n) (ports : List (Fin E))
    (hp : ports.length = n) (a : Fin E → Fin q) :
    rowValue side a ⟨i, ports⟩ =
      (side.get ⟨i, hi⟩).table ((fun j : Fin n => a (ports.get ⟨j, by omega⟩)) ∘ Fin.cast hσ) := by
  subst hσ
  unfold rowValue
  simp only [hi, hp, ↓reduceDIte]
  rfl

/-! ## Source and data of the writer -/

variable {b : ℕ}

/-- The balanced plane graphs of charge zero. -/
abbrev Src (b : ℕ) := {g : MixedCode // BalancedPlaneValid (fun _ : Fin b => (0 : ℤ)) g}

/-- The source encoding. -/
abbrev srcEnc (b : ℕ) : SymPlGH.BitEncoding (Src b) :=
  SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid (fun _ : Fin b => (0 : ℤ)))

/-- Every source graph is valid. -/
theorem Src.valid (s : Src b) : s.val.Valid b 0 := s.property.choose.1

/-- Every source graph is planar valid. -/
theorem Src.planarValid (s : Src b) : s.val.PlanarValid b 0 := s.property.choose

/-- The label list of a graph. -/
def labelsOf (g : MixedCode) : List ℕ := g.edges.map (fun e => e.2.2)

abbrev NL_access := SymPlGH.listBitEncoding SymPlGH.natBitEncoding

/-- The label list is printed in polynomial time. -/
def labelsProgram : Program MixedCode (List ℕ) encoding.toFinEncoding NL_access := by
  let n := BitEncoding.nat
  have hlab : FP (n.prod (n.prod n)) n (fun e : ℕ × ℕ × ℕ => e.2.2) :=
    (PlanarHom.Complexity.PairProjectionMachines.fp_snd n (n.prod n)).comp
      (PlanarHom.Complexity.PairProjectionMachines.fp_snd n n)
  have hsource : FP encoding n.list labelsOf :=
    MixedCode.fp_edges.comp (PlanarHom.ListMapMachines.fp_map _ _ _ hlab)
  have hlocal := hsource.comp (PlanarHom.LocalListRecode.fp_recode BitEncoding.nat)
  exact Program.ofPolytime _ _ labelsOf hlocal

/-- The number of isolated vertices is printed in polynomial time. -/
def isoProgram : Program MixedCode ℕ encoding.toFinEncoding unaryNatBitEncoding :=
  (fp_isoNat.comp PlanarHom.LocalUnaryRecode.fp_recode).toLocalProgram unaryNatBitEncoding
    (fun _ => rfl)

/-- The program computes `isoNat`. -/
@[simp] theorem isoProgram_run (g : MixedCode) : isoProgram.run g = isoNat g := rfl

/-! ## The query -/

variable {K : Type} {q : ℕ}

/-- The indices of the labels, of `eq3` and of the identity in a palette. -/
structure Indices (pal : SymPlGH.Statement.Palette K q) (b : ℕ) where
  lab : Fin b → ℕ
  eqI : ℕ
  idI : ℕ

/-- The left label table: graph label `l < b` to `lab l`, the label `b` to `eq3`. -/
def Indices.leftTable {pal : SymPlGH.Statement.Palette K q} (I : Indices pal b) : List ℕ := List.ofFn I.lab ++ [I.eqI]

/-- The written code of a source graph. -/
def queryCode {pal : SymPlGH.Statement.Palette K q} (I : Indices pal b) (s : Src b) : RawCode :=
  writerCode I.eqI I.idI (rotOf s.val s.valid)
    (fun e => numericImage I.leftTable (s.val.edges.get e).2.2)

/-- The left table sends each binary label to its index. -/
theorem numericImage_leftTable_lab {pal : SymPlGH.Statement.Palette K q} (I : Indices pal b) (l : Fin b) :
    numericImage I.leftTable l.val = I.lab l := by
  simp [numericImage, Indices.leftTable, l.isLt]

/-- The left table sends the equality label to its index. -/
theorem numericImage_leftTable_eq {pal : SymPlGH.Statement.Palette K q} (I : Indices pal b) :
    numericImage I.leftTable b = I.eqI := by
  simp [numericImage, Indices.leftTable]

/-- The query code of a source is the written code with the table labels. -/
theorem queryCode_eq {pal : SymPlGH.Statement.Palette K q} (I : Indices pal b) (s : Src b) :
    queryCode I s = (writerCode b 0 (rotOf s.val s.valid)
      (fun e => (s.val.edges.get e).2.2)).mapLabels (numericImage I.leftTable)
        (numericImage [I.idI]) := by
  rw [writerCode_mapLabels, numericImage_leftTable_eq]
  rfl

/-- The numeric printer of the query, before the label tables. -/
def numericQueryProgram : Program (Src b) NumericCode (srcEnc b) numericCodeBitEncoding :=
  ((writerNumericProgram b 0).comp (arithmeticTablesProgram.fanout labelsProgram)).restrictInput

/-- The numeric query program computes the numeric query code. -/
theorem numericQueryProgram_run (s : Src b) :
    (numericQueryProgram (b := b)).run s =
      (writerCode b 0 (rotOf s.val s.valid) (fun e => (s.val.edges.get e).2.2)).toNumeric := by
  change writerNumeric b 0 (arithmeticTablesProgram.run s.val) (labelsOf s.val) = _
  rw [arithmeticTablesProgram_run_map s.val s.valid, ← dartMap_rotOf, ← writerNumeric_tables]
  congr 1
  unfold labelsOf
  conv_lhs => rw [← List.ofFn_get s.val.edges]
  rw [List.map_ofFn]
  rfl

/-- The raw printer of the query. -/
def rawQueryProgram {pal : SymPlGH.Statement.Palette K q} (I : Indices pal b) :
    Program (Src b) RawCode (srcEnc b) rawCodeBitEncoding := by
  let tables : Program (Src b) (List ℕ × List ℕ) (srcEnc b)
      (prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)) :=
    constant _ _ (I.leftTable, [I.idI])
  let numeric := numericCodeLabelTableProgram.comp (tables.fanout numericQueryProgram)
  exact Program.ofPolytime _ _ (queryCode I)
    (PolytimeComputable.transport_encoding (inputMap := id) (queryCode I) (fun _ => rfl)
      (fun s => by
        change numericCodeBitEncoding.encode (numeric.run s) = _
        have hrun : numeric.run s = (queryCode I s).toNumeric := by
          simp only [numeric, Program.comp_run, Program.fanout_run]
          rw [numericQueryProgram_run, queryCode_eq, RawCode.toNumeric_mapLabelTables]
          rfl
        rw [hrun, rawCode_toNumeric_encode])
      numeric.polytime)

/-! ## Validity and value of the query -/

variable [Field K]

/-- The palette facts used by the writer: the labels, `eq3` and the identity at the indices. -/
structure Indices.Tables {pal : SymPlGH.Statement.Palette K q} (I : Indices pal b) {C : Type}
    (cube : Fin q ≃ C) (M : Fin b → Matrix C C K) : Prop where
  lab : ∀ l, ∃ hi : I.lab l < pal.left.length, ∃ hσ : (pal.left.get ⟨_, hi⟩).arity = 2,
    ∀ x : Fin 2 → Fin q, (pal.left.get ⟨_, hi⟩).table (x ∘ Fin.cast hσ) = M l (cube (x 0)) (cube (x 1))
  eq : ∃ hi : I.eqI < pal.left.length, ∃ hσ : (pal.left.get ⟨_, hi⟩).arity = 3,
    ∀ x : Fin 3 → Fin q, (pal.left.get ⟨_, hi⟩).table (x ∘ Fin.cast hσ) =
      if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0
  id : ∃ hi : I.idI < pal.right.length, ∃ hσ : (pal.right.get ⟨_, hi⟩).arity = 2,
    ∀ x : Fin 2 → Fin q, (pal.right.get ⟨_, hi⟩).table (x ∘ Fin.cast hσ) = if x 0 = x 1 then 1 else 0

variable {C : Type} [Fintype C] {pal : SymPlGH.Statement.Palette K q} {I : Indices pal b}
  {cube : Fin q ≃ C} {M : Fin b → Matrix C C K}

omit [Field K] in
/-- Each edge of the query code carries the index of its label. -/
theorem queryCode_lab (s : Src b) (e : Fin s.val.edges.length) :
    numericImage I.leftTable (s.val.edges.get e).2.2 = I.lab (labelOf s.val s.valid e) :=
  numericImage_leftTable_lab I (labelOf s.val s.valid e)

omit [Fintype C] in
/-- With the label tables, the query code of every source is well formed over the palette. -/
theorem queryCode_wellFormed (T : I.Tables cube M) (s : Src b) :
    (queryCode I s).WellFormed pal := by
  refine ⟨?_, ?_, writerCode_left_count _ _ _ _, writerCode_right_count _ _ _ _⟩
  · intro row hrow
    rcases List.mem_append.mp hrow with h | h <;> obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    · obtain ⟨hi, hσ, -⟩ := T.eq
      exact ⟨hi, by show _ = (pal.left.get ⟨I.eqI, hi⟩).arity; rw [hσ]; rfl⟩
    · obtain ⟨hi, hσ, -⟩ := T.lab (labelOf s.val s.valid i)
      refine ⟨by simp only [labRow]; rw [queryCode_lab]; exact hi, ?_⟩
      simp only [labRow]
      simp only [queryCode_lab, hσ]
      rfl
  · intro row hrow
    rcases List.mem_append.mp hrow with h | h <;> obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h <;>
    · obtain ⟨hi, hσ, -⟩ := T.id
      exact ⟨hi, by show _ = (pal.right.get ⟨I.idI, hi⟩).arity; rw [hσ]; rfl⟩

omit [Field K] in
/-- The query code of every source is plane. -/
theorem queryCode_isPlane (s : Src b) : (queryCode I s).IsPlane :=
  writerCode_isPlane_of_planarValid s.val s.planarValid _ _ _

omit [Fintype C] in
/-- With the label tables, the query code reads the label matrices. -/
theorem queryCode_rowTables (T : I.Tables cube M) (s : Src b) :
    RowTables pal I.eqI I.idI (fun e => numericImage I.leftTable (s.val.edges.get e).2.2)
      (labelMatrix s.val s.valid cube M) where
  eq a p r t := by
    obtain ⟨hi, hσ, htab⟩ := T.eq
    rw [rowValue_eq_table _ _ hi hσ _ rfl, htab]
    rfl
  lab e a p r := by
    obtain ⟨hi, hσ, htab⟩ := T.lab (labelOf s.val s.valid e)
    rw [queryCode_lab]
    rw [rowValue_eq_table _ _ hi hσ _ rfl, htab]
    rfl
  id a p r := by
    obtain ⟨hi, hσ, htab⟩ := T.id
    rw [rowValue_eq_table _ _ hi hσ _ rfl, htab]
    rfl

/-- **Value of the query** (Lemma 21.5). -/
theorem totalEvaluation_eq_queryCode (T : I.Tables cube M) (s : Src b) :
    totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => 1) s.val =
      (q : K) ^ isoNat s.val * holant pal (queryCode I s) := by
  rw [← isoCount_eq_isoNat s.val s.valid]
  exact totalEvaluation_eq_holant_writerCode s.val s.valid cube M pal _ _ _ (queryCode_rowTables T s)

end SymPlGH.Hardness.Sorted.Writer
