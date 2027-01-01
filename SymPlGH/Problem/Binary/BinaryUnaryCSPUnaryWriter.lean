module

public import SymPlGH.Problem.Binary.BinaryUnaryCSPValue
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPlanarHomEdgeProgram
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.FramedListMap
public import PlanarHom.LocalListRecode

/-!
# Physical unary-constraint writer for the mixed-to-CSP compiler

The source mixed code stores `(vertex, unary label)` pairs. A fixed
program shifts each label by one, prints the singleton ordered scope,
and serializes one local CSP constraint. The list program processes
all unary occurrences in their original order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev BinaryUnaryCSPUnaryWriter.SourceNat := BitEncoding.nat
open BinaryUnaryCSPUnaryWriter
abbrev SourceUnary := SourceNat.prod SourceNat
abbrev SourceUnaries := SourceUnary.list
abbrev BinaryUnaryCSPUnaryWriter.N := natBitEncoding
abbrev BinaryUnaryCSPUnaryWriter.C := RawConstraint.bitEncoding
abbrev BinaryUnaryCSPUnaryWriter.RawFields := prodBitEncoding N (listBitEncoding N)

theorem BinaryUnaryCSPUnaryWriter.sourceNat_sameWords (n : ℕ) :
    SourceNat.encode n = N.encode n := rfl

/-- Read the source vertex number into the local canonical natural word. -/
noncomputable def unaryVertexProgram :
    Program (ℕ × ℕ) ℕ SourceUnary.toFinEncoding N :=
  (PlanarHom.Complexity.PairProjectionMachines.fp_fst
    SourceNat SourceNat).toLocalProgram N sourceNat_sameWords

/-- Shift a source unary label into the CSP label range after binary
label zero. -/
noncomputable def unaryCSPLabelProgram :
    Program (ℕ × ℕ) ℕ SourceUnary.toFinEncoding N :=
  successor.comp
    ((PlanarHom.Complexity.PairProjectionMachines.fp_snd
      SourceNat SourceNat).toLocalProgram N sourceNat_sameWords)

/-- The unary constraint has a one-port scope containing its vertex. -/
noncomputable def unaryScopeProgram :
    Program (ℕ × ℕ) (List ℕ)
      SourceUnary.toFinEncoding (listBitEncoding N) :=
  listFixedPrograms SourceUnary.toFinEncoding N
    [unaryVertexProgram]

/-- Reinterpret the physically printed fields as a raw CSP row. -/
noncomputable def rawConstraintFromFieldsProgram :
    Program (ℕ × List ℕ) RawConstraint RawFields C := by
  have hpoly : PolytimeComputable RawFields C
      RawConstraint.deserialise := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := RawConstraint.deserialise)
      (raw := (Program.identity RawFields).polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime _ _ RawConstraint.deserialise hpoly

/-- One source unary occurrence becomes one local unary CSP row. -/
noncomputable def unaryConstraintProgram :
    Program (ℕ × ℕ) RawConstraint SourceUnary.toFinEncoding C :=
  rawConstraintFromFieldsProgram.comp
    (unaryCSPLabelProgram.fanout unaryScopeProgram)

/-- The program turns a unary `(v, c)` into the constraint with label `c + 1` and scope `[v]`. -/
@[simp] theorem unaryConstraintProgram_run (unary : ℕ × ℕ) :
    unaryConstraintProgram.run unary =
      { label := unary.2 + 1, scope := [unary.1] } := by
  simp [unaryConstraintProgram, rawConstraintFromFieldsProgram,
    unaryCSPLabelProgram, unaryScopeProgram,
    unaryVertexProgram, RawConstraint.deserialise]

/-- Convert the source's framed unary list to the local framed list
and map the physical row writer over every occurrence. -/
noncomputable def unaryConstraintsProgram :
    Program (List (ℕ × ℕ)) (List RawConstraint)
      SourceUnaries.toFinEncoding (listBitEncoding C) := by
  have hlocal : FP SourceUnaries
      (BitEncoding.ofLocal (listBitEncoding SourceUnary.toFinEncoding))
      (id : List (ℕ × ℕ) → List (ℕ × ℕ)) := by
    exact (PlanarHom.LocalListRecode.fp_recode SourceUnary).transportOutput
      (by intro _; rfl)
  let recoded := hlocal.toLocalProgram
    (listBitEncoding SourceUnary.toFinEncoding) (by intro _; rfl)
  exact (mapFramedList unaryConstraintProgram).comp recoded

/-- The program turns each unary `(v, c)` of the list into the constraint with label `c + 1` and
    scope `[v]`. -/
@[simp] theorem unaryConstraintsProgram_run
    (unaries : List (ℕ × ℕ)) :
    unaryConstraintsProgram.run unaries =
      unaries.map (fun unary =>
        ({ label := unary.2 + 1, scope := [unary.1] } : RawConstraint)) := by
  change unaries.map unaryConstraintProgram.run = _
  rfl

/-- Extract the unary list from the complete mixed source word and
physically print all local unary constraints. -/
noncomputable def mixedUnaryConstraintsProgram :
    Program MixedCode (List RawConstraint)
      MixedCode.encoding.toFinEncoding (listBitEncoding C) := by
  let unaries := MixedCode.fp_unaries.toLocalProgram
    SourceUnaries.toFinEncoding (by intro _; rfl)
  exact unaryConstraintsProgram.comp unaries

/-- The program turns each unary `(v, c)` of the mixed code into the constraint with label `c + 1`
    and scope `[v]`. -/
@[simp] theorem mixedUnaryConstraintsProgram_run (g : MixedCode) :
    mixedUnaryConstraintsProgram.run g =
      g.unaries.map (fun unary =>
        ({ label := unary.2 + 1, scope := [unary.1] } : RawConstraint)) := by
  change unaryConstraintsProgram.run g.unaries = _
  exact unaryConstraintsProgram_run g.unaries

end SymPlGH.GHStatement
