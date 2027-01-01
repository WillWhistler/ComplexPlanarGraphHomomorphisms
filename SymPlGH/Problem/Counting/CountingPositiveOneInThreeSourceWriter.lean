module

public import SymPlGH.Problem.Counting.CountingPositiveOneInThreePlanarHomBridge
public import SymPlGH.Problem.Counting.CountingOneInThreeCrossoverPublicSplice
public import SymPlGH.Problem.Counting.CountingOneInThreeHardness
public import SymPlGH.Problem.Counting.CountingUnaryCountTranscoder
public import PlanarHom.SourceUnaryRecode
public import PlanarHom.SourceListRecode
public import PlanarHom.MachinePairing

/-!
# Physical positive one-in-three source conversion

The public formula has a unary count in statement symbols and a bracketed
list of nested numeric triples. The numerical source uses raw unary bits,
source product frames, and a binary-length source list. This conversion
parses the public word and writes the exact numerical source word with a
standard polynomial-time TM2.
-/

@[expose] public section

namespace SymPlGH.Problem.PositiveOneInThreeSourceWriter

open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured
open OneInThreePublicEncoding
open PlanarHom.Complexity
open PlanarHom.ParsimoniousNorOneInThree

private abbrev N := natBitEncoding
private noncomputable abbrev U := ThreeCNF.bitizedUnaryCountEncoding
private abbrev Pair := prodBitEncoding N N
private abbrev Triple := prodBitEncoding N Pair
private abbrev Rows := listBitEncoding Triple
private noncomputable abbrev Parsed := prodBitEncoding U Rows

private theorem localNatural_to_source :
    FP (BitEncoding.ofLocal N) BitEncoding.nat id := by
  have h := FP.ofLocalProgram (Program.identity N)
  exact h.transportOutput (by intro _; rfl)

private theorem localTriple_to_source :
    FP (BitEncoding.ofLocal Triple) clauseEncoding id := by
  have hfirst : FP (BitEncoding.ofLocal Triple) BitEncoding.nat
      (fun row : ℕ × ℕ × ℕ => row.1) :=
    (FP.ofLocalProgram (projectFirst N Pair)).comp localNatural_to_source
  have htail : FP (BitEncoding.ofLocal Triple) (BitEncoding.ofLocal Pair)
      (fun row : ℕ × ℕ × ℕ => row.2) :=
    FP.ofLocalProgram (projectSecond N Pair)
  have hsecond : FP (BitEncoding.ofLocal Triple) BitEncoding.nat
      (fun row : ℕ × ℕ × ℕ => row.2.1) :=
    (htail.comp (FP.ofLocalProgram (projectFirst N N))).comp
      localNatural_to_source
  have hthird : FP (BitEncoding.ofLocal Triple) BitEncoding.nat
      (fun row : ℕ × ℕ × ℕ => row.2.2) :=
    (htail.comp (FP.ofLocalProgram (projectSecond N N))).comp
      localNatural_to_source
  exact (hfirst.pair (hsecond.pair hthird)).congr
    (by intro row; cases row; rfl)

private theorem localRows_to_source :
    FP (BitEncoding.ofLocal Rows) clauseEncoding.list id := by
  let item : Program (ℕ × ℕ × ℕ) (ℕ × ℕ × ℕ)
      Triple clauseEncoding.toFinEncoding :=
    localTriple_to_source.toLocalProgram
      clauseEncoding.toFinEncoding (by intro _; rfl)
  have hlocal := FP.ofLocalProgram (mapFramedList item)
  have h : FP (BitEncoding.ofLocal Rows) clauseEncoding.list
      ((id : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ))) := by
    have composed := hlocal.comp
      (PlanarHom.SourceListRecode.fp_recode clauseEncoding)
    apply composed.congr
    intro rows
    change rows.map item.run = rows
    have hitem (row : ℕ × ℕ × ℕ) : item.run row = row := by
      exact FP.toLocalProgram_run clauseEncoding.toFinEncoding
        localTriple_to_source (by intro _; rfl) row
    have hfun : item.run = id := funext hitem
    simp only [hfun, List.map_id]
  exact h

private theorem publicUnary_to_source :
    FP (BitEncoding.ofLocal U) BitEncoding.unaryNat id :=
  (FP.ofLocalProgram PublicUnaryCount.toFramed).comp
    PlanarHom.SourceUnaryRecode.fp_recode

/-- On all raw fields, the public formula word is converted to the exact
source code of the same numerical formula. -/
theorem fields_to_numeric :
    FP (BitEncoding.ofLocal bitizedFields) formulaEncoding id := by
  have hparse : FP (BitEncoding.ofLocal bitizedFields)
      (BitEncoding.ofLocal Parsed) id := by
    apply (FP.ofLocalProgram
      OneInThreeCrossoverPublicSplice.formulaFields).congr
    intro fields
    cases fields with
    | mk count rows =>
      exact OneInThreeCrossoverPublicSplice.formulaFields_run count rows
  have hwidth : FP (BitEncoding.ofLocal Parsed) BitEncoding.unaryNat
      (fun fields : ℕ × List (ℕ × ℕ × ℕ) => fields.1) :=
    (FP.ofLocalProgram (projectFirst U Rows)).comp publicUnary_to_source
  have hrows : FP (BitEncoding.ofLocal Parsed) clauseEncoding.list
      (fun fields : ℕ × List (ℕ × ℕ × ℕ) => fields.2) :=
    (FP.ofLocalProgram (projectSecond U Rows)).comp localRows_to_source
  have h := hparse.comp (hwidth.pair hrows)
  exact h.congr (by intro fields; cases fields; rfl)

/-- The same TM2 takes the actual typed challenge counting input to the
numerical formula's source encoding. It does not use a noncomputable
decoding step on the machine's input. -/
theorem typed_to_numeric :
    FP (BitEncoding.ofLocal PositiveOneInThreeHardness.targetEncoding)
      formulaEncoding PositiveOneInThreeCNF.toNumericFormula := by
  let rawFields (formula : PositiveOneInThreeCNF) :
      ℕ × List (ℕ × ℕ × ℕ) :=
    (formula.varCount,
      formula.clauses.map OneInThreeWordProgram.rawClause)
  have hinput (formula : PositiveOneInThreeCNF) :
      bitizedFields.encode (rawFields formula) =
        PositiveOneInThreeHardness.targetEncoding.encode formula := by
    have hword := OneInThreeWordProgram.word_typed formula
    change encodeAlphabetWord (fieldsWord (rawFields formula)) =
      encodeAlphabetWord formula.encode
    exact congrArg encodeAlphabetWord hword
  rcases fields_to_numeric with ⟨machine⟩
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro formula
  have h := machine.outputsFun (rawFields formula)
  have hword :
      (BitEncoding.ofLocal bitizedFields).toFinEncoding.encode
        (rawFields formula) =
      (BitEncoding.ofLocal
        PositiveOneInThreeHardness.targetEncoding).toFinEncoding.encode
        formula := hinput formula
  have hvalue : formulaEncoding.toFinEncoding.encode
      (rawFields formula) =
      formulaEncoding.toFinEncoding.encode
        formula.toNumericFormula := rfl
  simpa only [hword, hvalue, id_eq] using h

end SymPlGH.Problem.PositiveOneInThreeSourceWriter
