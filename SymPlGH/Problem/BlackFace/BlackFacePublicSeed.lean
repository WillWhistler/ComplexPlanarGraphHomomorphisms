module

public import SymPlGH.Problem.BlackFace.BlackFacePaidDecoder

/-!
# Select the original black dart of the first public edge

A nonempty public edge list supplies two literal candidate darts.
The computed checkerboard bit chooses one of those two positions.
Its proof is erased from the marked input and recovery words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Bridge SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact SymPlGH.TwoSorted PlanarCounting.Statement
open scoped Classical

variable {l r : ℕ} (P : Presentation l r)

abbrev N_blackFacePublicSeed := natBitEncoding
abbrev B_blackFacePublicSeed := boolBitEncoding
abbrev Row_blackFacePublicSeed := listBitEncoding N_blackFacePublicSeed
abbrev BlackFacePublicSeed.Bits := listBitEncoding B_blackFacePublicSeed
open BlackFacePublicSeed
abbrev Input_blackFacePublicSeed := fieldedInputBits P

/-- The program printing the black seed number of a fielded input. -/
def fieldedCheckerboardSeedNumberProgram : Program (FieldedInput P) ℕ (Input_blackFacePublicSeed P) N_blackFacePublicSeed :=
  let plain := SymPlGH.GHStatement.publicInputBits.toFinEncoding
  let graph := (Program.ofPolytime publicInputBits plain PlaneInput.toOrdinaryInput
    PlaneInput.toOrdinaryBitized_polytime).comp (fieldedGraphProgram P)
  let data := numberedExteriorSiteDataProgram.comp (publicExteriorMapTablesProgram.comp graph)
  let black := (projectSecond Row_blackFacePublicSeed Bits).comp data
  let first := (selectFramedListGetD B_blackFacePublicSeed false).comp ((constant (Input_blackFacePublicSeed P) N_blackFacePublicSeed 0).fanout black)
  (ofFiniteDomain B_blackFacePublicSeed N_blackFacePublicSeed (fun bit => if bit then 0 else 1)).comp first

private theorem fieldedCheckerboardSeedNumberProgram_run (source : FieldedInput P) :
    let bits := (numberedExteriorSiteDataProgram.run (numericCheckerboardTables (publicBlockFaceMap source.graph))).2
    (fieldedCheckerboardSeedNumberProgram P).run source = if bits[0]?.getD false then 0 else 1 := by
  let map := publicBlockFaceMap source.graph
  have read := publicExteriorMapTablesProgram_exact source.graph.toOrdinaryInput
  change publicExteriorMapTablesProgram.run source.graph.toOrdinaryInput = numericCheckerboardTables map at read
  simp only [fieldedCheckerboardSeedNumberProgram,Program.comp_run,Program.fanout_run,constant_run,
    ofFiniteDomain_run,selectFramedListGetD_run,projectSecond_run]
  rw [show ((Program.ofPolytime publicInputBits SymPlGH.GHStatement.publicInputBits.toFinEncoding
    PlaneInput.toOrdinaryInput PlaneInput.toOrdinaryBitized_polytime).comp (fieldedGraphProgram P)).run source =
      source.graph.toOrdinaryInput from rfl,read]

/-- The numbered checkerboard of the input has an edge. -/
def HasEdgefulCheckerboard (source : FieldedInput P) : Prop :=
  (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap source.graph))).1 = true ∧
    0 < source.graph.val.edges.length

theorem first_black_dart (source : FieldedInput P) (known : HasEdgefulCheckerboard P source) :
    HasCheckerboardSeed P (source,(fieldedCheckerboardSeedNumberProgram P).run source) := by
  let input := source.graph
  let map := publicBlockFaceMap input
  let edge : Fin input.val.edges.length := ⟨0,known.2⟩
  let d := publicBlockEdgeDart input edge false
  let mate := publicBlockEdgeDart input edge true
  have dnum : d.val = 0 := by simp [d,edge]
  have mateNum : mate.val = 1 := by simp [mate,edge]
  have seen : (List.ofFn (computedCheckerboardBit map))[0]?.getD false = computedCheckerboardBit map d := by
    have bit : (List.ofFn (computedCheckerboardBit map))[d.val]? = some (computedCheckerboardBit map d) := by
      rw [List.getElem?_ofFn,dite_eq_left d.isLt]
    rw [dnum] at bit
    rw [bit,Option.getD_some]
  have selected : (fieldedCheckerboardSeedNumberProgram P).run source =
      if computedCheckerboardBit map d then 0 else 1 := by
    rw [fieldedCheckerboardSeedNumberProgram_run,numberedExteriorSiteDataProgram_exact,seen]
  refine ⟨known.1,?_⟩
  cases bit : computedCheckerboardBit map d
  · have opposite := (computedCheckerboardBit_sound map known.1).2 d
    have next : map.pairing d = mate := publicBlockEdgeDart_pairing input edge false
    rw [next,bit] at opposite
    refine ⟨⟨mate,Bool.eq_true_of_ne_false opposite⟩,?_⟩
    exact mateNum.trans (by rw [selected,bit]; rfl)
  · refine ⟨⟨d,bit⟩,?_⟩
    exact dnum.trans (by rw [selected,bit]; rfl)

/-- Compile the chosen black start from the original public
fielded graph. No external numerical seed is required. -/
def fieldedCheckerboardSeededProgram :
    Program {source // HasEdgefulCheckerboard P source} (SeededCheckerboardInput P)
      (BitEncoding.restrict (Input_blackFacePublicSeed P) (HasEdgefulCheckerboard P)) (seededCheckerboardInputBits P) :=
  (((Program.identity (Input_blackFacePublicSeed P)).fanout (fieldedCheckerboardSeedNumberProgram P)).restrictInput).certifyOutput
    (fun input => first_black_dart P input.val input.property)

/-- The seeded checkerboard keeps the input as its source. -/
@[simp] theorem fieldedCheckerboardSeededProgram_source (input : {source // HasEdgefulCheckerboard P source}) :
    ((fieldedCheckerboardSeededProgram P).run input).source = input.val := rfl

end SymPlGH.Record
