module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicRadicalCardSource
public import SymPlGH.Bridge.Presented.PresentedGroupCopySmithRadicalCharacterProgram
public import SymPlGH.Complexity.Structured.OptionMapWithRetained

/-!
# Paid radical-character flag on a generic fixed-cyclic source

This source program uses the same accepted Smith Gram as the radical
cardinality printer. A second homogeneous Smith solve prints the Gram
kernel, and the fixed-field word machine checks the quadratic phase
on each of its generators. The outer option is affine infeasibility;
the inner option is root rejection or a failed homogeneous solve.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith

abbrev NLL_presentedQuadraticFixedCyclicRadicalFlagSource := listBitEncoding
  (listBitEncoding natBitEncoding)
noncomputable abbrev FieldRows_presentedQuadraticFixedCyclicRadicalFlagSource {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding (listBitEncoding P.bitEncoding)
noncomputable abbrev FieldRow_presentedQuadraticFixedCyclicRadicalFlagSource {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding P.bitEncoding
noncomputable abbrev PresentedQuadraticFixedCyclicRadicalFlagSource.Table {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (FieldRow_presentedQuadraticFixedCyclicRadicalFlagSource P) (FieldRows_presentedQuadraticFixedCyclicRadicalFlagSource P)
open PresentedQuadraticFixedCyclicRadicalFlagSource
noncomputable abbrev PresentedQuadraticFixedCyclicRadicalFlagSource.PhaseTable {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (FieldRows_presentedQuadraticFixedCyclicRadicalFlagSource P) (FieldRow_presentedQuadraticFixedCyclicRadicalFlagSource P)

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
  (modulus : ℕ) (hpositive : 0 < modulus)
  (root : P.K)

/-- Test the accepted Gram for the quadratic radical character,
retaining the original source table during the Smith pass. -/
noncomputable def fixedCyclicQuadraticRadicalFlagClient :
    Program
      ((CosetWord × Option (List (List ℕ))) ×
        (List P.K × List (List P.K)))
      (Option Bool)
      (prodBitEncoding
        (prodBitEncoding cosetEncoding (optionBitEncoding NLL_presentedQuadraticFixedCyclicRadicalFlagSource))
        (Table P))
      (optionBitEncoding boolBitEncoding) := by
  let I := prodBitEncoding
    (prodBitEncoding cosetEncoding (optionBitEncoding NLL_presentedQuadraticFixedCyclicRadicalFlagSource))
    (Table P)
  let packet : Program _ (CosetWord × Option (List (List ℕ)))
      I (prodBitEncoding cosetEncoding (optionBitEncoding NLL_presentedQuadraticFixedCyclicRadicalFlagSource)) :=
    projectFirst _ (Table P)
  let coset : Program _ CosetWord I cosetEncoding :=
    (projectFirst cosetEncoding (optionBitEncoding NLL_presentedQuadraticFixedCyclicRadicalFlagSource)).comp packet
  let rows : Program _ (Option (List (List ℕ)))
      I (optionBitEncoding NLL_presentedQuadraticFixedCyclicRadicalFlagSource) :=
    (projectSecond cosetEncoding (optionBitEncoding NLL_presentedQuadraticFixedCyclicRadicalFlagSource)).comp packet
  let source : Program _ (List P.K × List (List P.K))
      I (Table P) :=
    projectSecond _ (Table P)
  let field : Program _ (List (List P.K) × List P.K)
      I (PhaseTable P) :=
    (fixedCyclicCosetFieldPhaseTableProgram P modulus).comp
      (coset.fanout source)
  exact (groupCopyRadicalCharacterPacketProgram P modulus
    hpositive).comp (rows.fanout field)

/-- The radical flag client computes the radical flag of the coset. -/
@[simp] theorem fixedCyclicQuadraticRadicalFlagClient_run
    (coset : CosetWord) (rows : Option (List (List ℕ)))
    (source : List P.K × List (List P.K)) :
    (fixedCyclicQuadraticRadicalFlagClient P modulus
      hpositive).run ((coset, rows), source) =
      rows.bind fun numeric =>
        (quadraticGramRadicalCharacterProgram P modulus
          hpositive).run
          ((fixedCyclicCosetFieldPhaseTableProgram P modulus).run
            (coset, source), numeric) := by
  simp [fixedCyclicQuadraticRadicalFlagClient,
    groupCopyRadicalCharacterPacketProgram_run]

/-- Source-paid optional radical-character test. -/
noncomputable def fixedCyclicQuadraticRadicalFlagProgram :
    Program (FixedCyclicQuadraticNetworkWord P)
      (Option (Option Bool))
      (fixedCyclicQuadraticNetworkEncoding P)
      (optionBitEncoding (optionBitEncoding boolBitEncoding)) := by
  let I := fixedCyclicQuadraticNetworkEncoding P
  let metadata : Program _
      (P.K × (List P.K × List (List P.K))) I
      (prodBitEncoding P.bitEncoding (Table P)) :=
    projectSecond sizedSystemEncoding
      (prodBitEncoding P.bitEncoding (Table P))
  let source : Program _ (List P.K × List (List P.K))
      I (Table P) :=
    (projectSecond P.bitEncoding (Table P)).comp metadata
  let numeric := fixedCyclicQuadraticSmithNumericGramProgram
    P modulus root hpositive
  let retained := mapOptionWithRetained
    (fixedCyclicQuadraticRadicalFlagClient P modulus
      hpositive) ((0, ([], [])), none)
  let strip := mapOptionProgram
    (projectSecond
      (prodBitEncoding cosetEncoding (optionBitEncoding NLL_presentedQuadraticFixedCyclicRadicalFlagSource))
      (optionBitEncoding boolBitEncoding))
    (((0, ([], [])), none), none)
  exact strip.comp (retained.comp (numeric.fanout source))

/-- The radical flag program computes the radical flag. -/
@[simp] theorem fixedCyclicQuadraticRadicalFlagProgram_run
    (input : FixedCyclicQuadraticNetworkWord P) :
    (fixedCyclicQuadraticRadicalFlagProgram P modulus
      hpositive root).run input =
      ((fixedCyclicQuadraticSmithNumericGramProgram P modulus
        root hpositive).run input).map fun packet =>
        packet.2.bind fun rows =>
          (quadraticGramRadicalCharacterProgram P modulus
            hpositive).run
            ((fixedCyclicCosetFieldPhaseTableProgram P modulus).run
              (packet.1, input.2.2), rows) := by
  change
    (mapOptionProgram
      (projectSecond
        (prodBitEncoding cosetEncoding (optionBitEncoding NLL_presentedQuadraticFixedCyclicRadicalFlagSource))
        (optionBitEncoding boolBitEncoding))
      (((0, ([], [])), none), none)).run
      ((mapOptionWithRetained
        (fixedCyclicQuadraticRadicalFlagClient P modulus
          hpositive) ((0, ([], [])), none)).run
          ((fixedCyclicQuadraticSmithNumericGramProgram
            P modulus root hpositive).run input, input.2.2)) = _
  rw [mapOptionProgram_run, mapOptionWithRetained_run]
  cases h : (fixedCyclicQuadraticSmithNumericGramProgram
    P modulus root hpositive).run input with
  | none => simp
  | some packet =>
      rcases packet with ⟨coset, rows⟩
      cases rows <;>
        simp [projectSecond_run,
          fixedCyclicQuadraticRadicalFlagClient_run]

/-- If the Smith numeric Gram program returns a coset with Gram rows, the radical flag program
    returns some flag. -/
theorem fixedCyclicQuadraticRadicalFlagProgram_accepted_some
    (input : FixedCyclicQuadraticNetworkWord P)
    (coset : CosetWord) (rows : List (List ℕ))
    (hpacket : (fixedCyclicQuadraticSmithNumericGramProgram
      P modulus root hpositive).run input =
        some (coset, some rows)) :
    ∃ flag : Bool,
      (fixedCyclicQuadraticRadicalFlagProgram P modulus
        hpositive root).run input = some (some flag) := by
  obtain ⟨_, _, _, hlen, hrows, _⟩ :=
    fixedCyclicQuadraticSmithNumericGramProgram_accepted_exact
      P modulus root hpositive input coset rows hpacket
  have hshape : ∀ row ∈ rows, row.length = rows.length := by
    intro row hrow
    rw [hlen]
    exact (hrows row hrow).1
  obtain ⟨flag, hflag⟩ :=
    quadraticGramRadicalCharacterProgram_exists_some
      P modulus hpositive
      ((fixedCyclicCosetFieldPhaseTableProgram P modulus).run
        (coset, input.2.2)) rows hshape
  refine ⟨flag, ?_⟩
  rw [fixedCyclicQuadraticRadicalFlagProgram_run, hpacket]
  simpa using congrArg (fun value => some value) hflag

/-- The paid Boolean is the radical-character predicate when the
source's field phase table and numeric Gram describe the same
surjective Smith generator map. All semantic identifications remain
explicit source obligations. -/
theorem fixedCyclicQuadraticRadicalFlagProgram_accepted_iff
    {A : Type*} [AddCommGroup A]
    (L : AddSubgroup A) (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (input : FixedCyclicQuadraticNetworkWord P)
    (coset : CosetWord) (rows : List (List ℕ))
    (hpacket : (fixedCyclicQuadraticSmithNumericGramProgram
      P modulus root hpositive).run input =
        some (coset, some rows))
    (generatorLift :
      (Fin rows.length → ZMod modulus) →+ L)
    (hliftSurjective : Function.Surjective generatorLift)
    (hpreimage : ∀ coefficients :
        Fin rows.length → ZMod modulus,
      gramTypedRowHom modulus rows.length rows coefficients = 0 ↔
        generatorLift coefficients ∈ hphase.radical)
    (hshape :
      let field :=
        (fixedCyclicCosetFieldPhaseTableProgram P modulus).run
          (coset, input.2.2)
      (field.1.map (List.map embedding),
        field.2.map embedding) =
      (List.ofFn fun i : Fin rows.length =>
        List.ofFn fun j : Fin rows.length =>
          groupCopyPolarization L phase
            (generatorLift
              (groupCopyCyclicUnit modulus rows.length i))
            (generatorLift
              (groupCopyCyclicUnit modulus rows.length j)),
       List.ofFn fun i : Fin rows.length =>
         phase (generatorLift
           (groupCopyCyclicUnit modulus rows.length i)))) :
    (fixedCyclicQuadraticRadicalFlagProgram P modulus
      hpositive root).run input = some (some true) ↔
      ∀ radical ∈ hphase.radical, phase radical = 1 := by
  obtain ⟨_, _, _, hlen, hrows, _⟩ :=
    fixedCyclicQuadraticSmithNumericGramProgram_accepted_exact
      P modulus root hpositive input coset rows hpacket
  have hsquare : ∀ row ∈ rows,
      row.length = rows.length := by
    intro row hrow
    rw [hlen]
    exact (hrows row hrow).1
  rw [fixedCyclicQuadraticRadicalFlagProgram_run, hpacket]
  simp only [Option.map_some, Option.bind_some,
    Option.some.injEq]
  exact quadraticGramRadicalCharacterProgram_semantic_iff
    P L phase hphase embedding modulus hpositive
    rows hsquare
    ((fixedCyclicCosetFieldPhaseTableProgram P modulus).run
      (coset, input.2.2))
    generatorLift hliftSurjective hpreimage hshape

end SymPlGH.Bridge
