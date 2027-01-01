module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryRowCoefficientBlock
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.TM2.NatParity

/-!
# Costed auxiliary pair-crossing phase

The additional global permutation phase of ordinary odd bordered
charts is the parity of all pairs of auxiliary modes in distinct
earlier/later vertices. A fixed two-bit state scans the source-paid
auxiliary counts, recording prefix parity and pair parity. This
module identifies that output with the actual compiled block word.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev B_gaussianOrdinaryAuxiliaryPairPhaseProgram := boolBitEncoding
abbrev BB_gaussianOrdinaryAuxiliaryPairPhaseProgram := prodBitEncoding B_gaussianOrdinaryAuxiliaryPairPhaseProgram B_gaussianOrdinaryAuxiliaryPairPhaseProgram
abbrev LB_gaussianOrdinaryAuxiliaryPairPhaseProgram := listBitEncoding B_gaussianOrdinaryAuxiliaryPairPhaseProgram

/-- The auxiliary mode-pair crossing phase from the physically
printed count list, including zero-rank vertices. -/
def ordinaryAuxiliaryCountPairPhase : List ℕ → ZMod 2
  | [] => 0
  | count :: rest =>
      ((count * rest.sum : ℕ) : ZMod 2) +
        ordinaryAuxiliaryCountPairPhase rest

private theorem auxiliaryModeBlocks_length_eq_sum
    {α : Type} (blocks : List (List α × List α)) :
    (auxiliaryModeBlocks blocks).length =
      (blocks.map fun block => block.2.length).sum := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
      simp [auxiliaryModeBlocks]

/-- The abstract block crossing count depends only on auxiliary
lengths, not on occupied physical modes or mode labels. -/
theorem auxiliaryPairCrossPhase_eq_countPairPhase
    {α : Type} (blocks : List (List α × List α)) :
    auxiliaryPairCrossPhase blocks =
      ordinaryAuxiliaryCountPairPhase
        (blocks.map fun block => block.2.length) := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
      change
        ((block.2.length *
          (auxiliaryModeBlocks rest).length : ℕ) : ZMod 2) +
            auxiliaryPairCrossPhase rest =
          ((block.2.length *
            (rest.map fun b => b.2.length).sum : ℕ) : ZMod 2) +
              ordinaryAuxiliaryCountPairPhase
                (rest.map fun b => b.2.length)
      rw [auxiliaryModeBlocks_length_eq_sum, ih]

private theorem ordinaryAuxiliaryRows_lengths
    (counts : List ℕ) (offset : ℕ) :
    (ordinaryAuxiliaryRows counts offset).map List.length =
      counts := by
  induction counts generalizing offset with
  | nil => rfl
  | cons count rest ih =>
      simp [ordinaryAuxiliaryRows, ih]

/-- The fixed phase in the actual compiler mode word is exactly the
pair parity of its source-paid local auxiliary counts. -/
theorem ordinaryCompiled_auxiliaryPairCrossPhase_eq_counts
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) :
    auxiliaryPairCrossPhase
        (ordinaryCompiledModeBlocks tables code assignment) =
      ordinaryAuxiliaryCountPairPhase
        ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run
          code) := by
  rw [auxiliaryPairCrossPhase_eq_countPairPhase]
  have hlength :
      (ordinaryCodePhysicalBlocks code assignment).length =
      ((ordinaryAuxiliaryRows
        ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run code)
        0).map (fun row => row.map
          (fun mode : ℕ =>
            (Sum.inr mode : EdgeModeLetter code.edgeCount ⊕ ℕ)))).length := by
    simp [ordinaryCodePhysicalBlocks_length,
      ordinaryAuxiliaryRows_length]
  unfold ordinaryCompiledModeBlocks
  congr 1
  have hzip :
      ((ordinaryCodePhysicalBlocks code assignment).zip
        ((ordinaryAuxiliaryRows
          ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run code)
          0).map (fun row => row.map
            (fun mode : ℕ =>
              (Sum.inr mode : EdgeModeLetter code.edgeCount ⊕ ℕ))))).map
            Prod.snd =
        ((ordinaryAuxiliaryRows
          ((rawCodeOrdinaryAuxiliaryCountsProgram tables).run code)
          0).map (fun row => row.map
            (fun mode : ℕ =>
              (Sum.inr mode : EdgeModeLetter code.edgeCount ⊕ ℕ)))) :=
    List.map_snd_zip (le_of_eq hlength.symm)
  have hmap := congrArg (List.map List.length) hzip
  simpa only [List.map_map, Function.comp_def,
    List.length_map, ordinaryAuxiliaryRows_lengths] using hmap

/-- Two-bit scan state: parity of earlier auxiliary ranks and
parity of pairs seen so far. -/
def ordinaryAuxiliaryPairStep
    (input : (Bool × Bool) × Bool) : Bool × Bool :=
  (input.1.1 ^^ input.2,
    input.1.2 ^^ (input.1.1 && input.2))

/-- The finite program of one step of the auxiliary pair-crossing phase. -/
noncomputable def ordinaryAuxiliaryPairStepProgram :
    Program ((Bool × Bool) × Bool) (Bool × Bool)
      (prodBitEncoding BB_gaussianOrdinaryAuxiliaryPairPhaseProgram B_gaussianOrdinaryAuxiliaryPairPhaseProgram) BB_gaussianOrdinaryAuxiliaryPairPhaseProgram :=
  ofFiniteDomain (prodBitEncoding BB_gaussianOrdinaryAuxiliaryPairPhaseProgram B_gaussianOrdinaryAuxiliaryPairPhaseProgram) BB_gaussianOrdinaryAuxiliaryPairPhaseProgram
    ordinaryAuxiliaryPairStep

theorem ordinaryAuxiliaryPairStep_bound :
    IntermediateStateSizeBound BB_gaussianOrdinaryAuxiliaryPairPhaseProgram B_gaussianOrdinaryAuxiliaryPairPhaseProgram
      ordinaryAuxiliaryPairStep
      (monomialMajorant 4 1) := by
  intro initial entries consumed remaining hsplit
  simp only [prodBitEncoding_size, boolBitEncoding_size,
    monomialMajorant_eval, pow_one]
  omega

/-- A standard TM2 scans the framed count row and returns the
crossing phase bit. Only two Boolean state bits persist. -/
noncomputable def ordinaryAuxiliaryPairPhaseProgram :
    Program (List ℕ) Bool
      (listBitEncoding natBitEncoding) B_gaussianOrdinaryAuxiliaryPairPhaseProgram := by
  let E := listBitEncoding natBitEncoding
  let oddBits : Program (List ℕ) (List Bool) E LB_gaussianOrdinaryAuxiliaryPairPhaseProgram :=
    mapFramedList SymPlGH.Complexity.TM2NatParity.program
  let initial : Program (List Bool) (Bool × Bool)
      LB_gaussianOrdinaryAuxiliaryPairPhaseProgram BB_gaussianOrdinaryAuxiliaryPairPhaseProgram := constant LB_gaussianOrdinaryAuxiliaryPairPhaseProgram BB_gaussianOrdinaryAuxiliaryPairPhaseProgram (false, false)
  let folded :=
    (threadedListFold BB_gaussianOrdinaryAuxiliaryPairPhaseProgram B_gaussianOrdinaryAuxiliaryPairPhaseProgram
      ordinaryAuxiliaryPairStepProgram 4 1
        ordinaryAuxiliaryPairStep_bound).comp
      (initial.fanout (Program.identity LB_gaussianOrdinaryAuxiliaryPairPhaseProgram))
  exact (projectSecond B_gaussianOrdinaryAuxiliaryPairPhaseProgram B_gaussianOrdinaryAuxiliaryPairPhaseProgram).comp (folded.comp oddBits)

/-- The auxiliary pair phase program folds the parities of the counts. -/
@[simp] theorem ordinaryAuxiliaryPairPhaseProgram_run
    (counts : List ℕ) :
    ordinaryAuxiliaryPairPhaseProgram.run counts =
      ((counts.map Nat.bodd).foldl
        (fun state bit =>
          ordinaryAuxiliaryPairStep (state, bit))
        (false, false)).2 := rfl

private theorem boolFlipBit_and
    (first second : Bool) :
    boolFlipBit (first && second) =
      boolFlipBit first * boolFlipBit second := by
  cases first <;> cases second <;> rfl

/-- The flip bit of the parity of `count` is `count` modulo two. -/
theorem boolFlipBit_bodd
    (count : ℕ) :
    boolFlipBit count.bodd = (count : ZMod 2) := by
  have hmod := Nat.mod_two_of_bodd count
  calc
    boolFlipBit count.bodd = ((count.bodd.toNat : ℕ) : ZMod 2) := by
      cases count.bodd <;> rfl
    _ = ((count % 2 : ℕ) : ZMod 2) := by rw [hmod]
    _ = (count : ZMod 2) := ZMod.natCast_mod count 2

private theorem ordinaryAuxiliaryPairFold_invariant
    (counts : List ℕ)
    (prior phase : Bool) :
    let result := (counts.map Nat.bodd).foldl
      (fun state bit => ordinaryAuxiliaryPairStep (state, bit))
      (prior, phase)
    boolFlipBit result.1 =
        boolFlipBit prior + (counts.sum : ZMod 2) ∧
      boolFlipBit result.2 =
        boolFlipBit phase +
          boolFlipBit prior * (counts.sum : ZMod 2) +
          ordinaryAuxiliaryCountPairPhase counts := by
  induction counts generalizing prior phase with
  | nil => simp [ordinaryAuxiliaryCountPairPhase]
  | cons count rest ih =>
      simp only [List.map_cons, List.foldl_cons,
        List.sum_cons, ordinaryAuxiliaryCountPairPhase]
      have h := ih (prior ^^ count.bodd)
        (phase ^^ (prior && count.bodd))
      rcases h with ⟨hfirst, hsecond⟩
      rw [show ordinaryAuxiliaryPairStep
        ((prior, phase), count.bodd) =
          (prior ^^ count.bodd,
            phase ^^ (prior && count.bodd)) from rfl]
      constructor
      · rw [hfirst, SymPlGH.Bridge.boolFlipBit_xor,
          boolFlipBit_bodd]
        rw [Nat.cast_add]
        ring
      · rw [hsecond, SymPlGH.Bridge.boolFlipBit_xor,
          SymPlGH.Bridge.boolFlipBit_xor,
          boolFlipBit_and, boolFlipBit_bodd]
        rw [Nat.cast_add, Nat.cast_mul]
        ring

/-- The costed two-bit program computes exactly the auxiliary
pair-crossing parity required by the actual mode permutation law. -/
theorem ordinaryAuxiliaryPairPhaseProgram_correct
    (counts : List ℕ) :
    boolFlipBit (ordinaryAuxiliaryPairPhaseProgram.run counts) =
      ordinaryAuxiliaryCountPairPhase counts := by
  have h := (ordinaryAuxiliaryPairFold_invariant
    counts false false).2
  simpa [ordinaryAuxiliaryPairPhaseProgram_run] using h

end SymPlGH.Bridge.Gaussian
