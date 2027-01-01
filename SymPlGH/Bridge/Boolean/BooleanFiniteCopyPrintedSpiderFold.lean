module

public import SymPlGH.Bridge.Boolean.BooleanFiniteCopyPrintedSpiderSize
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Source-paid iteration of the printed Boolean copy fork

Each physical unit marker pays for one call of the complete raw-backed
fork writer. The capped threaded host has a uniform standard-TM2
implementation on arbitrary input. For a printed copy seed and a cap
covering the explicit polynomial word bound, its output is the exact
next printed copy spider.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K 2 arity))

/-- Closing the last host port against a fixed fork leaves one more
port than the host had. -/
theorem spiderStepRawProgram_width
    (host : PositiveAnyWidthGadget K 2) :
    ((spiderStepRawProgram palette resource signatureEncoding).run host).1 =
      host.val.1 + 1 := by
  rw [spiderStepRawProgram_run]
  unfold lastFirstClosureRequest AnyWidthOffsetClosureRequest.close
    AnyWidthOffsetClosureRequest.toPairRequest
    AnyWidthPairClosureRequest.close
  dsimp [AnyWidthGadget.juxtapose]
  change (host.val.1 + 3) - 2 = host.val.1 + 1
  omega

/-- The fixed-fork writer preserves positive boundary width, so its
complete output word is again a valid fold state. -/
noncomputable def spiderStepPositiveProgram :
    Program (PositiveAnyWidthGadget K 2) (PositiveAnyWidthGadget K 2)
      (positiveAnyWidthGadgetBitEncoding signatureEncoding)
      (positiveAnyWidthGadgetBitEncoding signatureEncoding) := by
  let raw := spiderStepRawProgram palette resource signatureEncoding
  have hpositive : ∀ host : PositiveAnyWidthGadget K 2,
      0 < (raw.run host).1 := by
    intro host
    change 0 < ((spiderStepRawProgram palette resource
      signatureEncoding).run host).1
    rw [spiderStepRawProgram_width]
    omega
  exact raw.certifyOutput (predicate := fun gadget => 0 < gadget.1)
    hpositive

/-- The positive spider step program computes one spider step. -/
@[simp] theorem spiderStepPositiveProgram_run
    (host : PositiveAnyWidthGadget K 2) :
    (spiderStepPositiveProgram palette resource signatureEncoding).run
        host =
      ⟨(spiderStepRawProgram palette resource signatureEncoding).run host,
        by rw [spiderStepRawProgram_width]; omega⟩ := rfl

/-- One source marker invokes one fixed-fork writer. -/
noncomputable def spiderStepUnitProgram :
    Program (PositiveAnyWidthGadget K 2 × Unit)
      (PositiveAnyWidthGadget K 2)
      (prodBitEncoding
        (positiveAnyWidthGadgetBitEncoding signatureEncoding)
        unitBitEncoding)
      (positiveAnyWidthGadgetBitEncoding signatureEncoding) :=
  (spiderStepPositiveProgram palette resource signatureEncoding).comp
    (projectFirst
      (positiveAnyWidthGadgetBitEncoding signatureEncoding)
      unitBitEncoding)

/-- The marker spider step program computes one spider step. -/
@[simp] theorem spiderStepUnitProgram_run
    (host : PositiveAnyWidthGadget K 2) (marker : Unit) :
    (spiderStepUnitProgram palette resource signatureEncoding).run
        (host, marker) =
      (spiderStepPositiveProgram palette resource signatureEncoding).run
        host := by
  simp [spiderStepUnitProgram]

/-- The standard threaded host checks a physical unary cap after
every complete fixed-fork output word. -/
noncomputable def cappedPrintedSpiderFold :
    Program
      ((ℕ × PositiveAnyWidthGadget K 2) × List Unit)
      (ℕ × PositiveAnyWidthGadget K 2)
      (inputEncoding
        (cappedThreadStateEncoding
          (positiveAnyWidthGadgetBitEncoding signatureEncoding))
        unitBitEncoding)
      (cappedThreadStateEncoding
        (positiveAnyWidthGadgetBitEncoding signatureEncoding)) :=
  cappedThreadFold
    (positiveAnyWidthGadgetBitEncoding signatureEncoding)
    unitBitEncoding
    (spiderStepUnitProgram palette resource signatureEncoding)
    ⟨⟨2, (spider palette resource 1).gadget⟩, Nat.zero_lt_succ 1⟩

/-- The complete gadget word of a printed spider, with its boundary
width recovered from the same numeric shape. -/
noncomputable def printedSpiderState (degree : ℕ) :
    PositiveAnyWidthGadget K 2 :=
  ⟨⟨degree + 1, (printedCopySpider palette resource degree).gadget⟩,
    Nat.zero_lt_succ degree⟩

/-- The costed positive-width writer advances the exact physical
printed-spider family by one fork. -/
theorem spiderStepPositiveProgram_run_printedSpider (n : ℕ) :
    (spiderStepPositiveProgram palette resource signatureEncoding).run
        (printedSpiderState palette resource (n + 1)) =
      printedSpiderState palette resource (n + 2) := by
  apply Subtype.ext
  exact spiderStepRawProgram_run_printedSpider
    palette resource n signatureEncoding

/-- Every physical unit-marker prefix advances the printed spider by
its length. This states the exact complete-code behaviour of the fold. -/
theorem spiderStepUnitProgram_stateAfter
    (markers : List Unit) :
    stateAfter
        (spiderStepUnitProgram palette resource signatureEncoding).run
        (printedSpiderState palette resource 1) markers =
      printedSpiderState palette resource (markers.length + 1) := by
  induction markers using List.reverseRecOn with
  | nil => rfl
  | append_singleton markers marker ih =>
      rw [stateAfter_append_singleton, ih]
      rw [spiderStepUnitProgram_run]
      simpa only [List.length_append, List.length_singleton,
        Nat.add_assoc] using
        (spiderStepPositiveProgram_run_printedSpider
          palette resource signatureEncoding markers.length)

/-- A cap determined only by the fixed palette encoding and the
number of physical fork markers. -/
noncomputable def printedSpiderCap (markerCount : ℕ) : ℕ :=
  booleanSpiderEncodingConstant palette signatureEncoding *
    (printedCopySeedItemCount palette resource +
      (markerCount + 1) *
        (resource.forkBoundary palette).gadget.itemCount + 1) ^ 9

/-- The cap covers each complete intermediate word of the printed
spider fold, including every fixed vertex-label table. -/
theorem printedSpiderCap_prefix
    (entries consumed remaining : List Unit)
    (hsplit : entries = consumed ++ remaining) :
    (positiveAnyWidthGadgetBitEncoding signatureEncoding).size
        (stateAfter
          (spiderStepUnitProgram palette resource signatureEncoding).run
          (printedSpiderState palette resource 1) consumed) ≤
      printedSpiderCap palette resource signatureEncoding
        entries.length := by
  rw [spiderStepUnitProgram_stateAfter]
  have hsize := printedCopySpider_rawBacked_size_le
    palette resource signatureEncoding (consumed.length + 1)
  have hprefix : consumed.length ≤ entries.length := by
    rw [hsplit, List.length_append]
    omega
  calc
    (positiveAnyWidthGadgetBitEncoding signatureEncoding).size
        (printedSpiderState palette resource (consumed.length + 1)) =
      (rawBackedBitEncoding signatureEncoding).size
        (printedCopySpider palette resource
          (consumed.length + 1)).gadget := rfl
    _ ≤ booleanSpiderEncodingConstant palette signatureEncoding *
        (printedCopySeedItemCount palette resource +
          (consumed.length + 1) *
            (resource.forkBoundary palette).gadget.itemCount + 1) ^ 9 :=
      hsize
    _ ≤ printedSpiderCap palette resource signatureEncoding
          entries.length := by
      unfold printedSpiderCap
      gcongr

/-- Any larger unary cap gives the same exact physical spider. -/
theorem cappedPrintedSpiderFold_run_of_cap
    (entries : List Unit) (cap : ℕ)
    (hcap : printedSpiderCap palette resource signatureEncoding
      entries.length ≤ cap) :
    (cappedPrintedSpiderFold palette resource signatureEncoding).run
        ((cap, printedSpiderState palette resource 1), entries) =
      (cap,
        printedSpiderState palette resource (entries.length + 1)) := by
  rw [cappedPrintedSpiderFold,
    cappedThreadFold_run_of_prefixBound]
  · rw [foldWords_eq_stateAfter,
      spiderStepUnitProgram_stateAfter]
  · intro consumed remaining hsplit
    exact (printedSpiderCap_prefix palette resource signatureEncoding
      entries consumed remaining hsplit).trans hcap

/-- The fixed multiplier making the cap a monomial in the complete
framed-marker input word size. -/
noncomputable def printedSpiderSourceCapConstant : ℕ :=
  booleanSpiderEncodingConstant palette signatureEncoding *
    (printedCopySeedItemCount palette resource +
      (resource.forkBoundary palette).gadget.itemCount + 1) ^ 9

/-- The source-word monomial budget dominates the exact cap required
for every printed-spider prefix. -/
theorem printedSpiderSourceCap_dominates
    (entries : List Unit) :
    printedSpiderCap palette resource signatureEncoding entries.length ≤
      printedSpiderSourceCapConstant palette resource signatureEncoding *
        ((listBitEncoding unitBitEncoding).size entries + 1) ^ 9 := by
  let seed := printedCopySeedItemCount palette resource
  let fork := (resource.forkBoundary palette).gadget.itemCount
  let count := entries.length
  have hcount : count ≤
      (listBitEncoding unitBitEncoding).size entries := by
    exact length_le_listBitEncodingSize unitBitEncoding entries
  have hbase : seed + (count + 1) * fork + 1 ≤
      (seed + fork + 1) * (count + 1) := by
    nlinarith
  calc
    printedSpiderCap palette resource signatureEncoding count =
        booleanSpiderEncodingConstant palette signatureEncoding *
          (seed + (count + 1) * fork + 1) ^ 9 := rfl
    _ ≤ booleanSpiderEncodingConstant palette signatureEncoding *
          ((seed + fork + 1) * (count + 1)) ^ 9 := by
      gcongr
    _ = printedSpiderSourceCapConstant palette resource
          signatureEncoding * (count + 1) ^ 9 := by
      unfold printedSpiderSourceCapConstant
      dsimp [seed, fork]
      ring
    _ ≤ printedSpiderSourceCapConstant palette resource
          signatureEncoding *
            ((listBitEncoding unitBitEncoding).size entries + 1) ^ 9 := by
      gcongr

/-- A complete framed list of unit markers pays for every fork, the
polynomial unary cap, and every byte of the resulting gadget word. -/
noncomputable def sourcePaidPrintedSpiderProgram :
    Program (List Unit) (PositiveAnyWidthGadget K 2)
      (listBitEncoding unitBitEncoding)
      (positiveAnyWidthGadgetBitEncoding signatureEncoding) :=
  (projectSecond unaryNatBitEncoding
    (positiveAnyWidthGadgetBitEncoding signatureEncoding)).comp
    ((cappedPrintedSpiderFold palette resource signatureEncoding).comp
      (((physicalMonomialBudget
          (listBitEncoding unitBitEncoding)
          (printedSpiderSourceCapConstant palette resource
            signatureEncoding) 9).fanout
          (constant (listBitEncoding unitBitEncoding)
            (positiveAnyWidthGadgetBitEncoding signatureEncoding)
            (printedSpiderState palette resource 1))).fanout
        (Program.identity (listBitEncoding unitBitEncoding))))

set_option maxRecDepth 4096 in
/-- The standard-TM2 source-paid compiler prints the complete
labelled code of the actual degree `markers.length + 1` copy spider. -/
theorem sourcePaidPrintedSpiderProgram_run
    (markers : List Unit) :
    (sourcePaidPrintedSpiderProgram palette resource
      signatureEncoding).run markers =
      printedSpiderState palette resource (markers.length + 1) := by
  have hcap := printedSpiderSourceCap_dominates
    palette resource signatureEncoding markers
  change ((cappedPrintedSpiderFold palette resource
    signatureEncoding).run
      ((printedSpiderSourceCapConstant palette resource
          signatureEncoding *
          ((listBitEncoding unitBitEncoding).size markers + 1) ^ 9,
        printedSpiderState palette resource 1), markers)).2 = _
  rw [cappedPrintedSpiderFold_run_of_cap
    palette resource signatureEncoding markers _ hcap]

/-- Compile all positive copy degrees from their unary occurrence
count. The predecessor removes the fixed one-port seed's degree. -/
noncomputable def unaryPositivePrintedSpiderProgram :
    Program ℕ (PositiveAnyWidthGadget K 2)
      unaryNatBitEncoding
      (positiveAnyWidthGadgetBitEncoding signatureEncoding) :=
  (sourcePaidPrintedSpiderProgram palette resource
    signatureEncoding).comp
      (unaryMarkers.comp predecessorUnary)

/-- Test whether the physically supplied unary degree is zero. -/
noncomputable def unaryPrintedSpiderZeroTest :
    Program ℕ Bool unaryNatBitEncoding boolBitEncoding :=
  equal.comp
    (unaryToBinary.fanout
      (constant unaryNatBitEncoding natBitEncoding 0))

/-- Uniform standard-TM2 printer for the complete labelled code of
the actual fixed-palette copy spider at every unary degree. -/
noncomputable def unaryPrintedSpiderProgram :
    Program ℕ (PositiveAnyWidthGadget K 2)
      unaryNatBitEncoding
      (positiveAnyWidthGadgetBitEncoding signatureEncoding) :=
  (selectByBool
    (positiveAnyWidthGadgetBitEncoding signatureEncoding)).comp
      ((unaryPrintedSpiderZeroTest).fanout
        ((constant unaryNatBitEncoding
            (positiveAnyWidthGadgetBitEncoding signatureEncoding)
            (printedSpiderState palette resource 0)).fanout
          (unaryPositivePrintedSpiderProgram palette resource
            signatureEncoding)))

set_option maxRecDepth 4096 in
/-- The unary-degree printer emits exactly the actual physical
copy-spider word, including the isolated-variable seed. -/
theorem unaryPrintedSpiderProgram_run (degree : ℕ) :
    (unaryPrintedSpiderProgram palette resource
      signatureEncoding).run degree =
      printedSpiderState palette resource degree := by
  cases degree with
  | zero =>
      simp only [unaryPrintedSpiderProgram, Program.comp_run,
        Program.fanout_run, unaryPrintedSpiderZeroTest,
        unaryToBinary_run, constant_run, equal_run,
        decide_true, selectByBool_run, ite_true]
  | succ n =>
      simp only [unaryPrintedSpiderProgram, Program.comp_run,
        Program.fanout_run, unaryPrintedSpiderZeroTest,
        unaryToBinary_run, constant_run, equal_run,
        Nat.succ_ne_zero, decide_false, selectByBool_run,
        unaryPositivePrintedSpiderProgram, predecessorUnary_run,
        unaryMarkers, sourcePaidPrintedSpiderProgram_run,
        List.length_replicate]
      simp

end SymPlGH.Bridge
