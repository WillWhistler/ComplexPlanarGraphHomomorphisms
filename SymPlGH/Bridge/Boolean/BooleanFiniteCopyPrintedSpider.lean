module

public import SymPlGH.Bridge.Boolean.BooleanFiniteCopyPrintedStep
public import SymPlGH.Bridge.Palette.PaletteEvenFullCrossingCapValue
public import SymPlGH.Diagram.OrderedGadgetTwoClosureCastCode

/-!
# Physical copy spiders built from the printed fork step

Degree zero and one use fixed actual seeds. Every higher degree uses
the positive-head planar fork step whose complete code has a uniform
standard-TM2 printer. This physical family has the same equality
tensor as the direct copy-row signature.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured

variable {K : Type} [Field K] (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette)

/-- A recursive actual spider whose positive-head steps match the
uniform encoded fork writer. -/
noncomputable def printedCopySpider : (degree : ℕ) →
    PaletteFormalBoundary palette
      (fun _ : Fin (degree + 1) => true) :=
  Nat.twoStepInduction
    (spider palette resource 0)
    (spider palette resource 1)
    (fun n _ old =>
      (printedCopyStep palette resource (n + 1)
        (Nat.zero_lt_succ n) old).castUniform true (by omega))

/-- The printed copy spider of degree zero is the spider of degree zero. -/
@[simp] theorem printedCopySpider_zero :
    printedCopySpider palette resource 0 = spider palette resource 0 := rfl

/-- The printed copy spider of degree one is the spider of degree one. -/
@[simp] theorem printedCopySpider_one :
    printedCopySpider palette resource 1 = spider palette resource 1 := rfl

/-- The printed copy spider of degree `n + 2` is the fork step applied to the spider of degree `n +
    1`. -/
theorem printedCopySpider_more (n : ℕ) :
    printedCopySpider palette resource (n + 2) =
      (printedCopyStep palette resource (n + 1)
        (Nat.zero_lt_succ n)
        (printedCopySpider palette resource (n + 1))).castUniform
          true (by omega) := rfl

/-- The uniform TM2 fork step prints the complete next physical
copy-spider code for every degree at least one. -/
theorem spiderStepRawProgram_run_printedSpider
    (n : ℕ)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K 2 arity)) :
    (spiderStepRawProgram palette resource signatureEncoding).run
        ⟨⟨(n + 1) + 1,
          (printedCopySpider palette resource (n + 1)).gadget⟩,
          Nat.zero_lt_succ (n + 1)⟩ =
      ⟨(n + 2) + 1,
        (printedCopySpider palette resource (n + 2)).gadget⟩ := by
  apply (anyWidthGadgetBitEncoding signatureEncoding).encode_injective
  rw [spiderStepRawProgram_encode_printed]
  rw [printedCopySpider_more]
  change (SymPlGH.Diagram.LabelledCode.rawBackedBitEncoding
      signatureEncoding).encode
        (printedCopyStep palette resource (n + 1)
          (Nat.zero_lt_succ n)
          (printedCopySpider palette resource (n + 1))).gadget.toLabelledCode =
    (SymPlGH.Diagram.LabelledCode.rawBackedBitEncoding
      signatureEncoding).encode
        (((printedCopyStep palette resource (n + 1)
          (Nat.zero_lt_succ n)
          (printedCopySpider palette resource (n + 1))).castUniform
            true (by omega : (n + 1) + 2 = (n + 2) + 1)).gadget.toLabelledCode)
  simp only [PaletteFormalBoundary.castUniform,
    PaletteFormalBoundary.relabelColour,
    PaletteFormalBoundary.castPortCount,
    toLabelledCode_castPortCount]

/-- Every printed spider is an actual planar equality tensor,
including the isolated-variable seed. -/
theorem printedCopySpider_value (degree : ℕ)
    (assignment : Fin (degree + 1) → Fin 2) :
    (printedCopySpider palette resource degree).sourceValue assignment =
      if ∀ i, assignment i = assignment (Fin.last degree)
      then 1 else 0 := by
  induction degree using Nat.twoStepInduction with
  | zero =>
      simpa only [printedCopySpider_zero] using
        (spider_value palette resource 0 assignment)
  | one =>
      simpa only [printedCopySpider_one] using
        (spider_value palette resource 1 assignment)
  | more n _ ih =>
      rw [printedCopySpider_more,
        PaletteFormalBoundary.sourceValue_castUniform]
      have hstep := printedCopyStep_equal_value_all palette resource
        (n + 1) (Nat.zero_lt_succ n)
        (printedCopySpider palette resource (n + 1)) ih
        (assignment ∘ Fin.cast (by omega : (n + 1) + 2 = (n + 2) + 1))
      simpa only [castUniformValue, Function.comp_apply,
        Fin.cast_eq_self] using hstep

end SymPlGH.Bridge
