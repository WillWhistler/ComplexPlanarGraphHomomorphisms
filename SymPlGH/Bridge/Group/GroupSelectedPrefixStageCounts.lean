module

public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.UnaryBoundedSubtraction
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Diagram.OrderedGadgetBoundaryWidthMachine

/-!
# Source-paid counts for a selected prefix-record stage

At physical arity `n` and selected slot `m`, the first boundary cut
passes the `n-(m+1)` later physical ports. The restoring cut passes
the old record block, the new cable, and the earlier physical ports.
Both counts are printed in unary from unary `n` and `m`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

/-- Print both cyclic cut lengths for one selected-prefix stage. The
fixed `k` is the charged-cable width minus one. -/
noncomputable def selectedPrefixStageCutCounts (k : ℕ) :
    Program (ℕ × ℕ) (ℕ × ℕ)
      (prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding)
      (prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding) := by
  let input := prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding
  let n := projectFirst unaryNatBitEncoding unaryNatBitEncoding
  let m := projectSecond unaryNatBitEncoding unaryNatBitEncoding
  let one := constant input unaryNatBitEncoding 1
  let cableWidth := constant input unaryNatBitEncoding (k+1)
  let mPlusOne := addUnary.comp (m.fanout one)
  let later := boundedUnarySubtract.comp
    ((unaryToBinary.comp mPlusOne).fanout n)
  let oldRecordWidth := mulUnary.comp (m.fanout cableWidth)
  let withNewCable := addUnary.comp
    (oldRecordWidth.fanout cableWidth)
  let restore := addUnary.comp (withNewCable.fanout mPlusOne)
  exact later.fanout restore

/-- The cut counts of a selected prefix stage on `(n, m)` are `n - (m + 1)` and `m * (k + 1) + (k +
    1) + (m + 1)`. -/
@[simp] theorem selectedPrefixStageCutCounts_run
    (k n m : ℕ) :
    (selectedPrefixStageCutCounts k).run (n, m) =
      (n-(m+1), (m*(k+1)+(k+1))+(m+1)) := by
  simp [selectedPrefixStageCutCounts]

/-- Read the current boundary width from the complete raw-backed host
code, subtract the source-paid old-record block, and print the two
cyclic cut lengths. -/
noncomputable def selectedPrefixStageCutCountsFromHost
    {F : Type} {d : ℕ} (k : ℕ)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (AnyWidthGadget F d × ℕ) (ℕ × ℕ)
      (prodBitEncoding (anyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding)
      (prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding) := by
  let gadgetEncoding := anyWidthGadgetBitEncoding signatureEncoding
  let input := prodBitEncoding gadgetEncoding unaryNatBitEncoding
  let host := projectFirst gadgetEncoding unaryNatBitEncoding
  let m := projectSecond gadgetEncoding unaryNatBitEncoding
  let width := (anyWidthGadgetWidthProgram signatureEncoding).comp host
  let cableWidth := constant input unaryNatBitEncoding (k+1)
  let oldRecordWidth := mulUnary.comp (m.fanout cableWidth)
  let originalArity := boundedUnarySubtract.comp
    ((unaryToBinary.comp oldRecordWidth).fanout width)
  exact (selectedPrefixStageCutCounts k).comp
    (originalArity.fanout m)

/-- The cut counts program computes the stage cut counts. -/
@[simp] theorem selectedPrefixStageCutCountsFromHost_run
    {F : Type} {d : ℕ} (k : ℕ)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (host : AnyWidthGadget F d) (m : ℕ) :
    (selectedPrefixStageCutCountsFromHost k
      signatureEncoding).run (host, m) =
      ((host.1-m*(k+1))-(m+1),
        (m*(k+1)+(k+1))+(m+1)) := by
  simp [selectedPrefixStageCutCountsFromHost]

/-- Print the inner cable-record cut length from the complete host
code and the unary passage count. This is the trailing block length
in `rotatePartialPassageToRecord`. -/
noncomputable def recordCableInnerCutCountFromHost
    {F : Type} {d : ℕ} (k : ℕ)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (AnyWidthGadget F d × ℕ) ℕ
      (prodBitEncoding (anyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding)
      unaryNatBitEncoding := by
  let gadgetEncoding := anyWidthGadgetBitEncoding signatureEncoding
  let input := prodBitEncoding gadgetEncoding unaryNatBitEncoding
  let host := projectFirst gadgetEncoding unaryNatBitEncoding
  let m := projectSecond gadgetEncoding unaryNatBitEncoding
  let width := (anyWidthGadgetWidthProgram signatureEncoding).comp host
  let one := constant input unaryNatBitEncoding 1
  let mPlusOne := addUnary.comp (m.fanout one)
  let prefixWidth := boundedUnarySubtract.comp
    ((unaryToBinary.comp mPlusOne).fanout width)
  let cableWidth := constant input unaryNatBitEncoding (k+1)
  exact addUnary.comp (prefixWidth.fanout cableWidth)

/-- On a host of width `w` and stage `m`, the record cable inner cut count is `(w - (m + 1)) + (k +
    1)`. -/
@[simp] theorem recordCableInnerCutCountFromHost_run
    {F : Type} {d : ℕ} (k : ℕ)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (host : AnyWidthGadget F d) (m : ℕ) :
    (recordCableInnerCutCountFromHost k signatureEncoding).run
      (host, m) = (host.1-(m+1))+(k+1) := by
  simp [recordCableInnerCutCountFromHost]

end SymPlGH.Bridge
