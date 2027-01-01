module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarUnaryCapValue
public import SymPlGH.Problem.CaiChen.CaiChenMarginalFieldBitCap
public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarCallBitCap

/-!
# Scalar-independent runtime packet-stack source

The source-paid stack predicate certifies all completed packet
levels without naming any particular row-scalar client. One fixed
TM2 reads its runtime length and asks the guarded controller for a
coordinate at that successor suffix.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The source of a runtime packet stack. -/
abbrev SourcePaidPacketStackSource
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :=
  {source : CheckedRawCSP L ×
      OriginalMarginalPacketStack P L //
    IsSourcePaidOriginalMarginalPacketStack P L fallback
      operation source.1 source.2}

/-- The bit encoding of packet-stack sources. -/
noncomputable abbrev sourcePaidPacketStackSourceEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :=
  BitEncoding.restrict
    (prodBitEncoding (checkedRawCSPBitEncoding L)
      (originalMarginalPacketStackEncoding P L))
    (fun source =>
      IsSourcePaidOriginalMarginalPacketStack P L fallback
        operation source.1 source.2)

set_option maxRecDepth 4096

/-- A single costed successor-coordinate call, with a scalar-free
physical source encoding. The stack may be empty at the root. -/
noncomputable def sourcePaidSuccessorScalarProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (capConstant capExponent : ℕ) :
    Program
      (SourcePaidPacketStackSource P L fallback operation ×
        (List (Fin d) × Fin d)) P.K
      (prodBitEncoding
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (prodBitEncoding
          (listBitEncoding (finBitEncoding d))
          (finBitEncoding d))) P.bitEncoding := by
  let C := checkedRawCSPBitEncoding L
  let Stack := originalMarginalPacketStackEncoding P L
  let Pair := prodBitEncoding C Stack
  let Source := sourcePaidPacketStackSourceEncoding P L
    fallback operation
  let A := listBitEncoding (finBitEncoding d)
  let D := finBitEncoding d
  let Tail := prodBitEncoding A D
  let In := prodBitEncoding Source Tail
  let source : Program _ _ In Source :=
    projectFirst Source Tail
  let raw : Program _ (CheckedRawCSP L ×
      OriginalMarginalPacketStack P L) In Pair :=
    (Program.eraseSubtype Pair
      (fun source =>
        IsSourcePaidOriginalMarginalPacketStack P L
          fallback operation source.1 source.2)).comp
      source
  let checked : Program _ (CheckedRawCSP L) In C :=
    (projectFirst C Stack).comp raw
  let stack : Program _ (OriginalMarginalPacketStack P L)
      In Stack := (projectSecond C Stack).comp raw
  let level : Program _ ℕ In natBitEncoding :=
    (lengthFramedList
      (originalMarginalPacketRecordEncoding P L)).comp
        stack
  let tail : Program _ (List (Fin d) × Fin d) In Tail :=
    projectSecond Source Tail
  let pre : Program _ (List (Fin d)) In A :=
    (projectFirst A D).comp tail
  let colour : Program _ (Fin d) In D :=
    (projectSecond A D).comp tail
  let call := checked.fanout
    (stack.fanout (level.fanout (pre.fanout colour)))
  exact (physicalGuardedScalarUnaryCapValueProgram P L
    fallback operation capConstant capExponent).comp call

/-- The successor scalar program computes one successor scalar. -/
@[simp] theorem sourcePaidSuccessorScalarProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (capConstant capExponent : ℕ)
    (source : SourcePaidPacketStackSource P L fallback
      operation)
    (pre : List (Fin d)) (colour : Fin d) :
    (sourcePaidSuccessorScalarProgram P L fallback
      operation capConstant capExponent).run
        (source, (pre, colour)) =
      (physicalGuardedScalarUnaryCapValueProgram P L
        fallback operation capConstant capExponent).run
          (source.val.1,
            (source.val.2,
              (source.val.2.length, (pre, colour)))) := by
  rfl

/-- One fixed pair of unary-cap coefficients serves all source-paid
stacks and all arity-correct successor queries. -/
theorem exists_sourcePaidSuccessorScalarProgram_exact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    ∃ capConstant capExponent : ℕ,
      ∀ (source : SourcePaidPacketStackSource P L fallback
          operation)
        (pre : List (Fin d)) (colour : Fin d),
      (pre.length + 1) + source.val.2.length =
        source.val.1.val.variableCount →
      (sourcePaidSuccessorScalarProgram P L fallback
        operation capConstant capExponent).run
          (source, (pre, colour)) =
        suffixMarginal (rawListWeight L source.val.1)
          source.val.2.length (pre ++ [colour]) := by
  obtain ⟨capConstant, capExponent, hexact⟩ :=
    exists_physicalGuardedScalarUnaryCapValueProgram_exact
      P L fallback operation
  refine ⟨capConstant, capExponent, ?_⟩
  intro source pre colour hcount
  rw [sourcePaidSuccessorScalarProgram_run]
  exact hexact source.val.1 source.val.2 source.property
    source.val.2.length pre colour (le_refl _) hcount

end SymPlGH.Problem.CaiChen
