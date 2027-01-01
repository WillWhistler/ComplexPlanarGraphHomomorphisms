module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveTerminalOuterContinuations
public import SymPlGH.Complexity.Structured.SumInject
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.OptionTag

/-!
# Public terminal support packet

The physical extension check produces a one-bit tagged packet for a
shared-layout terminal machine. On support it carries the original public
source. On failure it carries the already computed empty-type result. Both
packet candidates are constructed by polynomial-time word programs, so
eager selection here performs no weighted-ray query.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdaptiveTerminalSetupPacket (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdaptiveTerminalSetupPacket (d : ℕ) := listBitEncoding (F_caiChenAdaptiveTerminalSetupPacket d)
abbrev Rows_caiChenAdaptiveTerminalSetupPacket (d : ℕ) := listBitEncoding (Row_caiChenAdaptiveTerminalSetupPacket d)
abbrev CaiChenAdaptiveTerminalSetupPacket.Cache (d : ℕ) := listBitEncoding (Rows_caiChenAdaptiveTerminalSetupPacket d)
open CaiChenAdaptiveTerminalSetupPacket
abbrev CaiChenAdaptiveTerminalSetupPacket.Frame (d : ℕ) :=
  prodBitEncoding (listBitEncoding unitBitEncoding) (Rows_caiChenAdaptiveTerminalSetupPacket d)
noncomputable abbrev CaiChenAdaptiveTerminalSetupPacket.Registry {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding (listBitEncoding P.bitEncoding)
noncomputable abbrev Base_caiChenAdaptiveTerminalSetupPacket {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (checkedRawCSPBitEncoding L) natBitEncoding
noncomputable abbrev CaiChenAdaptiveTerminalSetupPacket.Request {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Base_caiChenAdaptiveTerminalSetupPacket P L)
    (prodBitEncoding (Frame d) (Row_caiChenAdaptiveTerminalSetupPacket d))
noncomputable abbrev CaiChenAdaptiveTerminalSetupPacket.Source {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding
    (prodBitEncoding (Request P L) (Cache d))
    (Registry P)
noncomputable abbrev CaiChenAdaptiveTerminalSetupPacket.GuardInput {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Source P L) (optionBitEncoding (Row_caiChenAdaptiveTerminalSetupPacket d))
noncomputable abbrev CaiChenAdaptiveTerminalSetupPacket.Result {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (Registry P)
    (prodBitEncoding (Cache d) (Row_caiChenAdaptiveTerminalSetupPacket d))

abbrev CaiChenAdaptiveTerminalSetupPacket.SourceValue {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  ((((CheckedRawCSP L × ℕ) ×
      ((List Unit × List (List (Fin d))) × List (Fin d))) ×
      List (List (List (Fin d)))) × List (List P.K))
abbrev CaiChenAdaptiveTerminalSetupPacket.ResultValue {d : ℕ}
    (P : Presentation d) :=
  List (List P.K) ×
    (List (List (List (Fin d))) × List (Fin d))

/-- A support-tagged packet with source on the supported side and
the empty weighted type on the unsupported side. -/
noncomputable def publicAdaptiveTerminalGuardPacketProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program
      (SourceValue P L × Option (List (Fin d)))
      (SourceValue P L ⊕ ResultValue P)
      (GuardInput P L)
      (sumBitEncoding (Source P L) (Result P)) := by
  let S := Source P L
  let R := Row_caiChenAdaptiveTerminalSetupPacket d
  let In := GuardInput P L
  let Out := sumBitEncoding S (Result P)
  let source : Program _ (SourceValue P L) In S :=
    projectFirst S (optionBitEncoding R)
  let extension : Program _ (Option (List (Fin d)))
      In (optionBitEncoding R) :=
    projectSecond S (optionBitEncoding R)
  let supported : Program _ _ In Out :=
    (sumInl S (Result P)).comp source
  let unsupported : Program _ _ In Out :=
    (sumInr S (Result P)).comp
      (publicAdaptiveUnsupportedTerminalProgram P L)
  let flag : Program _ Bool In boolBitEncoding :=
    (optionIsSome R).comp extension
  exact (selectByBool Out).comp
    (flag.fanout (supported.fanout unsupported))

/-- The terminal guard packet dispatches on whether an extension is present. -/
@[simp] theorem publicAdaptiveTerminalGuardPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (source : SourceValue P L)
    (extension : Option (List (Fin d))) :
    (publicAdaptiveTerminalGuardPacketProgram P L).run
        (source, extension) =
      if extension.isSome then Sum.inl source
      else Sum.inr (source.2, (source.1.2, [])) := by
  rfl

/-- Compute the support-tagged packet directly from the public CSP,
frame, registry, and cache. This setup never calls the numeric scalar
program used by the supported terminal continuation. -/
noncomputable def publicAdaptiveTerminalSetupPacketProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (SourceValue P L)
      (SourceValue P L ⊕ ResultValue P)
      (Source P L)
      (sumBitEncoding (Source P L) (Result P)) :=
  (publicAdaptiveTerminalGuardPacketProgram P L).comp
    ((Program.identity (Source P L)).fanout
      (publicAdaptivePhysicalExtensionProgram P L
        default operation))

/-- The terminal setup program computes the terminal setup packet. -/
@[simp] theorem publicAdaptiveTerminalSetupPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (source : SourceValue P L) :
    (publicAdaptiveTerminalSetupPacketProgram
      P L default operation).run source =
      if (publicAdaptivePhysicalExtensionProgram
        P L default operation).run source |>.isSome
      then Sum.inl source
      else Sum.inr (source.2, (source.1.2, [])) := by
  rfl

end SymPlGH.Problem.CaiChen
