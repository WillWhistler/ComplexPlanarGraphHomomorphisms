module

public import SymPlGH.Source.Numeric.NumericPhysicalPrefixChargeWordProgram
public import SymPlGH.Source.Numeric.NumericPhysicalPrefixSitesProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid packet of physical signed charge-prefix words

The physical site printer supplies a framed list of numbered local
prefix sites. One retained source is then passed through the exact
site-word program for each site. Every output row carries its site
identifier, so its meaning is independent of the enumeration order.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_numericPhysicalPrefixChargePacketProgram := natBitEncoding
abbrev NumericPhysicalPrefixChargePacketProgram.B := boolBitEncoding
open NumericPhysicalPrefixChargePacketProgram
abbrev LN_numericPhysicalPrefixChargePacketProgram := listBitEncoding N_numericPhysicalPrefixChargePacketProgram
abbrev NumericPhysicalPrefixChargePacketProgram.NN := prodBitEncoding N_numericPhysicalPrefixChargePacketProgram N_numericPhysicalPrefixChargePacketProgram
private abbrev LNN := listBitEncoding NN
abbrev NumericPhysicalPrefixChargePacketProgram.LP := listBitEncoding (prodBitEncoding N_numericPhysicalPrefixChargePacketProgram B)
abbrev RecordEncoding := prodBitEncoding NN LP
abbrev NumericPhysicalPrefixChargePacketProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN_numericPhysicalPrefixChargePacketProgram LN_numericPhysicalPrefixChargePacketProgram) N_numericPhysicalPrefixChargePacketProgram
abbrev InputEncoding_numericPhysicalPrefixChargePacketProgram :=
  prodBitEncoding HeaderEncoding LN_numericPhysicalPrefixChargePacketProgram
abbrev NumericPhysicalPrefixChargePacketProgram.Header := (List ℕ × List ℕ) × ℕ
abbrev NumericPhysicalPrefixChargePacketProgram.Input := Header × List ℕ

/-- The numeric site and its computed signed charge word. -/
noncomputable def numericPhysicalPrefixChargePacketCell :
    Program (Input × (ℕ × ℕ))
      ((ℕ × ℕ) × List (ℕ × Bool))
      (prodBitEncoding InputEncoding_numericPhysicalPrefixChargePacketProgram NN) RecordEncoding := by
  let site : Program _ _ (prodBitEncoding InputEncoding_numericPhysicalPrefixChargePacketProgram NN) NN :=
    projectSecond InputEncoding_numericPhysicalPrefixChargePacketProgram NN
  let word : Program _ _ (prodBitEncoding InputEncoding_numericPhysicalPrefixChargePacketProgram NN) LP :=
    numericPhysicalPrefixChargeWordAtVertexProgram.comp
      (associateRightProduct HeaderEncoding LN_numericPhysicalPrefixChargePacketProgram NN)
  exact site.fanout word

/-- Each packet cell pairs a site with its prefix charge word. -/
@[simp] theorem numericPhysicalPrefixChargePacketCell_run
    (header : Header) (rotation : List ℕ)
    (site : ℕ × ℕ) :
    numericPhysicalPrefixChargePacketCell.run
      ((header, rotation), site) =
      (site,
        numericPhysicalPrefixChargeWordAtVertexProgram.run
          (header, (rotation, site))) := by
  rfl

/-- Print every physical local-prefix site with its signed charge
word in standard TM2 time. -/
noncomputable def numericPhysicalPrefixChargePacketProgram :
    Program Input (List ((ℕ × ℕ) × List (ℕ × Bool)))
      InputEncoding_numericPhysicalPrefixChargePacketProgram (listBitEncoding RecordEncoding) :=
  (retainedWordRow numericPhysicalPrefixChargePacketCell).comp
    ((Program.identity InputEncoding_numericPhysicalPrefixChargePacketProgram).fanout
      numericPhysicalPrefixSitesProgram)

/-- The packet lists every prefix site with its charge word. -/
@[simp] theorem numericPhysicalPrefixChargePacketProgram_run
    (header : Header) (rotation : List ℕ) :
    numericPhysicalPrefixChargePacketProgram.run
      (header, rotation) =
      (numericPhysicalPrefixSitesProgram.run
        (header, rotation)).map fun site =>
          (site,
            numericPhysicalPrefixChargeWordAtVertexProgram.run
              (header, (rotation, site))) := by
  simp [numericPhysicalPrefixChargePacketProgram]

end SymPlGH.Source
