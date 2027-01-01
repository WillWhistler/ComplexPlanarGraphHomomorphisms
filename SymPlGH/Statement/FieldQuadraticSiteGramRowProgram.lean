module

public import SymPlGH.Statement.FieldQuadraticGramRowProgram
public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Source-paid Gram rows from site-value lists

For each requested generator pair, the input supplies four framed
site-value lists: at the feasible base, the sum of the two lifted
generators, and each generator separately. The machine multiplies
each list in the fixed exact field, normalizes the three candidate
products by the base product, and computes the Gram entry. Every
source value, including the repeated base list, is charged to the
input word. An official site-value printer remains a separate input.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

noncomputable abbrev SiteValuesEncoding :
    BitEncoding (List P.K) :=
  listBitEncoding P.bitEncoding

noncomputable abbrev SiteGramPacketEncoding :
    BitEncoding
      (List P.K × (List P.K × (List P.K × List P.K))) :=
  let L := SiteValuesEncoding P
  prodBitEncoding L (prodBitEncoding L (prodBitEncoding L L))

/-- Normalize one candidate's site-product by the feasible base's
site-product. -/
noncomputable def Presentation.fieldSitePhaseProgram :
    Program (List P.K × List P.K) P.K
      (prodBitEncoding (SiteValuesEncoding P)
        (SiteValuesEncoding P)) P.bitEncoding := by
  let L := SiteValuesEncoding P
  let base : Program _ _ (prodBitEncoding L L) P.bitEncoding :=
    P.fieldListProduct.comp (projectFirst L L)
  let candidate : Program _ _ (prodBitEncoding L L)
      P.bitEncoding :=
    P.fieldListProduct.comp (projectSecond L L)
  exact P.divisionProgram.comp (candidate.fanout base)

/-- Running `P.fieldSitePhaseProgram` on `(base, candidate)` returns `candidate.prod / base.prod`. -/
@[simp] theorem Presentation.fieldSitePhaseProgram_run
    (base candidate : List P.K) :
    P.fieldSitePhaseProgram.run (base, candidate) =
      candidate.prod / base.prod := rfl

/-- Three normalized phases from four source-paid site-value lists.
The candidate lists represent the sum and the two summands. -/
noncomputable def Presentation.fieldSitePhaseTripleProgram :
    Program
      (List P.K × (List P.K × (List P.K × List P.K)))
      (P.K × (P.K × P.K))
      (SiteGramPacketEncoding P)
      (prodBitEncoding P.bitEncoding
        (prodBitEncoding P.bitEncoding P.bitEncoding)) := by
  let L := SiteValuesEncoding P
  let LL := prodBitEncoding L L
  let T := prodBitEncoding L (prodBitEncoding L LL)
  let base : Program _ _ T L := projectFirst L (prodBitEncoding L LL)
  let rest : Program _ _ T (prodBitEncoding L LL) :=
    projectSecond L (prodBitEncoding L LL)
  let sumRows : Program _ _ T L :=
    (projectFirst L LL).comp rest
  let twoRows : Program _ _ T LL :=
    (projectSecond L LL).comp rest
  let leftRows : Program _ _ T L :=
    (projectFirst L L).comp twoRows
  let rightRows : Program _ _ T L :=
    (projectSecond L L).comp twoRows
  let phaseSum := P.fieldSitePhaseProgram.comp
    (base.fanout sumRows)
  let phaseLeft := P.fieldSitePhaseProgram.comp
    (base.fanout leftRows)
  let phaseRight := P.fieldSitePhaseProgram.comp
    (base.fanout rightRows)
  exact phaseSum.fanout (phaseLeft.fanout phaseRight)

/-- The site phase triple divides the three products by the base product. -/
@[simp] theorem Presentation.fieldSitePhaseTripleProgram_run
    (packet : List P.K ×
      (List P.K × (List P.K × List P.K))) :
    P.fieldSitePhaseTripleProgram.run packet =
      (packet.2.1.prod / packet.1.prod,
        (packet.2.2.1.prod / packet.1.prod,
          packet.2.2.2.prod / packet.1.prod)) := rfl

/-- One Gram entry from the three normalized phases. -/
noncomputable def Presentation.fieldSiteGramEntryProgram :
    Program
      (List P.K × (List P.K × (List P.K × List P.K)))
      P.K (SiteGramPacketEncoding P) P.bitEncoding :=
  P.fieldQuadraticGramEntryProgram.comp
    P.fieldSitePhaseTripleProgram

/-- The site Gram entry is the first phase divided by the product of the other two. -/
@[simp] theorem Presentation.fieldSiteGramEntryProgram_run
    (packet : List P.K ×
      (List P.K × (List P.K × List P.K))) :
    P.fieldSiteGramEntryProgram.run packet =
      (packet.2.1.prod / packet.1.prod) /
        ((packet.2.2.1.prod / packet.1.prod) *
          (packet.2.2.2.prod / packet.1.prod)) := rfl

/-- The field phase triples printed from all supplied site packets. -/
noncomputable def Presentation.fieldSitePhaseTripleRowProgram :
    Program
      (List (List P.K ×
        (List P.K × (List P.K × List P.K))))
      (List (P.K × (P.K × P.K)))
      (listBitEncoding (SiteGramPacketEncoding P))
      (listBitEncoding
        (prodBitEncoding P.bitEncoding
          (prodBitEncoding P.bitEncoding P.bitEncoding))) :=
  mapFramedList P.fieldSitePhaseTripleProgram

/-- The phase triple program divides each of the three products by the base product. -/
@[simp] theorem Presentation.fieldSitePhaseTripleRowProgram_run
    (packets : List (List P.K ×
      (List P.K × (List P.K × List P.K)))) :
    P.fieldSitePhaseTripleRowProgram.run packets =
      packets.map fun packet =>
        (packet.2.1.prod / packet.1.prod,
          (packet.2.2.1.prod / packet.1.prod,
            packet.2.2.2.prod / packet.1.prod)) := by
  simp [fieldSitePhaseTripleRowProgram]

/-- An arbitrary framed row of source-paid site packets. -/
noncomputable def Presentation.fieldSiteGramRowProgram :
    Program
      (List (List P.K ×
        (List P.K × (List P.K × List P.K))))
      (List P.K)
      (listBitEncoding (SiteGramPacketEncoding P))
      (listBitEncoding P.bitEncoding) :=
  P.fieldQuadraticGramRowProgram.comp
    P.fieldSitePhaseTripleRowProgram

/-- The site Gram row program computes the Gram ratio of the three normalized products. -/
@[simp] theorem Presentation.fieldSiteGramRowProgram_run
    (packets : List (List P.K ×
      (List P.K × (List P.K × List P.K)))) :
    P.fieldSiteGramRowProgram.run packets =
      packets.map fun packet =>
        (packet.2.1.prod / packet.1.prod) /
          ((packet.2.2.1.prod / packet.1.prod) *
            (packet.2.2.2.prod / packet.1.prod)) := by
  simp [fieldSiteGramRowProgram]

end SymPlGH.Statement
