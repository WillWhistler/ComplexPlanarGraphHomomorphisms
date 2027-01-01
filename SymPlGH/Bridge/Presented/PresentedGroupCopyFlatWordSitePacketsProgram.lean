module

public import SymPlGH.Bridge.Presented.PresentedGroupCopyFlatWordSiteValuesProgram
public import SymPlGH.Statement.FieldQuadraticSiteGramRowProgram

/-!
# Source-paid site packets from four flat Smith words

Each packet carries the flat word of a feasible base and of three
specified translates. The fixed-product decoder prints each
physical assignment word, and the official site-value machine prints
all local values. The source pays for every flat word and repeated
base word. No semantic lift is chosen by this program.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)
variable {G : Type*} [AddCommGroup G]

abbrev N_presentedGroupCopyFlatWordSitePacketsProgram := natBitEncoding
abbrev LN_presentedGroupCopyFlatWordSitePacketsProgram := listBitEncoding N_presentedGroupCopyFlatWordSitePacketsProgram
abbrev PresentedGroupCopyFlatWordSitePacketsProgram.FL := prodBitEncoding LN_presentedGroupCopyFlatWordSitePacketsProgram (prodBitEncoding LN_presentedGroupCopyFlatWordSitePacketsProgram
  (prodBitEncoding LN_presentedGroupCopyFlatWordSitePacketsProgram LN_presentedGroupCopyFlatWordSitePacketsProgram))
open PresentedGroupCopyFlatWordSitePacketsProgram
abbrev LFL := listBitEncoding FL
noncomputable abbrev FV_presentedGroupCopyFlatWordSitePacketsProgram := listBitEncoding P.bitEncoding
noncomputable abbrev SV := prodBitEncoding (FV_presentedGroupCopyFlatWordSitePacketsProgram P)
  (prodBitEncoding (FV_presentedGroupCopyFlatWordSitePacketsProgram P) (prodBitEncoding (FV_presentedGroupCopyFlatWordSitePacketsProgram P) (FV_presentedGroupCopyFlatWordSitePacketsProgram P)))
noncomputable abbrev LSV := listBitEncoding (SV P)

/-- Four decoded official site lists from four source-paid flat
common-modulus words. -/
noncomputable def FixedAffineProductPresentation.officialFlatWordSitePacketProgram
    (C : FixedAffineProductPresentation G)
    (affineBasis : Fin d ≃ G) :
    Program
      (PlaneInput P ×
        (List ℕ × (List ℕ × (List ℕ × List ℕ))))
      (List P.K ×
        (List P.K × (List P.K × List P.K)))
      (prodBitEncoding (planeInputBitEncoding P) FL)
      (SV P) := by
  let In := prodBitEncoding (planeInputBitEncoding P) FL
  let plane : Program _ (PlaneInput P) In
      (planeInputBitEncoding P) :=
    projectFirst (planeInputBitEncoding P) FL
  let packet : Program _
      (List ℕ × (List ℕ × (List ℕ × List ℕ))) In FL :=
    projectSecond (planeInputBitEncoding P) FL
  let rest : Program _ (List ℕ × (List ℕ × List ℕ)) In
      (prodBitEncoding LN_presentedGroupCopyFlatWordSitePacketsProgram (prodBitEncoding LN_presentedGroupCopyFlatWordSitePacketsProgram LN_presentedGroupCopyFlatWordSitePacketsProgram)) :=
    (projectSecond LN_presentedGroupCopyFlatWordSitePacketsProgram (prodBitEncoding LN_presentedGroupCopyFlatWordSitePacketsProgram (prodBitEncoding LN_presentedGroupCopyFlatWordSitePacketsProgram LN_presentedGroupCopyFlatWordSitePacketsProgram))).comp
      packet
  let tail : Program _ (List ℕ × List ℕ) In
      (prodBitEncoding LN_presentedGroupCopyFlatWordSitePacketsProgram LN_presentedGroupCopyFlatWordSitePacketsProgram) :=
    (projectSecond LN_presentedGroupCopyFlatWordSitePacketsProgram (prodBitEncoding LN_presentedGroupCopyFlatWordSitePacketsProgram LN_presentedGroupCopyFlatWordSitePacketsProgram)).comp rest
  let base : Program _ (List ℕ) In LN_presentedGroupCopyFlatWordSitePacketsProgram :=
    (projectFirst LN_presentedGroupCopyFlatWordSitePacketsProgram (prodBitEncoding LN_presentedGroupCopyFlatWordSitePacketsProgram (prodBitEncoding LN_presentedGroupCopyFlatWordSitePacketsProgram LN_presentedGroupCopyFlatWordSitePacketsProgram))).comp
      packet
  let sum : Program _ (List ℕ) In LN_presentedGroupCopyFlatWordSitePacketsProgram :=
    (projectFirst LN_presentedGroupCopyFlatWordSitePacketsProgram (prodBitEncoding LN_presentedGroupCopyFlatWordSitePacketsProgram LN_presentedGroupCopyFlatWordSitePacketsProgram)).comp rest
  let first : Program _ (List ℕ) In LN_presentedGroupCopyFlatWordSitePacketsProgram :=
    (projectFirst LN_presentedGroupCopyFlatWordSitePacketsProgram LN_presentedGroupCopyFlatWordSitePacketsProgram).comp tail
  let second : Program _ (List ℕ) In LN_presentedGroupCopyFlatWordSitePacketsProgram :=
    (projectSecond LN_presentedGroupCopyFlatWordSitePacketsProgram LN_presentedGroupCopyFlatWordSitePacketsProgram).comp tail
  let sites (word : Program _ (List ℕ) In LN_presentedGroupCopyFlatWordSitePacketsProgram) :
      Program _ (List P.K) In (FV_presentedGroupCopyFlatWordSitePacketsProgram P) :=
    (C.officialFlatWordSiteValuesProgram P affineBasis).comp
      (plane.fanout word)
  exact (sites base).fanout
    ((sites sum).fanout ((sites first).fanout (sites second)))

/-- The site packet program computes the site values of a flat word packet. -/
@[simp] theorem FixedAffineProductPresentation.officialFlatWordSitePacketProgram_run
    (C : FixedAffineProductPresentation G)
    (affineBasis : Fin d ≃ G)
    (input : PlaneInput P)
    (packet : List ℕ × (List ℕ × (List ℕ × List ℕ))) :
    (C.officialFlatWordSitePacketProgram P affineBasis).run
      (input, packet) =
      ((C.officialFlatWordSiteValuesProgram P affineBasis).run
          (input, packet.1),
        ((C.officialFlatWordSiteValuesProgram P affineBasis).run
            (input, packet.2.1),
          ((C.officialFlatWordSiteValuesProgram P affineBasis).run
              (input, packet.2.2.1),
            (C.officialFlatWordSiteValuesProgram P affineBasis).run
              (input, packet.2.2.2)))) := by
  simp [officialFlatWordSitePacketProgram]

/-- Scan a complete source-paid framed list of four-word packets. -/
noncomputable def FixedAffineProductPresentation.officialFlatWordSitePacketsProgram
    (C : FixedAffineProductPresentation G)
    (affineBasis : Fin d ≃ G) :
    Program
      (PlaneInput P ×
        List (List ℕ × (List ℕ × (List ℕ × List ℕ))))
      (List (List P.K ×
        (List P.K × (List P.K × List P.K))))
      (prodBitEncoding (planeInputBitEncoding P) LFL)
      (LSV P) :=
  retainedWordRow
    (C.officialFlatWordSitePacketProgram P affineBasis)

/-- The site packets program writes the flat word site packets. -/
@[simp] theorem FixedAffineProductPresentation.officialFlatWordSitePacketsProgram_run
    (C : FixedAffineProductPresentation G)
    (affineBasis : Fin d ≃ G)
    (input : PlaneInput P)
    (packets : List (List ℕ ×
      (List ℕ × (List ℕ × List ℕ)))) :
    (C.officialFlatWordSitePacketsProgram P affineBasis).run
      (input, packets) =
      packets.map fun packet =>
        (C.officialFlatWordSitePacketProgram P affineBasis).run
          (input, packet) := rfl

end SymPlGH.Bridge
