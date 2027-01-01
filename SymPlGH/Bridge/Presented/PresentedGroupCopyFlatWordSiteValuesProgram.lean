module

public import SymPlGH.Bridge.Presented.PresentedGroupCopyOfficialSiteValueProgram
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOfficialLabels
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Site values from source-paid flat Smith words

A flat common-modulus word is decoded to a physical edge-label word by
the fixed-product decoder. The resulting official assignment
word is scanned against the fixed palette. A semantic exactness theorem
requires an explicit equality between the supplied flat word and the
costed encoding of a typed group assignment.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)
variable {G : Type*} [AddCommGroup G]

abbrev N_presentedGroupCopyFlatWordSiteValuesProgram := natBitEncoding
abbrev LN_presentedGroupCopyFlatWordSiteValuesProgram := listBitEncoding N_presentedGroupCopyFlatWordSiteValuesProgram
abbrev PresentedGroupCopyFlatWordSiteValuesProgram.LLN := listBitEncoding LN_presentedGroupCopyFlatWordSiteValuesProgram
open PresentedGroupCopyFlatWordSiteValuesProgram
noncomputable abbrev FV_presentedGroupCopyFlatWordSiteValuesProgram := listBitEncoding P.bitEncoding
noncomputable abbrev LFV := listBitEncoding (FV_presentedGroupCopyFlatWordSiteValuesProgram P)

/-- Decode one flat Smith word and print its official site values. -/
noncomputable def FixedAffineProductPresentation.officialFlatWordSiteValuesProgram
    (C : FixedAffineProductPresentation G)
    (affineBasis : Fin d ≃ G) :
    Program (PlaneInput P × List ℕ) (List P.K)
      (prodBitEncoding (planeInputBitEncoding P) LN_presentedGroupCopyFlatWordSiteValuesProgram) (FV_presentedGroupCopyFlatWordSiteValuesProgram P) := by
  let plane : Program _ (PlaneInput P)
      (prodBitEncoding (planeInputBitEncoding P) LN_presentedGroupCopyFlatWordSiteValuesProgram)
      (planeInputBitEncoding P) :=
    projectFirst (planeInputBitEncoding P) LN_presentedGroupCopyFlatWordSiteValuesProgram
  let decoded := C.officialDecodeLabelWordProgram P affineBasis
  exact P.officialSiteValuesProgram.comp
    (plane.fanout decoded)

/-- The site values program computes the site values of a flat word. -/
@[simp] theorem FixedAffineProductPresentation.officialFlatWordSiteValuesProgram_run
    (C : FixedAffineProductPresentation G)
    (affineBasis : Fin d ≃ G)
    (input : PlaneInput P) (flat : List ℕ) :
    (C.officialFlatWordSiteValuesProgram P affineBasis).run
      (input, flat) =
      P.officialSiteValuesProgram.run
        (input,
          (C.officialDecodeLabelWordProgram P affineBasis).run
            (input, flat)) := by
  simp [officialFlatWordSiteValuesProgram]

/-- Scan a complete source-paid row of flat Smith words. -/
noncomputable def FixedAffineProductPresentation.officialFlatWordsSiteValuesProgram
    (C : FixedAffineProductPresentation G)
    (affineBasis : Fin d ≃ G) :
    Program (PlaneInput P × List (List ℕ))
      (List (List P.K))
      (prodBitEncoding (planeInputBitEncoding P) LLN)
      (LFV P) :=
  retainedWordRow (C.officialFlatWordSiteValuesProgram P affineBasis)

/-- The site values program computes the site values of each flat word. -/
@[simp] theorem FixedAffineProductPresentation.officialFlatWordsSiteValuesProgram_run
    (C : FixedAffineProductPresentation G)
    (affineBasis : Fin d ≃ G)
    (input : PlaneInput P) (flats : List (List ℕ)) :
    (C.officialFlatWordsSiteValuesProgram P affineBasis).run
      (input, flats) =
      flats.map fun flat =>
        (C.officialFlatWordSiteValuesProgram P affineBasis).run
          (input, flat) := rfl

end SymPlGH.Bridge
