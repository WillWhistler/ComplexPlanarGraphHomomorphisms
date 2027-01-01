module

public import SymPlGH.Bridge.Presented.PresentedGroupCopySmithCostedSitePackets

/-!
# Exact Gram rows from official Smith output

The costed machine forms four canonical flat words for each requested
pair, decodes them into physical assignments, prints every official
site value, normalizes the three phases, and computes the fixed-field
Gram entries. The exactness theorem identifies the output with the
semantic group-copy generator Gram for the additive lift of a returned
Smith coset.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap

variable {d : ℕ} (P : Presentation d)
variable {G : Type*} [AddCommGroup G] [Fintype G]

abbrev N_presentedGroupCopySmithCostedGramRow := natBitEncoding
abbrev Pair_presentedGroupCopySmithCostedGramRow := prodBitEncoding N_presentedGroupCopySmithCostedGramRow N_presentedGroupCopySmithCostedGramRow
abbrev LP_presentedGroupCopySmithCostedGramRow := listBitEncoding Pair_presentedGroupCopySmithCostedGramRow
noncomputable abbrev Source_presentedGroupCopySmithCostedGramRow (P : Presentation d) :=
  prodBitEncoding (planeInputBitEncoding P)
    (prodBitEncoding cosetEncoding LP_presentedGroupCopySmithCostedGramRow)

/-- Source-paid fixed-field Gram row from an official planar input,
the printed Smith coset, and requested numeric generator pairs. -/
noncomputable def FixedAffineProductPresentation.officialCosetPairGramRowProgram
    (C : FixedAffineProductPresentation G)
    (affineBasis : Fin d ≃ G) :
    Program
      (PlaneInput P × (CosetWord × List (ℕ × ℕ)))
      (List P.K)
      (Source_presentedGroupCopySmithCostedGramRow P) (listBitEncoding P.bitEncoding) :=
  P.fieldSiteGramRowProgram.comp
    (C.officialCosetPairSitePacketsProgram P affineBasis)

end SymPlGH.Bridge
