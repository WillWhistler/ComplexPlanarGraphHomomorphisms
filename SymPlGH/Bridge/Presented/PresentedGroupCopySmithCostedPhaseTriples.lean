module

public import SymPlGH.Bridge.Presented.PresentedGroupCopySmithCostedSitePackets

/-!
# Exact generator phases from official Smith packets

The source-paid site packet printer supplies the base and three
translated site-value lists for each printed generator pair. The
fixed-field normalizer returns all three phases, retaining the
one-generator values needed at even-primary orders. A Gram matrix
alone does not determine those values.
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

abbrev N_presentedGroupCopySmithCostedPhaseTriples := natBitEncoding
abbrev Pair_presentedGroupCopySmithCostedPhaseTriples := prodBitEncoding N_presentedGroupCopySmithCostedPhaseTriples N_presentedGroupCopySmithCostedPhaseTriples
abbrev LP_presentedGroupCopySmithCostedPhaseTriples := listBitEncoding Pair_presentedGroupCopySmithCostedPhaseTriples
noncomputable abbrev Source_presentedGroupCopySmithCostedPhaseTriples (P : Presentation d) :=
  prodBitEncoding (planeInputBitEncoding P)
    (prodBitEncoding cosetEncoding LP_presentedGroupCopySmithCostedPhaseTriples)
noncomputable abbrev Triple_presentedGroupCopySmithCostedPhaseTriples (P : Presentation d) :=
  prodBitEncoding P.bitEncoding
    (prodBitEncoding P.bitEncoding P.bitEncoding)
noncomputable abbrev Triples_presentedGroupCopySmithCostedPhaseTriples (P : Presentation d) :=
  listBitEncoding (Triple_presentedGroupCopySmithCostedPhaseTriples P)

/-- Source-paid fixed-field phase triples for any physical list of
numeric Smith generator pairs. -/
noncomputable def FixedAffineProductPresentation.officialCosetPairPhaseTripleRowProgram
    (C : FixedAffineProductPresentation G)
    (affineBasis : Fin d ≃ G) :
    Program
      (PlaneInput P × (CosetWord × List (ℕ × ℕ)))
      (List (P.K × (P.K × P.K)))
      (Source_presentedGroupCopySmithCostedPhaseTriples P) (Triples_presentedGroupCopySmithCostedPhaseTriples P) :=
  P.fieldSitePhaseTripleRowProgram.comp
    (C.officialCosetPairSitePacketsProgram P affineBasis)

end SymPlGH.Bridge
