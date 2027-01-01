module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductCosetWordRealization
public import SymPlGH.Bridge.Presented.PresentedGroupCopyFlatWordSitePacketsProgram
public import SymPlGH.Core.Finite.FiniteGroupCopyAffineSolutionKernel
public import SymPlGH.Problem.HolographicRows
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticRootUnity
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticRadicalBridge
public import SymPlGH.Statement.FieldQuadraticSiteGramRowProgram
public import SymPlGH.Bridge.Presented.PresentedGroupCopySmithAdditiveLift
public import SymPlGH.Core.Finite.FiniteGroupCopyGeneratorGram
/-!
# Source-paid site packets from a printed Smith coset

The input is an official planar instance, its printed fixed-product
Smith coset, and a framed list of numeric generator-index pairs. The
machine forms the four flat words for each pair, decodes them to
physical edge-label words, and prints the official field site values.
The semantic exactness theorem retains the fixed-palette, additive
transport, valid-coset and additive-lift hypotheses.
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
variable {G : Type*} [AddCommGroup G]

abbrev N_presentedGroupCopySmithCostedSitePackets := natBitEncoding
abbrev Pair_presentedGroupCopySmithCostedSitePackets := prodBitEncoding N_presentedGroupCopySmithCostedSitePackets N_presentedGroupCopySmithCostedSitePackets
abbrev LP_presentedGroupCopySmithCostedSitePackets := listBitEncoding Pair_presentedGroupCopySmithCostedSitePackets
noncomputable abbrev Source_presentedGroupCopySmithCostedSitePackets (P : Presentation d) :=
  prodBitEncoding (planeInputBitEncoding P)
    (prodBitEncoding cosetEncoding LP_presentedGroupCopySmithCostedSitePackets)
noncomputable abbrev SitePacket (P : Presentation d) :=
  prodBitEncoding (listBitEncoding P.bitEncoding)
    (prodBitEncoding (listBitEncoding P.bitEncoding)
      (prodBitEncoding (listBitEncoding P.bitEncoding)
        (listBitEncoding P.bitEncoding)))
noncomputable abbrev SitePackets (P : Presentation d) :=
  listBitEncoding (SitePacket P)

/-- Uniform source-paid printer from official input, printed coset,
and physical generator-index pairs to framed site-value packets. -/
noncomputable def FixedAffineProductPresentation.officialCosetPairSitePacketsProgram
    (C : FixedAffineProductPresentation G)
    (affineBasis : Fin d ≃ G) :
    Program
      (PlaneInput P × (CosetWord × List (ℕ × ℕ)))
      (List (List P.K ×
        (List P.K × (List P.K × List P.K))))
      (Source_presentedGroupCopySmithCostedSitePackets P) (SitePackets P) := by
  let In := Source_presentedGroupCopySmithCostedSitePackets P
  let plane : Program _ (PlaneInput P) In
      (planeInputBitEncoding P) :=
    projectFirst (planeInputBitEncoding P)
      (prodBitEncoding cosetEncoding LP_presentedGroupCopySmithCostedSitePackets)
  let cosetAndPairs : Program _
      (CosetWord × List (ℕ × ℕ)) In
      (prodBitEncoding cosetEncoding LP_presentedGroupCopySmithCostedSitePackets) :=
    projectSecond (planeInputBitEncoding P)
      (prodBitEncoding cosetEncoding LP_presentedGroupCopySmithCostedSitePackets)
  let flatPackets : Program _
      (List (List ℕ × (List ℕ × (List ℕ × List ℕ)))) In
      (listBitEncoding
        (prodBitEncoding (listBitEncoding N_presentedGroupCopySmithCostedSitePackets)
          (prodBitEncoding (listBitEncoding N_presentedGroupCopySmithCostedSitePackets)
            (prodBitEncoding (listBitEncoding N_presentedGroupCopySmithCostedSitePackets)
              (listBitEncoding N_presentedGroupCopySmithCostedSitePackets))))) :=
    (cosetGeneratorPairFlatPacketsProgram C.commonModulus).comp
      cosetAndPairs
  exact (C.officialFlatWordSitePacketsProgram P affineBasis).comp
    (plane.fanout flatPackets)

/-- The coset pair site packets program writes the coset pair packets. -/
@[simp] theorem FixedAffineProductPresentation.officialCosetPairSitePacketsProgram_run
    (C : FixedAffineProductPresentation G)
    (affineBasis : Fin d ≃ G)
    (input : PlaneInput P) (coset : CosetWord)
    (pairs : List (ℕ × ℕ)) :
    (C.officialCosetPairSitePacketsProgram P affineBasis).run
      (input, (coset, pairs)) =
      (C.officialFlatWordSitePacketsProgram P affineBasis).run
        (input,
          (cosetGeneratorPairFlatPacketsProgram
            C.commonModulus).run (coset, pairs)) := by
  simp [officialCosetPairSitePacketsProgram]

end SymPlGH.Bridge
