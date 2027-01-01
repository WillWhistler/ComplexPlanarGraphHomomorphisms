module

public import SymPlGH.Bridge.Challenge.ChallengeOfficialRowCyclicTable
public import SymPlGH.Bridge.Challenge.ChallengeOfficialRightRowOrbitOrder
public import SymPlGH.Source.Map.MapOrbitPortListCyclicRotation
public import SymPlGH.Bridge.Challenge.ChallengeOfficialCyclicRowKeyProgram
public import SymPlGH.Bridge.Map.MapPhysicalFaceGaugeNumericIndexProgram
public import SymPlGH.Bridge.Map.MapPrimalPhysicalRowRotation
public import Mathlib.Tactic
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Source.Numeric.NumericPhysicalFaceGaugeFullProgram

/-!
# Source-paid fixed-family labels in canonical vertex order

The official raw code, primal rotation table and supplied tree-cotree
fields determine one numeric fixed-palette family index per canonical
vertex. The retained-row machine keeps the complete source input
available for each vertex and prints the labels in canonical order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.MapCode
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_challengeOfficialPrintedFaceLabelRowProgram := natBitEncoding
abbrev LN_challengeOfficialPrintedFaceLabelRowProgram := listBitEncoding N_challengeOfficialPrintedFaceLabelRowProgram
abbrev Header_challengeOfficialPrintedFaceLabelRowProgram := (List ℕ × List ℕ) × ℕ
abbrev ChallengeOfficialPrintedFaceLabelRowProgram.Physical := Header_challengeOfficialPrintedFaceLabelRowProgram × List ℕ
open ChallengeOfficialPrintedFaceLabelRowProgram
abbrev Input_challengeOfficialPrintedFaceLabelRowProgram := NumericCode × Physical
abbrev HeaderEncoding_challengeOfficialPrintedFaceLabelRowProgram :=
  prodBitEncoding (prodBitEncoding LN_challengeOfficialPrintedFaceLabelRowProgram LN_challengeOfficialPrintedFaceLabelRowProgram) N_challengeOfficialPrintedFaceLabelRowProgram
abbrev PhysicalEncoding := prodBitEncoding HeaderEncoding_challengeOfficialPrintedFaceLabelRowProgram LN_challengeOfficialPrintedFaceLabelRowProgram
abbrev InputEncoding_challengeOfficialPrintedFaceLabelRowProgram :=
  prodBitEncoding numericCodeBitEncoding PhysicalEncoding
abbrev ClientEncoding_challengeOfficialPrintedFaceLabelRowProgram := prodBitEncoding InputEncoding_challengeOfficialPrintedFaceLabelRowProgram N_challengeOfficialPrintedFaceLabelRowProgram

/-- Standard TM2 for one fixed-family label at a supplied canonical
vertex identifier. The input retains the proof-free official code
and the tree-cotree fields used by the physical rotation program. -/
noncomputable def officialPrintedFaceLabelAtVertexProgram
    {G K : Type} [Group G] [Zero K] {d : ℕ}
    (palette : Palette K d) (states : Fin d ≃ G) :
    Program (Input_challengeOfficialPrintedFaceLabelRowProgram × ℕ) ℕ ClientEncoding_challengeOfficialPrintedFaceLabelRowProgram N_challengeOfficialPrintedFaceLabelRowProgram := by
  let input : Program _ _ ClientEncoding_challengeOfficialPrintedFaceLabelRowProgram InputEncoding_challengeOfficialPrintedFaceLabelRowProgram :=
    projectFirst InputEncoding_challengeOfficialPrintedFaceLabelRowProgram N_challengeOfficialPrintedFaceLabelRowProgram
  let vertex : Program _ _ ClientEncoding_challengeOfficialPrintedFaceLabelRowProgram N_challengeOfficialPrintedFaceLabelRowProgram :=
    projectSecond InputEncoding_challengeOfficialPrintedFaceLabelRowProgram N_challengeOfficialPrintedFaceLabelRowProgram
  let code : Program _ _ ClientEncoding_challengeOfficialPrintedFaceLabelRowProgram numericCodeBitEncoding :=
    (projectFirst numericCodeBitEncoding PhysicalEncoding).comp input
  let physical : Program _ _ ClientEncoding_challengeOfficialPrintedFaceLabelRowProgram PhysicalEncoding :=
    (projectSecond numericCodeBitEncoding PhysicalEncoding).comp input
  let header : Program _ _ ClientEncoding_challengeOfficialPrintedFaceLabelRowProgram HeaderEncoding_challengeOfficialPrintedFaceLabelRowProgram :=
    (projectFirst HeaderEncoding_challengeOfficialPrintedFaceLabelRowProgram LN_challengeOfficialPrintedFaceLabelRowProgram).comp physical
  let rotation : Program _ _ ClientEncoding_challengeOfficialPrintedFaceLabelRowProgram LN_challengeOfficialPrintedFaceLabelRowProgram :=
    (projectSecond HeaderEncoding_challengeOfficialPrintedFaceLabelRowProgram LN_challengeOfficialPrintedFaceLabelRowProgram).comp physical
  let tour : Program _ _ ClientEncoding_challengeOfficialPrintedFaceLabelRowProgram LN_challengeOfficialPrintedFaceLabelRowProgram :=
    numericOrbitTourProgram.comp (rotation.fanout vertex)
  let keyInput : Program _ _ ClientEncoding_challengeOfficialPrintedFaceLabelRowProgram
      (prodBitEncoding numericCodeBitEncoding
        (prodBitEncoding N_challengeOfficialPrintedFaceLabelRowProgram LN_challengeOfficialPrintedFaceLabelRowProgram)) :=
    code.fanout (vertex.fanout tour)
  let phase : Program _ _ ClientEncoding_challengeOfficialPrintedFaceLabelRowProgram N_challengeOfficialPrintedFaceLabelRowProgram :=
    numericPhysicalRotationOffsetProgram.comp
      (header.fanout (rotation.fanout vertex))
  let key : Program _ _ ClientEncoding_challengeOfficialPrintedFaceLabelRowProgram
      (prodBitEncoding boolBitEncoding
        (prodBitEncoding N_challengeOfficialPrintedFaceLabelRowProgram N_challengeOfficialPrintedFaceLabelRowProgram)) :=
    officialPhysicalCyclicKeyProgram.comp (keyInput.fanout phase)
  exact (officialNumericCyclicFaceIndexProgram palette states).comp key

/-- The face label program computes the printed face label at a vertex. -/
@[simp] theorem officialPrintedFaceLabelAtVertexProgram_run
    {G K : Type} [Group G] [Zero K] {d : ℕ}
    (palette : Palette K d) (states : Fin d ≃ G)
    (code : NumericCode) (pairings selected : List ℕ)
    (root : ℕ) (rotation : List ℕ) (vertex : ℕ) :
    (officialPrintedFaceLabelAtVertexProgram palette states).run
      ((code, (((pairings, selected), root), rotation)), vertex) =
      (officialNumericCyclicFaceIndexProgram palette states).run
        (officialPhysicalCyclicKeyProgram.run
          ((code,
            (vertex, numericOrbitTourProgram.run
              (rotation, vertex))),
            numericPhysicalRotationOffsetProgram.run
              (((pairings, selected), root),
                (rotation, vertex)))) :=
  rfl

/-- Standard TM2 for the whole family-label row, indexed by the
canonical least-dart representative of each primal rotation orbit. -/
noncomputable def officialPrintedFaceLabelRowProgram
    {G K : Type} [Group G] [Zero K] {d : ℕ}
    (palette : Palette K d) (states : Fin d ≃ G) :
    Program Input_challengeOfficialPrintedFaceLabelRowProgram (List ℕ) InputEncoding_challengeOfficialPrintedFaceLabelRowProgram LN_challengeOfficialPrintedFaceLabelRowProgram := by
  let input : Program _ _ InputEncoding_challengeOfficialPrintedFaceLabelRowProgram InputEncoding_challengeOfficialPrintedFaceLabelRowProgram :=
    Program.identity InputEncoding_challengeOfficialPrintedFaceLabelRowProgram
  let physical : Program _ _ InputEncoding_challengeOfficialPrintedFaceLabelRowProgram PhysicalEncoding :=
    projectSecond numericCodeBitEncoding PhysicalEncoding
  let rotation : Program _ _ InputEncoding_challengeOfficialPrintedFaceLabelRowProgram LN_challengeOfficialPrintedFaceLabelRowProgram :=
    (projectSecond HeaderEncoding_challengeOfficialPrintedFaceLabelRowProgram LN_challengeOfficialPrintedFaceLabelRowProgram).comp physical
  let vertices : Program _ _ InputEncoding_challengeOfficialPrintedFaceLabelRowProgram LN_challengeOfficialPrintedFaceLabelRowProgram :=
    numericVertexRepresentatives.comp rotation
  exact (retainedWordRow
    (officialPrintedFaceLabelAtVertexProgram palette states)).comp
      (input.fanout vertices)

/-- The face label row program computes the face label row. -/
@[simp] theorem officialPrintedFaceLabelRowProgram_run
    {G K : Type} [Group G] [Zero K] {d : ℕ}
    (palette : Palette K d) (states : Fin d ≃ G)
    (code : NumericCode) (pairings selected : List ℕ)
    (root : ℕ) (rotation : List ℕ) :
    (officialPrintedFaceLabelRowProgram palette states).run
      (code, (((pairings, selected), root), rotation)) =
      (numericVertexRepresentatives.run rotation).map
        (fun vertex =>
          (officialPrintedFaceLabelAtVertexProgram palette states).run
            ((code, (((pairings, selected), root), rotation)),
              vertex)) := by
  rfl

/-- Complete standard-TM2 face-gauge CSP writer with its fixed
palette label row computed from the retained official code. The
primal tree-cotree fields and dual-root identifier remain supplied
numeric inputs. -/
noncomputable def officialPrintedFaceGaugeFullProgram
    {G K : Type} [Group G] [Zero K] {d : ℕ}
    (palette : Palette K d) (states : Fin d ≃ G) :
    Program (Input_challengeOfficialPrintedFaceLabelRowProgram × ℕ) RawInstance
      (prodBitEncoding InputEncoding_challengeOfficialPrintedFaceLabelRowProgram N_challengeOfficialPrintedFaceLabelRowProgram)
      RawInstance.complexityBitEncoding := by
  let source : Program _ _ (prodBitEncoding InputEncoding_challengeOfficialPrintedFaceLabelRowProgram N_challengeOfficialPrintedFaceLabelRowProgram)
      InputEncoding_challengeOfficialPrintedFaceLabelRowProgram := projectFirst InputEncoding_challengeOfficialPrintedFaceLabelRowProgram N_challengeOfficialPrintedFaceLabelRowProgram
  let dualRoot : Program _ _ (prodBitEncoding InputEncoding_challengeOfficialPrintedFaceLabelRowProgram N_challengeOfficialPrintedFaceLabelRowProgram) N_challengeOfficialPrintedFaceLabelRowProgram :=
    projectSecond InputEncoding_challengeOfficialPrintedFaceLabelRowProgram N_challengeOfficialPrintedFaceLabelRowProgram
  let physical : Program _ _ (prodBitEncoding InputEncoding_challengeOfficialPrintedFaceLabelRowProgram N_challengeOfficialPrintedFaceLabelRowProgram)
      PhysicalEncoding :=
    (projectSecond numericCodeBitEncoding PhysicalEncoding).comp source
  let labels : Program _ _ (prodBitEncoding InputEncoding_challengeOfficialPrintedFaceLabelRowProgram N_challengeOfficialPrintedFaceLabelRowProgram) LN_challengeOfficialPrintedFaceLabelRowProgram :=
    (officialPrintedFaceLabelRowProgram palette states).comp source
  exact (numericPhysicalFaceGaugeFullProgram
    (officialPaletteCyclicFaceFamily palette states).length).comp
      ((physical.fanout labels).fanout dualRoot)

/-- The face gauge program computes the full printed face gauge. -/
@[simp] theorem officialPrintedFaceGaugeFullProgram_run
    {G K : Type} [Group G] [Zero K] {d : ℕ}
    (palette : Palette K d) (states : Fin d ≃ G)
    (code : NumericCode) (pairings selected : List ℕ)
    (root : ℕ) (rotation : List ℕ) (dualRoot : ℕ) :
    (officialPrintedFaceGaugeFullProgram palette states).run
      ((code, (((pairings, selected), root), rotation)), dualRoot) =
      (numericPhysicalFaceGaugeFullProgram
        (officialPaletteCyclicFaceFamily palette states).length).run
        (((((pairings, selected), root), rotation),
          (officialPrintedFaceLabelRowProgram palette states).run
            (code, (((pairings, selected), root), rotation))),
          dualRoot) :=
  rfl

end SymPlGH.Bridge
