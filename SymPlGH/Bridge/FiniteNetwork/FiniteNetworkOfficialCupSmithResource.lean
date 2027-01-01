module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkReducedDomainsRawFinite
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialPaletteDomainsValid
public import SymPlGH.Bridge.Challenge.ChallengeClosedEvaluation
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Explicit resource for the direct cup-LP and affine Smith route

The fixed-table machine performs the cup-LP call. The structure below
is an abstract interface for a physical affine writer and Smith solver.
The fixed-product implementation uses its own common-modulus program
and certificate in `FiniteNetworkAffineProductOfficialSearchSS`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- A supplied physical affine-system writer and solver. The system
word and its encoding are explicit. `smith` must return `none` exactly
for an empty solution set and otherwise preserve that set in its
returned normal form. Constructing this resource is a separate task. -/
structure FiniteNetworkAffineSmithResource
    {d : ℕ} (P : Presentation d)
    (SystemWord : Type)
    (systemEncoding : BitEncoding SystemWord) where
  systemSolutions : SystemWord → List ℕ → Prop
  writer : Program (PlaneInput P × List ℚ) SystemWord
    (prodBitEncoding (planeInputBitEncoding P)
      (listBitEncoding ratBitEncoding)) systemEncoding
  smith : Program SystemWord (Option SystemWord)
    systemEncoding (optionBitEncoding systemEncoding)
  smithNone : ∀ system : SystemWord,
    smith.run system = none ↔
      ¬ ∃ labels : List ℕ, systemSolutions system labels
  smithSome : ∀ system normalized : SystemWord,
    smith.run system = some normalized →
      ∀ labels : List ℕ,
        systemSolutions normalized labels ↔
          systemSolutions system labels

abbrev QL_finiteNetworkOfficialCupSmithResource := listBitEncoding ratBitEncoding
noncomputable abbrev Input_finiteNetworkOfficialCupSmithResource {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (planeInputBitEncoding P)
    (optionBitEncoding QL_finiteNetworkOfficialCupSmithResource)

/-- Conditional direct consumer: one cup-LP call, then the
supplied source-paid affine writer and Smith solver on a present cup
answer. An absent cup answer returns `none`. -/
noncomputable def FiniteNetworkAffineSmithResource.directProgram
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    {SystemWord : Type}
    {systemEncoding : BitEncoding SystemWord}
    (R : FiniteNetworkAffineSmithResource P SystemWord
      systemEncoding) :
    Program (PlaneInput P) (Option SystemWord)
      (planeInputBitEncoding P)
      (optionBitEncoding systemEncoding) := by
  let I := Input_finiteNetworkOfficialCupSmithResource P
  let Out := optionBitEncoding systemEncoding
  let plane : Program _ (PlaneInput P) I
      (planeInputBitEncoding P) :=
    projectFirst (planeInputBitEncoding P) (optionBitEncoding QL_finiteNetworkOfficialCupSmithResource)
  let answer : Program _ (Option (List ℚ)) I
      (optionBitEncoding QL_finiteNetworkOfficialCupSmithResource) :=
    projectSecond (planeInputBitEncoding P) (optionBitEncoding QL_finiteNetworkOfficialCupSmithResource)
  let present : Program _ Bool I boolBitEncoding :=
    (optionIsSome QL_finiteNetworkOfficialCupSmithResource).comp answer
  let witness : Program _ (List ℚ) I QL_finiteNetworkOfficialCupSmithResource :=
    (optionGetD QL_finiteNetworkOfficialCupSmithResource []).comp answer
  let system : Program _ SystemWord I systemEncoding :=
    R.writer.comp (plane.fanout witness)
  let solved : Program _ (Option SystemWord) I Out :=
    R.smith.comp system
  let absent : Program _ (Option SystemWord) I Out :=
    constant I Out none
  let dispatch : Program _ (Option SystemWord) I Out :=
    (selectByBool Out).comp
      (present.fanout (solved.fanout absent))
  exact dispatch.comp
    ((Program.identity (planeInputBitEncoding P)).fanout
      (finiteNetworkFixedPaletteDomainsCupProgram P tables))

/-- The direct program returns `none` when the palette-domain cup program finds no witness, and
    otherwise runs the Smith solver on the system the writer produces from the input and the
    witness. -/
@[simp] theorem FiniteNetworkAffineSmithResource.directProgram_run
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    {SystemWord : Type}
    {systemEncoding : BitEncoding SystemWord}
    (R : FiniteNetworkAffineSmithResource P SystemWord
      systemEncoding)
    (input : PlaneInput P) :
    (R.directProgram P tables).run input =
      match (finiteNetworkFixedPaletteDomainsCupProgram P tables).run
          input with
      | none => none
      | some witness =>
          R.smith.run (R.writer.run (input, witness)) := by
  simp [FiniteNetworkAffineSmithResource.directProgram]
  cases (finiteNetworkFixedPaletteDomainsCupProgram P tables).run input <;>
    simp

end SymPlGH.Bridge
