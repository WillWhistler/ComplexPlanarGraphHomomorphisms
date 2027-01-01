module

public import SymPlGH.Problem.Native.NativeDegreeTwoDecoderReplay
public import SymPlGH.Problem.Initial.InitialDegreeTwoHostRoster
public import SymPlGH.Problem.Fielded.FieldedDegreeTwoPhysicalFan

/-!
# First contraction with the literal original host and COPY fan

The numbered incoming control selects both the edited original host
and the actual COPY replay. The ledger and the two word tables remain
on those same addresses when the centre's decoder is retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner
open SymPlGH.UnitEquation SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian
open SymPlGH.CopyPartition SymPlGH.TwoSorted
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

abbrev Input_initialDegreeTwoReplay := FieldedNonzeroConnectedInput D.residuePalette
abbrev I_initialDegreeTwoReplay := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev graph (x : Input_initialDegreeTwoReplay D) := x.val.val.val.val.graph
private abbrev source (x : Input_initialDegreeTwoReplay D) := publicBlockFaceMap (graph D x)
abbrev InitialDegreeTwoReplay.Host := listBitEncoding (sumBitEncoding checkerboardSocketPairBits natBitEncoding)
open InitialDegreeTwoReplay
abbrev InitialDegreeTwoReplay.Hosts := listBitEncoding Host
abbrev InitialDegreeTwoReplay.Fan := listBitEncoding physicalRootPortBits

local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k
local notation "Scales" => prodBitEncoding L L

/-- Read the new host, the finite packet bindings on the existing
word handles, and the replay of the same old incoming connection. -/
def framedInitialDegreeTwoReplayProgram :
    Program (Input_initialDegreeTwoReplay D × (E × E))
      ((List (List DegreeTwoHostSlot) × AddressedWord) × (List PhysicalRootPort × E))
      (prodBitEncoding (I_initialDegreeTwoReplay D) Scales)
      (prodBitEncoding (prodBitEncoding Hosts addressedWordBits) (prodBitEncoding Fan L)) :=
  let initial := projectFirst (I_initialDegreeTwoReplay D) Scales
  let host := (framedInitialDegreeTwoHostRosterProgram D).fanout (framedInitialDecoderPacketWordProgram D)
  (host.comp initial).fanout (fieldedInitialDegreeTwoPhysicalFanProgram D.residuePalette)

attribute [local irreducible] publicBoundaryDiscMap framedInitialDegreeTwoReplayProgram
  framedInitialDegreeTwoHostRosterProgram framedInitialDecoderPacketWordProgram
  fieldedInitialDegreeTwoPhysicalFanProgram fieldedInitialCheckerboardStepProgram
  degreeTwoStepRootCutsProgram degreeTwoStepAnchorProgram fieldedCheckerboardInitialRosterProgram

section Value

open SymPlGH.TwoSorted.MarkedRectangularOperator

variable {q n : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D₀ : FramedProductData P₀ R₀} {entry : ℕ} (C : FramedCyclicPresentation D₀ entry)
  {S : ResiduePalette D₀.presentation} {X : Type} [Fintype X] [DecidableEq X]

local notation "K" => D₀.presentation.field.K
local notation "read" => D₀.presentation.field.complexEmbedding
local notation "H" =>
  (Matrix.of (fun i j => read (D₀.presentation.block i j)) : Matrix (Fin q) (Fin q) ℂ)
local notation "Id" => (1 : Matrix (Fin q) (Fin q) ℂ)

end Value

end SymPlGH.Record
