module

public import SymPlGH.Problem.Initial.InitialEntranceBankPlacements
public import SymPlGH.Problem.Initial.InitialMixedSourceOneAtlas
public import SymPlGH.Problem.Placed.PlacedInitialSquareOldLeads
public import SymPlGH.Problem.SquareBankEntrancePieces
public import SymPlGH.Problem.Entrance.EntranceNativePieces
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeededWireRead
/-!
# The actual fixed pieces of the expanded entrance graph

The original exterior and host pieces stay at their old sockets.
Each original square carries its placed completed owner and two
separate source pieces with their literal paid marks.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers NativeOrderedRailPiece
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open scoped Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {LM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {QM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData LM) (MR : NativeBankShoreData QM)
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
  (M : D.transpose.RightEntranceCarriers MR.control period phasePeriod)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (x : FieldedNonzeroConnectedInput D.residuePalette)

local notation "graph" => x.val.val.val.val.graph
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "slot" => initialMixedSourceSlot MR DR M C divides twoPower x

local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "W" => mixedSignedComparisonWidths (roster) (slot) (slot) (fun _ => rfl)
local notation "Width" => mixedEntranceWidth (H := PublicBlackDart graph × Fin 2) (W)

variable {count : ℕ} (coupons : Fin count → FixedCoupon (initialMixedOriginalSegment ML MR DL DR M C divides) id)

variable (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)

local notation "Exterior" => PublicExteriorSite graph
local notation "Trace" => CheckerboardNativeFace graph (run).seed
local notation "V" => CheckerboardNativeCoupon graph (run).success (run).seed
local notation "S" => PublicNegativeEdge graph (run).success
local notation "E" => (S × Bool)
local notation "Host" => (PublicBlackDart graph × Fin 2)

local notation "J" => fun e : E => (roster).entranceCompletion coupons (.inr ⟨((slot) e,(slot) e),rfl⟩)
local notation "size" => fun e : E =>
  (rfl : ((roster).comparisonState ((slot) e) ((slot) e) rfl).arity = (W) (e,true)+(W) (e,false))

variable (placed : InitialEntranceBankPlacements ML MR DL DR M C divides twoPower x measured A coupons)
  (old : InitialMixedOriginalSites ML MR DL DR M C divides twoPower x coupons measured A placed.row)

local notation "original" => mixedEntrancePieces A placed.row (W) (J) (size) old.old
local notation "oldPort" => MixedEntrancePort (G) (W)
local notation "oldEnds" => mixedEntranceEnds (G) (W)
local notation "oldSide" => mixedEntranceRailShore A placed.row (W) (J) (size)
local notation "Site" => (EntrancePaidSite V E ⊕ (S × Bool))
local notation "Piece[" c "]" => NativeOrderedRailPiece D.residuePalette
  (SquareBankEntrancePort (oldPort) c) (squareBankEntranceShore (oldSide) ∘ squareBankEntranceSeam (oldEnds) c)

attribute [local irreducible] initialMixedSourceSlot

theorem square_nativeShore (s : S) (p : SquareBankEntrancePort (oldPort) (.inl (squareBankEntranceOwner s))) :
    (squareBankEntranceShore (oldSide) ∘ squareBankEntranceSeam (oldEnds) (.inl (squareBankEntranceOwner s))) p =
      (placed.square s).completedSquareSide p := by
  let c : EntrancePaidSite V E := squareBankEntranceOwner s
  let side := squareBankEntranceShore (oldSide) ∘ squareBankEntranceSeam (oldEnds) (.inl c)
  change side p = (placed.square s).completedSquareSide p
  change (oldPort) c ⊕ (Bool × Fin 2) at p
  rcases p with pOld | ⟨b,i⟩
  · obtain ⟨b,i,named⟩ := (placed.square s).incomingPorts_cover pOld
    let q := PlacedInitialSignedSquare.incomingPort (ML := ML) (MR := MR) (DL := DL) (DR := DR)
      (M := M) (C := C) (divides := divides) (twoPower := twoPower) (x := x) (e := s) b i
    have read := squareBankEntranceSeam_old (oldEnds) c q
    have knows : (oldEnds ⟨c,q⟩).1 = .inl (.inl ⟨((s,b),true),i⟩) := rfl
    have follows : squareBankEntranceSeam (oldEnds) (.inl c) (.inl q) =
        .inl (.inl (.inl ⟨((s,b),true),i⟩)) := read.trans (congrArg Sum.inl knows)
    have typed := mixedEntranceRailShore_signedTarget A placed.row (roster) (slot) (slot) (fun _ => rfl) (J)
      (s,b) (placed.orientation (s,b)) i
    exact ((congrArg (side ∘ Sum.inl) named).trans
      ((congrArg (squareBankEntranceShore (oldSide)) follows).trans
        (typed.trans ((placed.square s).originalIncoming_lead b i).1.symm))).trans
      (congrArg ((placed.square s).completedSquareSide ∘ Sum.inl) named.symm)
  · exact congrArg (squareBankEntranceShore (oldSide)) (squareBankEntranceSeam_owner (oldEnds) s b i)

/-- The measured owner on the original square, with the exact shared shore at each mark. -/
def completedSquareEntrancePiece (s : S) : Piece[.inl (squareBankEntranceOwner s)] :=
  (placed.square s).completedSquarePiece.renameSocketType (Equiv.refl _)
    (square_nativeShore ML MR DL DR M C divides twoPower x coupons measured A placed s)

/-- The selected paid source with its two literal marked outputs. -/
def paidSquareEntranceSource (s : S) (b : Bool) : Piece[.inr (s,b)] :=
  match b with
  | false => (completedEntranceBankPiece DL (placed.square s).completed.leftLabel).renameSocketType
      (Equiv.refl _) (fun i => congrArg (squareBankEntranceShore (oldSide))
          (squareBankEntranceSeam_source (oldEnds) s false i))
  | true => (completedEntranceBankPiece DR (placed.square s).completed.rightLabel).renameSocketType
      (Equiv.refl _) (fun i => congrArg (squareBankEntranceShore (oldSide))
          (squareBankEntranceSeam_source (oldEnds) s true i))

/-- Install the actual paid circuits with the exact expanded
endpoints, keeping the original matched ports at all retained sites. -/
def initialSquareBankEntrancePieces : ∀ c : Site, Piece[c] :=
  squareBankEntrancePieces (oldEnds) (oldSide) (original)
    (completedSquareEntrancePiece ML MR DL DR M C divides twoPower x coupons measured A placed)
    (fun p => paidSquareEntranceSource ML MR DL DR M C divides twoPower x coupons measured A placed p.1 p.2)

/-- The actual expanded entrance on the same measured original rails. -/
def initialSquareBankEntranceGraph :=
  squareBankEntranceGraph (oldEnds) (oldSide)
    (initialSquareBankEntrancePieces ML MR DL DR M C divides twoPower x coupons measured A placed old)

end SymPlGH.Record
