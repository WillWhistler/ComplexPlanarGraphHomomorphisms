module

public import SymPlGH.Problem.Initial.InitialLeftMixedSite
public import SymPlGH.Problem.Entrance.EntranceFlatPortPositions
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSocketCurrent

/-!
# Name every original left fine socket in the shared layout

The old sockets carry their exact common encoded currents. Each
host socket retains the original primal or dual physical current.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle RightCarryLabel SymPlGH.Envelope
open SymPlGH.TwoSorted.FramedProductData SymPlGH.TwoSorted.NativeOrderedRailPiece SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeSourceOneRoster
    SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
open scoped Classical Matrix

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
  (x : FieldedNonzeroConnectedInput D.residuePalette) (v : Fin x.val.val.val.val.graph.val.leftVertices)
  (F : OriginalLeftRootDecoder ML MR M divides twoPower x v)

local notation "graph" => x.val.val.val.val.graph
local notation "site" => (.inl v : PublicExteriorSite graph)
local notation "m" => (checkerboardArmWord (checkerboardPrintedSiteRow graph site)).length
local notation "base" => leftMirrorBase M.large divides
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "enc[" t "]" => (roster).encoding (.inl t)
local notation "tag[" j "]" => rightTailArmLabel divides twoPower (base) m j
local notation "B" => initialLeftMixedBody ML MR DL DR M C divides twoPower x v
local notation "render" => initialLeftMixedState ML MR DL DR M C divides twoPower x v F

/-- The exact original fine port at a left site's counted arm. -/
abbrev InitialLeftMixedPort := Σ j : Fin m, Fin ((enc[tag[j]]).arity+2)

local notation "Ports" => InitialLeftMixedPort ML MR DL DR M C divides twoPower x v

/-- Read the literal signed old pin or original host pin. -/
def initialLeftMixedPortMark (p : Ports) : Bool × D.residuePalette.PortCurrent :=
  let E := enc[tag[p.1]]
  Fin.append (fun i => (E.word i,E.currents i)) ![(false,1),(false,-1)] p.2

local notation "marks" => initialLeftMixedPortMark ML MR DL DR M C divides twoPower x v
local notation "rim" => fun i => (!(B).word i,(show D.residuePalette.PortCurrent from ((B).currents i).swap))

set_option maxHeartbeats 500000 in
theorem mark_word : List.ofFn (rim) =
    (List.ofFn fun j : Fin m => List.ofFn fun i : Fin ((enc[tag[j]]).arity+2) => marks ⟨j,i⟩).flatten := by
  rw [initialLeftMixedState_word ML MR DL DR M C divides twoPower x v,List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  let E := enc[tag[j]]
  let a (i : Fin E.arity) : Bool × D.residuePalette.PortCurrent := (E.word i,E.currents i)
  let b : Fin 2 → Bool × D.residuePalette.PortCurrent := ![(false,1),(false,-1)]
  change List.ofFn a ++ List.ofFn b = List.ofFn (Fin.append a b)
  exact (List.ofFn_fin_append a b).symm

/-- The original socket number of each measured fine lane. -/
def initialLeftMixedPortPosition : Ports ≃ Fin (B).arity :=
  groupedFlatPortPosition (fun j : Fin m => (enc[tag[j]]).arity+2) (marks) (rim)
    (mark_word ML MR DL DR M C divides twoPower x v)

local notation "atPort" => initialLeftMixedPortPosition ML MR DL DR M C divides twoPower x v

/-- Each old left socket is placed at its marked rim position. -/
theorem initialLeftMixedPortPosition_read (p : Ports) : (rim) ((atPort) p) = (marks) p :=
  groupedFlatPortPosition_at _ _ _ (mark_word ML MR DL DR M C divides twoPower x v) p

/-- The contour order of the left mixed piece. -/
def leftMixedContour : Fin (0+(B).arity) ≃ Ports :=
  (finCongr (Nat.zero_add (B).arity)).trans (atPort).symm

local notation "order" => leftMixedContour ML MR DL DR M C divides twoPower x v
local notation "side" => Prod.fst ∘ (marks)

theorem InitialLeftMixedPiece.outputContour : operatorContour Fin.elim0 (Bool.not ∘ (B).word) = (side) ∘ (order) := by
  funext i
  let j := Fin.cast (Nat.zero_add (B).arity) i
  have address : Fin.natAdd 0 j = i := Fin.ext (Nat.zero_add i.val)
  have read := congrArg Prod.fst (initialLeftMixedPortPosition_read ML MR DL DR M C divides twoPower x v
      ((atPort).symm j))
  rw [(atPort).apply_symm_apply] at read
  nth_rw 1 [← address]
  change Fin.append ((Fin.elim0 : Fin 0 → Bool) ∘ Fin.rev) (Bool.not ∘ (B).word) (Fin.natAdd 0 j) = _
  rw [Fin.append_right]
  exact read
open InitialLeftMixedPiece

include F in
/-- The actual paid left graph with its shared named fine sockets. -/
def initialLeftMixedOrderedPiece : NativeOrderedRailPiece D.residuePalette Ports (side) :=
  nameSockets (render).gadget (order) (outputContour ML MR DL DR M C divides twoPower x v)

local notation "piece" => initialLeftMixedOrderedPiece ML MR DL DR M C divides twoPower x v F

end SymPlGH.Record
