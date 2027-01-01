module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeWireNames
public import SymPlGH.Problem.NativeSeam.NativeSeamGlue

/-!
# The exact physical seam graph of the checkerboard

The actual site, signed-edge and trace pieces are numbered by
the original checkerboard occurrence roles. Two ports are joined
when they carry the same rail name.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

/-- An ordered actual piece with its exposed sockets in native contour
order, typed by the shore of each socket. -/
structure NativeOrderedRailPiece {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
    (Socket : Type) (side : Socket → Bool) where
  width : ℕ
  order : Fin width ≃ Socket
  gadget : ResidueBoundaryGadget R (side ∘ order)

namespace NativeOrderedRailPiece

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {Socket : Type} {side : Socket → Bool}
    (G : NativeOrderedRailPiece R Socket side)

/-- The ports of the gadget, in socket order. -/
def ports : Socket ↪ ShoreVertices G.gadget.input.graph.val :=
  G.order.symm.toEmbedding.trans G.gadget.ports

/-- Each socket of the seam graph is on its typed shore. -/
theorem ports_typed (s : Socket) : shoreSide (G.ports s) = side s := by
  unfold ports
  exact (G.gadget.typed (G.order.symm s)).trans (congrArg side (G.order.apply_symm_apply s))

end NativeOrderedRailPiece
end SymPlGH.TwoSorted

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
abbrev BlackFaceNativeSeamGraph.map := publicBlockFaceMap input
open BlackFaceNativeSeamGraph
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)
variable (seed : PublicBlackDart input)

theorem BlackFaceNativeSeamGraph.oldWell : (map input).WellFormed :=
  let graph := input.toOrdinaryInput
  (graph.val.computedMap_isPlanar (Classical.choose graph.property) (Classical.choose_spec graph.property)).1

/-- The faces of the seam graph: the outer face and the traced faces. -/
abbrev CheckerboardNativeFace := Option (PublicCheckerboardTrace input seed)

/-- The number of positions on a face. -/
def checkerboardNativeFaceWidth : CheckerboardNativeFace input seed → ℕ
  | none => (MapCode.orbitPortList ((map input).facePermutation (oldWell input)) seed.val).length
  | some f => publicCheckerboardTraceWidth input seed f

/-- The slot at a position of a face. -/
def checkerboardNativeFaceSlot (f : CheckerboardNativeFace input seed) :
    Fin (checkerboardNativeFaceWidth input seed f) → PublicCheckerboardContourSlot input seed :=
  match f with
  | none => Sum.inl
  | some f => fun j => .inr ⟨f,j⟩

/-- The coupons: sites and negative edges. -/
abbrev CheckerboardNativeCoupon :=
  PublicExteriorSite input ⊕ (PublicNegativeEdge input success ⊕ CheckerboardNativeFace input seed)

/-- The sockets of a coupon. -/
abbrev CheckerboardNativeSocket : CheckerboardNativeCoupon input success seed → Type
  | .inl v => CheckerboardSiteRailSlot input v
  | .inr (.inl _) => Bool
  | .inr (.inr f) => Fin (checkerboardNativeFaceWidth input seed f) × Fin 2

/-- Link one literal socket to the old edge or old black visit. -/
def checkerboardNativeSocketWire : (c : CheckerboardNativeCoupon input success seed) →
    CheckerboardNativeSocket input success seed c → CheckerboardNativeWire input success
  | .inl v, port => checkerboardSiteSlotWire input success v port
  | .inr (.inl e), direction => .inl (e,direction)
  | .inr (.inr f), (j,rail) =>
    checkerboardTraceSlotWire input success seed (checkerboardNativeFaceSlot input seed f j) rail

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
local notation "Coupon" => CheckerboardNativeCoupon input success seed
local notation "Socket" => CheckerboardNativeSocket input success seed
local notation "Wire" => CheckerboardNativeWire input success
local notation "wires" => checkerboardNativeSocketWire input success seed
local notation "WireSide" => checkerboardNativeWireShore input success

/-- The actual placed piece required at each numbered occurrence. -/
abbrev CheckerboardNativePieces :=
  (c : Coupon) → NativeOrderedRailPiece R (Socket c) (WireSide ∘ wires c)

variable (pieces : CheckerboardNativePieces input success seed R)

/-- The seam graph for the actual checkerboard pieces. The graph
retains all private incidences of the supplied marked gadgets. -/
def checkerboardNativeSeamGraph : NativeSeamGraph P Socket Wire where
  input c := (pieces c).gadget.input
  ports c := (pieces c).ports
  seam := wires
  side := WireSide
  type_agrees c p := (pieces c).ports_typed p

abbrev BlackFaceNativeSeamGraph.assembled := checkerboardNativeSeamGraph input success seed R pieces

/-- Every wire is a seam of the assembled graph. -/
theorem checkerboardNativeSeamGraph_covers (w : Wire) :
    ∃ c p, (assembled input success seed R pieces).seam c p = w := by
  rcases w with ⟨e,dir⟩ | ⟨dart,rail⟩
  · exact ⟨.inr (.inl e),dir,rfl⟩
  · obtain ⟨site,there⟩ := (publicCheckerboardContourSlots input success seed).surjective dart
    cases site with
    | inl j =>
      refine ⟨.inr (.inr none),(j,rail),?_⟩
      exact congrArg (fun d => Sum.inr (d,rail)) there
    | inr hit =>
      refine ⟨.inr (.inr (some hit.1)),(hit.2,rail),?_⟩
      exact congrArg (fun d => Sum.inr (d,rail)) there

end SymPlGH.Record
