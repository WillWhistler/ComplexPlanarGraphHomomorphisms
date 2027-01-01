module

public import SymPlGH.Problem.NativeSeam.NativeSeamPieceRelabel
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSewing
public import SymPlGH.Problem.BlackFace.BlackFaceNativeRailExchange

/-!
# Place the exchanged checkerboard without renumbering its output

Use the original wheel drawing with the exchanged socket names.
Relabel both ends of each rail together and transport the drawn
contact test back to the original wire names. The underlying
marked inputs, including private vertices and edges, are kept.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run
      (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)

local notation "Coupon" => CheckerboardNativeCoupon input success seed
local notation "Socket" => CheckerboardNativeSocket input success seed
local notation "Ends" => checkerboardNativeSocketEnds input success seed
local notation "Rows" => checkerboardNativeRotationRows input success seed

private abbrev labels := checkerboardNativeSocketRailExchange input success seed
private abbrev rails := checkerboardNativeRailExchange input success
private abbrev tag := checkerboardNativeSocketWire input success seed
abbrev BlackFaceNativeExchangedPlacement.addr := checkerboardNativeSocketDart input success seed
open BlackFaceNativeExchangedPlacement
private abbrev flip := checkerboardNativeDartRailExchange input success

private theorem seam_move (c : Coupon) (p : Socket c) :
    tag input success seed c (labels input success seed c p) =
      rails input success (tag input success seed c p) := by
  have read := congrArg Prod.fst (checkerboardNativeDartRailExchange_socket input success seed c p)
  change rails input success ((Ends ⟨c,p⟩).1) = (Ends ⟨c,labels input success seed c p⟩).1 at read
  exact (checkerboardNativeSocketEnds_wire input success seed c _).symm.trans
    (read.symm.trans (congrArg (rails input success) (checkerboardNativeSocketEnds_wire input success seed c p)))

private theorem side_move (c : Coupon) (p : Socket c) :
    (checkerboardNativeWireShore input success ∘ tag input success seed c) (labels input success seed c p) =
      (checkerboardNativeWireShore input success ∘ tag input success seed c) p := by
  rw [Function.comp_apply,Function.comp_apply,seam_move]
  cases tag input success seed c p <;> rfl

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (pieces : CheckerboardNativePieces input success seed R)

private def moved : CheckerboardNativePieces input success seed R :=
  fun c => (pieces c).relabelSockets (labels input success seed c) (side_move input success seed c)

private abbrev original := checkerboardNativeSeamGraph input success seed R pieces
private abbrev drawingNames := checkerboardNativeSeamGraph input success seed R (moved input success seed pieces)

private theorem port_move (c : Coupon) (p : Socket c) :
    (drawingNames input success seed pieces).ports c (labels input success seed c p) =
      (original input success seed pieces).ports c p :=
  (pieces c).relabelSockets_port (labels input success seed c) (side_move input success seed c) p

private theorem port_image (c : Coupon) :
    Set.range ((drawingNames input success seed pieces).ports c) =
      Set.range ((original input success seed pieces).ports c) := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨s,rfl⟩ := (labels input success seed c).surjective q
    exact ⟨s,(port_move input success seed pieces c s).symm⟩
  · rintro ⟨q,rfl⟩
    exact ⟨labels input success seed c q,port_move input success seed pieces c q⟩

private def privateName (c : Coupon) :
    (original input success seed pieces).Private c ≃ (drawingNames input success seed pieces).Private c :=
  Equiv.subtypeEquivRight fun p => by
    rw [port_image input success seed pieces c]
    exact Iff.rfl

private def vertexName : (original input success seed pieces).Vertex ≃ (drawingNames input success seed pieces).Vertex := by
  change (CheckerboardNativeWire input success ⊕ ((c : Coupon) × (original input success seed pieces).Private c)) ≃
    (CheckerboardNativeWire input success ⊕ ((c : Coupon) × (drawingNames input success seed pieces).Private c))
  exact Equiv.sumCongr (rails input success)
    (Equiv.sigmaCongrRight (fun c : Coupon => privateName input success seed pieces c))

private theorem vertex_move (c : Coupon) (p : (original input success seed pieces).Local c) :
    vertexName input success seed pieces ((original input success seed pieces).vertex c p) =
      (drawingNames input success seed pieces).vertex c p := by
  let A := original input success seed pieces
  let B := drawingNames input success seed pieces
  obtain ⟨port | internal,rfl⟩ := (SymPlGH.orderedPortVertexEquiv (A.ports c)).surjective p
  · rw [SymPlGH.orderedPortVertexEquiv_port,NativeSeamGraph.vertex_port]
    have named := B.vertex_port c (labels input success seed c port)
    rw [port_move input success seed pieces c port] at named
    exact (congrArg Sum.inl (seam_move input success seed c port).symm).trans named.symm
  · rw [SymPlGH.orderedPortVertexEquiv_private,NativeSeamGraph.vertex_private]
    exact (B.vertex_private c (privateName input success seed pieces c internal)).symm

/-- A piece follows the original socket names along the positive
exchanged rotation. -/
def CheckerboardNativePiecesReadExchange : Prop :=
  ∀ (c : Coupon) (i : Fin (pieces c).width),
    addr input success seed c ((pieces c).order (finRotate (pieces c).width i)) =
      checkerboardNativeExchangedRotation input success seed
        (addr input success seed c ((pieces c).order i))

/-- The exchanged wheel places the literal pieces under their
original names. The whole seam graph and original local marks
are the objects of the conclusion. -/
theorem checkerboardNativeCompatibleDrawings_of_exchanged_rotations
    (reads : CheckerboardNativePiecesReadExchange input success seed pieces) :
    Nonempty (checkerboardNativeSeamGraph input success seed R pieces).CompatibleDrawings := by
  let placed := moved input success seed pieces
  have oldReads (c : Coupon) : CheckerboardNativePieceReadsRotation input success seed c (placed c) := by
    left
    intro i
    change Fin (pieces c).width at i
    let before := (pieces c).order i
    let after := (pieces c).order (finRotate (pieces c).width i)
    have first := checkerboardNativeDartRailExchange_socket input success seed c before
    have next := checkerboardNativeDartRailExchange_socket input success seed c after
    have pointwise := congrArg (flip input success) (reads c i)
    change _ = flip input success (flip input success
      ((Rows).rotation (flip input success (addr input success seed c before)))) at pointwise
    have exactExchange := pointwise.trans (checkerboardNativeDartRailExchange_twice input success _)
    exact next.symm.trans (exactExchange.trans (congrArg (Rows).rotation first))
  obtain ⟨actual⟩ := checkerboardNativeCompatibleDrawings_of_rotations input success seed placed oldReads
  refine ⟨⟨actual.piece,?_,actual.interiors_disjoint,actual.interiors_avoid_vertices⟩⟩
  intro c d p q
  refine (actual.vertex_contact c d p q).trans ?_
  rw [← vertex_move input success seed pieces c p,← vertex_move input success seed pieces d q]
  exact (vertexName input success seed pieces).injective.eq_iff

end SymPlGH.Record
