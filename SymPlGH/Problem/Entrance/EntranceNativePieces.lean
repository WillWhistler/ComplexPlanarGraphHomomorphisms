module

public import SymPlGH.Problem.Entrance.EntranceComparisonPortOrder
public import SymPlGH.Problem.ExactRibbonChartExtension
public import SymPlGH.Problem.Entrance.EntranceSharedCurrents
public import SymPlGH.Problem.NativeSeam.NativeSeamRosterNames
public import SymPlGH.Problem.NativeSeam.NativeSeamCurrentCertification
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeamPieces
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardLocalReads

/-!
# Attach the measured seam names to the actual paid graphs

Each old rail takes the shore at its named original comparison port.
The two bank sources and their four inputs already use the listed
bank shores. The old vertex pieces use this same shared alphabet.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn Set SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion SymPlGH.TwoSorted.NativeOrderedRailPiece SymPlGH.TwoSorted.NativeRailPiece
open PlanarCounting.Statement (toPlanarHomGraph)
open SymPlGH.Record.CheckerboardSiteCoupon (sameLocalInput sameLocalInput_number localSocket_injective)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D)
  (row : ∀ e, NumberedRimCapMeasure (A.vertex (Sum.inr e)).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr e)))
  (width : E × Bool → ℕ)
  {state : E → EntranceState source one} (J : ∀ e, EntranceCompletion DL DR (state e))
  (arity : ∀ e, (state e).arity = width (e,true) + width (e,false))

abbrev EntranceNativePieces.coordinates (e : E) := comparisonPortNumber A.strip e (row e) width (arity e)
open EntranceNativePieces

abbrev comparisonWord (state : EntranceState source one) : Fin (4+state.arity) → Bool :=
  operatorContour (Fin.append (neutralChannelWord true) (neutralChannelWord false)) state.word

/-- Every shared rail keeps its actual comparison shore or its
selected shore bank, using the original numbered input rows. -/
def entranceRailShore : EntranceSharedRail width → Bool
  | .inl ⟨(e,side),i⟩ => shoreSide ((J e).owner.placed.gadget.ports (coordinates A row width arity e (.inr ⟨side,i⟩)))
  | .inr (_,bank,_) => bank

theorem bankWord_read (b : Bool) (i : Fin 2) : neutralChannelWord b i = b := by
  fin_cases i <;> rfl

omit [Nonempty I] in
private theorem comparisonRight_shore (e : E) (i : Fin 2) :
    comparisonWord (state e) (coordinates A row width arity e (.inl (true,i))) = true := by
  rw [comparisonPortNumber_right]
  simp only [comparisonWord,operatorContour,Fin.append_left,Function.comp_apply,Fin.rev_rev,bankWord_read]

omit [Nonempty I] in
private theorem comparisonLeft_shore (e : E) (i : Fin 2) :
    comparisonWord (state e) (coordinates A row width arity e (.inl (false,i))) = false := by
  rw [comparisonPortNumber_left]
  simp only [comparisonWord, operatorContour, Fin.append_left, Function.comp_apply, Fin.rev_rev, Fin.append_right,
      bankWord_read]

theorem typed_comparison (e : E) :
    comparisonWord (state e) =
      (entranceRailShore A row width J arity ∘ entranceSeam G width (.inr (.inl e))) ∘
          (coordinates A row width arity e).symm := by
  funext i
  obtain ⟨p,rfl⟩ := (coordinates A row width arity e).surjective i
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rcases p with ⟨bank,i⟩ | ⟨side,i⟩
  · cases bank
    · exact comparisonLeft_shore A row width arity e i
    · exact comparisonRight_shore A row width arity e i
  · exact ((J e).owner.placed.gadget.typed _).symm

/-- The literal comparison graph, with the checked orientation
of both old strips and both paid bank input intervals. -/
def entranceComparisonPiece (e : E) :
    NativeOrderedRailPiece R (EntranceSitePort G width (.inr (.inl e)))
      (entranceRailShore A row width J arity ∘ entranceSeam G width (.inr (.inl e))) :=
  nameSockets (J e).owner.placed.gadget (coordinates A row width arity e).symm (typed_comparison A row width J arity e)

/-- The actual paid two-port source at a completed comparison. -/
def completedEntranceBankPiece {b : Bool} {colour : I ↪ Fin l ⊕ Fin r}
    {C : NativeUniformCodeModel R b colour embed} (D₀ : NativeBankShoreData C) (x : D₀.Label) :
    NativeOrderedRailPiece R (Fin 2) (fun _ => b) :=
  nameSockets (D₀.paidPacketVacuum x).placed.gadget (Equiv.refl _) (by
    funext i
    have same : Fin.natAdd 0 i = i := Fin.ext (Nat.zero_add _)
    rw [← same]
    exact (Fin.append_right _ _ _).trans (bankWord_read b _))

/-- The three roles use the same exact shared rail names.
Old vertex pieces carry their transported original contour. -/
def entranceNativePieces
    (old : ∀ v, NativeOrderedRailPiece R (EntranceSitePort G width (.inl v))
      (entranceRailShore A row width J arity ∘ entranceSeam G width (.inl v))) :
    ∀ c, NativeOrderedRailPiece R (EntranceSitePort G width c)
      (entranceRailShore A row width J arity ∘ entranceSeam G width c)
  | .inl v => old v
  | .inr (.inl e) => entranceComparisonPiece A row width J arity e
  | .inr (.inr (e,false)) => completedEntranceBankPiece DL (J e).leftLabel
  | .inr (.inr (e,true)) => completedEntranceBankPiece DR (J e).rightLabel

variable (old : ∀ v, NativeOrderedRailPiece R (EntranceSitePort G width (.inl v))
  (entranceRailShore A row width J arity ∘ entranceSeam G width (.inl v)))

/-- The native graph uses the same original paid piece at every
old vertex, comparison site and vacuum source. -/
def entranceNativeGraph : NativeSeamGraph P (EntranceSitePort G width) (EntranceSharedRail width) :=
  NativeSeamGraph.ofOrderedPieces (entranceSeam G width) (entranceRailShore A row width J arity)
    (entranceNativePieces A row width J arity old)

abbrev literalGraph (input : FieldedInput P) :=
  toPlanarHomGraph (input.graph.val.toGraph (Classical.choose input.graph.property))

/-- Read the same local drawing after assigning its exact seam names. -/
def namedEntranceCouponDrawing {n : ℕ} {Socket : Type} {word : Fin n → Bool} {side : Socket → Bool}
    (coupon : ResidueBoundaryGadget R word) (order : Fin n ≃ Socket) (typed : word = side ∘ order)
    (drawing : PlaneDrawing (literalGraph coupon.input)) :
        PlaneDrawing (literalGraph (nameSockets coupon order typed).gadget.input) :=
  drawing.transport (sameLocalInput (nameSockets_input coupon order typed)).incidence.symm

/-- The named entrance coupon drawing places the port of socket `p` where the original drawing
    places the coupon port numbered `p`. -/
theorem namedEntranceCouponDrawing_port {n : ℕ} {Socket : Type} {word : Fin n → Bool} {side : Socket → Bool}
    (coupon : ResidueBoundaryGadget R word) (order : Fin n ≃ Socket) (typed : word = side ∘ order)
    (drawing : PlaneDrawing (literalGraph coupon.input)) (p : Socket) :
    (namedEntranceCouponDrawing coupon order typed drawing).point ((nameSockets coupon order typed).ports p) =
      drawing.point (coupon.ports (order.symm p)) := by
  let same := nameSockets_input coupon order typed
  change drawing.point ((sameLocalInput same).incidence.vertex ((nameSockets coupon order typed).ports p)) = _
  apply congrArg drawing.point
  apply localSocket_injective
  rw [sameLocalInput_number]
  exact ResidueBoundaryGadget.castMarkedWord_portNumber typed coupon (order.symm p)

/-- The actual placed comparison can be read in the graph of
the numbered native family, with every physical coordinate unchanged. -/
def entranceComparisonDrawing (e : E) (D₀ : PlaneDrawing (J e).completedGraph) :
    PlaneDrawing ((entranceNativeGraph A row width J arity old).localGraph (.inr (.inl e))) :=
  namedEntranceCouponDrawing (J e).owner.placed.gadget (coordinates A row width arity e).symm
    (typed_comparison A row width J arity e) D₀

theorem bankWord_native (b : Bool) : operatorContour (a := 0) (fun _ => b) (neutralChannelWord b) =
    (fun _ : Fin 2 => b) ∘ Equiv.refl _ := by
  funext i
  have same : Fin.natAdd 0 i = i := Fin.ext (Nat.zero_add _)
  rw [← same]
  exact (Fin.append_right _ _ _).trans (bankWord_read b _)

/-- Each literal marked bank source is read in its own piece of
the native family, retaining both original graph vertex coordinates. -/
def entranceLeftVacuumDrawing (e : E) (drawing : PlaneDrawing (DL.paidVacuumGraph (J e).leftLabel)) :
    PlaneDrawing ((entranceNativeGraph A row width J arity old).localGraph (.inr (.inr (e,false)))) :=
  namedEntranceCouponDrawing (DL.paidPacketVacuum (J e).leftLabel).placed.gadget (Equiv.refl _)
      (bankWord_native false) drawing

/-- The drawing of the right vacuum piece of an edge. -/
def entranceRightVacuumDrawing (e : E) (drawing : PlaneDrawing (DR.paidVacuumGraph (J e).rightLabel)) :
    PlaneDrawing ((entranceNativeGraph A row width J arity old).localGraph (.inr (.inr (e,true)))) :=
  namedEntranceCouponDrawing (DR.paidPacketVacuum (J e).rightLabel).placed.gadget (Equiv.refl _)
      (bankWord_native true) drawing

end SymPlGH.TwoSorted.NativeSourceOneRoster
