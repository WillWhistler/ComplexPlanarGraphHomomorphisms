module

public import SymPlGH.Problem.Mixed.MixedEntranceSeams
public import SymPlGH.Problem.Entrance.EntranceNativePieces

/-!
# Use actual native comparison pieces on the mixed original atlas

Only the signed carrier midpoints have comparison and bank pieces.
Their local port order comes from their original measured cuts. The
remaining shared rails are ordinary direct physical host seams.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeOrderedRailPiece
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {V E H : Type} {G : MultiGraph V (E ⊕ H)} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D)
  (row : ∀ e : E, NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e))))
  (width : E × Bool → ℕ)
  {state : E → EntranceState source one} (J : ∀ e, EntranceCompletion DL DR (state e))
  (arity : ∀ e, (state e).arity = width (e,true)+width (e,false))

/-- Read the native comparison from the actual selected signed
midpoint of the common mixed atlas. -/
def mixedEntranceComparisonPortNumber (e : E) :
    MixedEntrancePort G width (.inr (.inl e)) ≃ Fin (4+(state e).arity) :=
  comparisonPortNumber A.strip (Sum.inl e) (row e) (mixedEntranceWidth width) (arity e)

local notation "position[" e "]" => mixedEntranceComparisonPortNumber A row width arity e
local notation "sideWord[" e "]" => operatorContour
    (Fin.append (neutralChannelWord true) (neutralChannelWord false)) (state e).word

/-- The actual printed shore of each mixed shared rail. -/
def mixedEntranceRailShore : MixedEntranceRail (H := H) width → Bool
  | .inl (.inl ⟨(e,b),i⟩) => shoreSide ((J e).owner.placed.gadget.ports (position[e] (.inr ⟨b,i⟩)))
  | .inl (.inr (_,b,_)) => b
  | .inr _ => false

private theorem bankSide (b : Bool) (i : Fin 2) : neutralChannelWord b i = b := by
  fin_cases i <;> rfl

/-- The physical number of the signed midpoint port gives its actual shore. -/
theorem mixed_entrance_comparison_port_side (e : E) :
    sideWord[e] =
      (mixedEntranceRailShore A row width J arity ∘ mixedEntranceSeam G width (.inr (.inl e))) ∘ (position[e]).symm := by
  funext i
  obtain ⟨p,rfl⟩ := (position[e]).surjective i
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rcases p with ⟨b,j⟩ | ⟨b,j⟩
  · cases b
    · change sideWord[e] (comparisonPortNumber A.strip (.inl e) (row e) (mixedEntranceWidth width) (arity e) (.inl (false,j))) = false
      rw [comparisonPortNumber_left]
      simp only [operatorContour,Fin.append_left,Function.comp_apply,Fin.rev_rev,Fin.append_right,bankSide]
    · change sideWord[e] (comparisonPortNumber A.strip (.inl e) (row e) (mixedEntranceWidth width) (arity e) (.inl (true,j))) = true
      rw [comparisonPortNumber_right]
      simp only [operatorContour,Fin.append_left,Function.comp_apply,Fin.rev_rev,bankSide]
  · exact ((J e).owner.placed.gadget.typed _).symm

/-- The signed comparison's actual paid graph with the mixed
atlas's exact original port names. -/
def mixedEntranceComparisonPiece (e : E) :
    NativeOrderedRailPiece R (MixedEntrancePort G width (.inr (.inl e)))
      (mixedEntranceRailShore A row width J arity ∘ mixedEntranceSeam G width (.inr (.inl e))) :=
  nameSockets (J e).owner.placed.gadget (position[e]).symm (mixed_entrance_comparison_port_side A row width J arity e)

local notation "Shore" => mixedEntranceRailShore A row width J arity

/-- Retain all original vertex pieces and both bank pieces at
exactly each signed comparison. There is no physical host piece. -/
def mixedEntrancePieces (old : ∀ v, NativeOrderedRailPiece R (MixedEntrancePort G width (.inl v))
    (Shore ∘ mixedEntranceSeam G width (.inl v))) :
    ∀ c, NativeOrderedRailPiece R (MixedEntrancePort G width c) (Shore ∘ mixedEntranceSeam G width c)
  | .inl v => old v
  | .inr (.inl e) => mixedEntranceComparisonPiece A row width J arity e
  | .inr (.inr (e,false)) => completedEntranceBankPiece DL (J e).leftLabel
  | .inr (.inr (e,true)) => completedEntranceBankPiece DR (J e).rightLabel

/-- The common typed graph contains the literal retained circuits
and signed comparison circuits, joined also at the physical hosts. -/
def mixedEntranceGraph (old : ∀ v, NativeOrderedRailPiece R (MixedEntrancePort G width (.inl v))
    (Shore ∘ mixedEntranceSeam G width (.inl v))) :
    NativeSeamGraph P (MixedEntrancePort G width) (MixedEntranceRail (H := H) width) :=
  NativeSeamGraph.ofOrderedPieces (mixedEntranceSeam G width) Shore (mixedEntrancePieces A row width J arity old)

end SymPlGH.TwoSorted.NativeSourceOneRoster
