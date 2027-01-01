module

public import SymPlGH.Problem.Mixed.MixedEntrancePieces
public import SymPlGH.Problem.Entrance.EntrancePaidTemplateGeometry

/-!
# Serialize the literal signed comparison on the mixed atlas

The output word and the two bank words are read at their original
measured locations. Direct physical hosts only occur in the retained
vertex rows and have no comparison template of their own.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.NativeOrderedRailPiece SymPlGH.TwoSorted.MarkedRectangularOperator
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

/-- The old socket list uses the actual native measured output word. -/
def mixedEntranceComparisonOldSocket (wire : MixedEntranceRail (H := H) width → TemplateSocket)
    (e : E) (i : Fin (state e).arity) : TemplateSocket :=
  wire (mixedEntranceSeam G width (.inr (.inl e))
    ((mixedEntranceComparisonPortNumber A row width arity e).symm (Fin.natAdd 4 i)))

/-- The completed template reads each actual printed port, with
no changed graph row or marks. -/
theorem mixedEntranceComparisonTemplate_eq (wire : MixedEntranceRail (H := H) width → TemplateSocket) (e : E) :
    let C := mixedEntranceComparisonPiece A row width J arity e
    let out := mixedEntranceComparisonOldSocket A row width arity wire e
    let right := fun i : Fin 2 => wire (.inl (.inr (e,true,i)))
    let left := fun i : Fin 2 => wire (.inl (.inr (e,false,i)))
    (completedEntranceTemplateProgram P).run
        ((J e).completedLocalCoupon,((List.ofFn right,List.ofFn left),List.ofFn out)) =
      C.templateOccurrence C.order (wire ∘ mixedEntranceSeam G width (.inr (.inl e))) := by
  intro C out right left
  let num := mixedEntranceComparisonPortNumber A row width arity e
  have ⟨graph,physical,identity,sockets⟩ := (J e).completedEntranceTemplateProgram_exact right left out
  have paidTemplate : C.templateOccurrence C.order (wire ∘ mixedEntranceSeam G width (.inr (.inl e))) =
      ((J e).owner.placed.gadget.input,List.ofFn (localSocketNumber ∘ (J e).owner.placed.gadget.ports),
        List.range (4+(state e).arity),List.ofFn (wire ∘ mixedEntranceSeam G width (.inr (.inl e)) ∘ num.symm)) :=
    nameSockets_templateOccurrence_physicalOrder _ _ _ _
  rw [paidTemplate]
  apply Prod.ext graph
  apply Prod.ext physical
  apply Prod.ext identity
  refine sockets.trans (congrArg List.ofFn ?_)
  funext i
  obtain ⟨p,rfl⟩ := num.surjective i
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  let contour := operatorContour (Fin.append right left) out
  rcases p with ⟨b,j⟩ | ⟨b,j⟩
  · have atLeft (j : Fin 2) : num (.inl (false,j)) = Fin.castAdd (state e).arity (Fin.natAdd 2 j).rev := rfl
    have atRight (j : Fin 2) : num (.inl (true,j)) = Fin.castAdd (state e).arity (Fin.castAdd 2 j).rev := rfl
    cases b
    · change contour (num (.inl (false,j))) = left j
      rw [atLeft]
      simp only [contour,operatorContour,Fin.append_left,Function.comp_apply,Fin.rev_rev,Fin.append_right]
    · change contour (num (.inl (true,j))) = right j
      rw [atRight]
      simp only [contour,operatorContour,Fin.append_left,Function.comp_apply,Fin.rev_rev]
  · have place (p : MixedEntrancePort G width (.inr (.inl e))) (j : Fin (state e).arity)
        (rank : num p = Fin.natAdd 4 j) : contour (num p) = wire (mixedEntranceSeam G width (.inr (.inl e)) p) := by
      have names : num.symm (Fin.natAdd 4 j) = p :=
        (congrArg num.symm rank.symm).trans (num.symm_apply_apply p)
      rw [rank]
      exact (Fin.append_right _ _ _).trans (congrArg (wire ∘ mixedEntranceSeam G width (.inr (.inl e))) names)
    cases b
    · exact place (.inr ⟨false, j⟩) _ (comparisonPortNumber_oldLast A.strip (.inl e) (row e) (mixedEntranceWidth width)
        (arity e) j)
    · exact place (.inr ⟨true, j⟩) _ (comparisonPortNumber_oldFirst A.strip (.inl e) (row e) (mixedEntranceWidth width)
        (arity e) j)

end SymPlGH.TwoSorted.NativeSourceOneRoster
