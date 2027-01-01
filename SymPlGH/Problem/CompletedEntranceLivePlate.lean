module

public import SymPlGH.Problem.Native.NativeCompletedEntranceSlotReader
public import SymPlGH.Problem.Ordered.OrderedMeasuredRimPatch
public import SymPlGH.Problem.SharedGapCircleDirections

/-!
# Place both marked vacuum input cuts at a measured comparison

The actual completed owner occupies the same comparison plate.
The retained output sockets keep their original rim times. The
four input rails occupy the preceding open gap in contour order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing
open PlanarCounting.Statement (toPlanarHomGraph)
open Set unitInterval

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I₀ U : Type} [Fintype I₀] [DecidableEq I₀] [Nonempty I₀] {lc rc : I₀ ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {state : EntranceState source one} (J : EntranceCompletion DL DR state)

abbrev CompletedEntranceLivePlate.marked := J.owner.placed.gadget
open CompletedEntranceLivePlate

/-- The actual fixed completed owner's graph before external sewing. -/
abbrev completedGraph :=
  toPlanarHomGraph ((marked J).input.graph.val.toGraph (Classical.choose (marked J).input.graph.property))

/-- The two original input rows use the reversed port indices
of the paid rectangular contour. -/
abbrev completedRightPort (i : Fin 2) :=
  (marked J).ports (Fin.castAdd state.arity (Fin.castAdd 2 i).rev)

/-- The original left input uses the second, distinct input interval. -/
abbrev completedLeftPort (i : Fin 2) :=
  (marked J).ports (Fin.castAdd state.arity (Fin.natAdd 2 i).rev)

/-- The retained output is in positive original order. -/
abbrev completedOutputPort (i : Fin state.arity) :=
  (marked J).ports (Fin.natAdd 4 i)

variable {lo hi : unitInterval} (gap : lo < hi)

/-- Four literal times strictly inside the selected open input gap. -/
def completedInputTime (i : Fin 4) : unitInterval :=
  ⟨SharedGap.socketHeight (lo : ℝ) (hi : ℝ) i,
    (lo.2.1.trans (SharedGap.lo_lt_socketHeight _ _ gap i).le),
    (SharedGap.socketHeight_lt_hi _ _ gap i).le.trans hi.2.2⟩

/-- The completed input time lies in the plate interval. -/
theorem completedInputTime_mem (i : Fin 4) :
    completedInputTime gap i ∈ Set.Ioo lo hi :=
  ⟨SharedGap.lo_lt_socketHeight _ _ gap i,SharedGap.socketHeight_lt_hi _ _ gap i⟩

end SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
