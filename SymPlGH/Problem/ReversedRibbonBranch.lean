module

public import SymPlGH.Problem.Original.OriginalChildContour

/-!
# The reverse arc of an original ribbon branch

Each named child port retains its physical point, original cut
time and strip when the measured arc is traversed in reverse.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.OriginalRibbonBranch

open Set unitInterval Kasteleyn

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {U : V → Set Plane} {R : E → Set Plane}
  {plates : ∀ v, ExactDrawingVertexDisk D v (U v)} {bands : ∀ e, ExactDrawingEdgeStrip plates e (R e)}
  {a : Dart E} {word : List (Dart E)} (branch : OriginalRibbonBranch plates bands a word)

/-- Reverse the actual child arc, retaining the same cap and
measuring the original directed ports in the opposite order. -/
def reverse : OriginalRibbonBranch plates bands a word.reverse := by
  let index (i : Fin word.reverse.length) : Fin word.length := (i.cast List.length_reverse).rev
  have indexRead (i : Fin word.reverse.length) : word.get (index i) = word.reverse.get i := by
    simp [List.get_eq_getElem,List.getElem_reverse,index,Fin.rev,Nat.sub_sub,Nat.add_comm]
  have surjective : Function.Surjective index := by
    intro j
    exact ⟨j.rev.cast List.length_reverse.symm,by simp [index]⟩
  let paths := branch.arc.path.symm
  let visits (i : Fin word.reverse.length) : I := unitInterval.symm (branch.arc.time (index i))
  let directed : OrderedRedexBoundaryArc D.support (originalDartCutPoint plates ∘ word.reverse.get)
      branch.finish branch.start :=
    ⟨paths,branch.arc.simple.comp unitInterval.symm_bijective.injective,visits,
      fun i => (inside_symm_iff _).mpr (branch.arc.inside (index i)),
      fun _ _ before => symm_lt_symm.mpr (branch.arc.order (Fin.rev_lt_rev.mpr before)),
      fun i => by
        change branch.arc.path (unitInterval.symm (unitInterval.symm (branch.arc.time (index i)))) = _
        rw [unitInterval.symm_symm,branch.arc.atPort]
        exact congrArg (originalDartCutPoint plates) (indexRead i),
      by
        rw [Path.symm_range,branch.arc.exactPorts]
        rw [← surjective.range_comp (originalDartCutPoint plates ∘ word.get)]
        apply congrArg Set.range
        funext i
        exact congrArg (originalDartCutPoint plates) (indexRead i)⟩
  refine ⟨branch.chart,branch.region,branch.finish,branch.start,directed,?_,?_,?_⟩
  · exact branch.rim.trans (by rw [show directed.path = branch.arc.path.symm from rfl,Path.symm_range])
  · rw [show directed.path = branch.arc.path.symm from rfl,Path.symm_range,branch.contacts,Set.pair_comm]
  · intro d
    rw [List.mem_reverse,branch.ports]

end PlanarHom.MultiGraph.PlaneDrawing.OriginalRibbonBranch
