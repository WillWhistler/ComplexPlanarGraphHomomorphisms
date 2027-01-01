module

public import SymPlGH.Problem.TwoSorted.TwoSortedRootedMacroCode
public import SymPlGH.Problem.ProductPendantRead
public import PlanarHom.TwoTerminalParallelStrip
public import PlanarHom.TwoTerminalSeriesStrip
public import PlanarHom.PlaneDrawingSelectiveReverse

/-!
# A planar rooted gadget for one transferred mark

The first path uses the two Gram bundles. The second path has a
prescribed multiplicity on its first leg and the rest of a full period
on its second leg. The old vertex is the only attachment vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom
open scoped Classical

namespace ProductPendant

private abbrev PathSite := PUnit.{1} ⊕ (Empty ⊕ Empty)

/-- There are two paths, with one bundle at each end of each path. -/
abbrev Edge (period front : ℕ) :=
  (Fin 1 ⊕ Fin (period-1)) ⊕ (Fin front ⊕ Fin (period-front))

/-- The same-side end of an edge of the pendant gadget: the root for the edges at the root, and
    none otherwise. -/
def sameEnd {period front : ℕ} : Edge period front → Option (Fin 1)
  | .inl (.inl _) | .inr (.inl _) => none
  | .inl (.inr _) | .inr (.inr _) => some 0

/-- The opposite-side end of an edge of the pendant gadget. -/
def oppositeEnd {period front : ℕ} : Edge period front → Fin 2
  | .inl _ => 0
  | .inr _ => 1

/-- Number the four bundles without dropping empty ones. -/
def edgeEquiv {period front : ℕ} (positive : 0 < period) (bound : front ≤ period) :
    Edge period front ≃ Fin (2*period) :=
  (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- The same numbered graph can be read in either shore orientation. -/
def rooted {period front : ℕ} (positive : 0 < period) (bound : front ≤ period) :
    RootedBipartiteMacro 1 2 (2*period) where
  sameEnd e := sameEnd ((edgeEquiv positive bound).symm e)
  oppositeEnd e := oppositeEnd ((edgeEquiv positive bound).symm e)

/-- The rooted pendant macro has the same same-end map as the pendant. -/
@[simp] theorem macro_sameEnd {period front : ℕ} (positive : 0 < period) (bound : front ≤ period)
    (e : Edge period front) :
    (rooted positive bound).sameEnd (edgeEquiv positive bound e) = sameEnd e := by
  simp [rooted]

/-- The rooted pendant macro has the same opposite-end map as the pendant. -/
@[simp] theorem macro_oppositeEnd {period front : ℕ} (positive : 0 < period) (bound : front ≤ period)
    (e : Edge period front) :
    (rooted positive bound).oppositeEnd (edgeEquiv positive bound e) = oppositeEnd e := by
  simp [rooted]

private def pathSiteEquiv : PathSite ≃ Fin 1 :=
  (MultiGraph.sumEmptyEquiv _ _).trans (Equiv.ofUnique _ _)

private def terminalVertexEquiv : Bool ⊕ (PathSite ⊕ PathSite) ≃ PUnit ⊕ (Fin 1 ⊕ Fin 2) where
  toFun
    | .inl false => .inl PUnit.unit
    | .inl true => .inr (.inl 0)
    | .inr p => .inr (.inr (finSumFinEquiv ((Equiv.sumCongr pathSiteEquiv pathSiteEquiv) p)))
  invFun
    | .inl _ => .inl false
    | .inr (.inl _) => .inl true
    | .inr (.inr p) => .inr ((Equiv.sumCongr pathSiteEquiv pathSiteEquiv).symm (finSumFinEquiv.symm p))
  left_inv := by
    rintro (b | p)
    · cases b <;> rfl
    · simp
  right_inv := by
    rintro (u | i | p)
    · cases u
      rfl
    · simp only [Sum.inr.injEq, Sum.inl.injEq]
      exact Subsingleton.elim _ _
    · simp

private def terminalGraph (period front : ℕ) :
    TwoTerminal (PathSite ⊕ PathSite) (Edge period front) :=
  ((TwoTerminal.parallelEdges 1).series (TwoTerminal.parallelEdges (period-1))).parallel
    ((TwoTerminal.parallelEdges front).series (TwoTerminal.parallelEdges (period-front)))

private def flip {period front : ℕ} : Edge period front → Bool
  | .inl (.inl _) | .inr (.inl _) => false
  | .inl (.inr _) | .inr (.inr _) => true

private def incidence {period front : ℕ} (positive : 0 < period) (bound : front ≤ period) :
    MultiGraph.IncidenceEquiv ((terminalGraph period front).reverseWhere flip)
      (rooted positive bound).toLeftRootedGraph where
  vertex := terminalVertexEquiv
  edge := edgeEquiv positive bound
  src_eq := by
    rintro ((e | e) | (e | e)) <;>
      simp only [RootedBipartiteMacro.toLeftRootedGraph, macro_sameEnd, sameEnd] <;> rfl
  dst_eq := by
    rintro ((e | e) | (e | e)) <;>
      simp only [RootedBipartiteMacro.toLeftRootedGraph, macro_oppositeEnd] <;> rfl

/-- The literal numbered graph on the left is a planar attachment. -/
theorem macro_leftPlanar {period front : ℕ} (positive : 0 < period) (bound : front ≤ period) :
    (rooted positive bound).toLeftRootedGraph.Planar := by
  have planar : (terminalGraph period front).Planar :=
    ((TwoTerminal.StripDrawing.parallelEdges 1).series
      (TwoTerminal.StripDrawing.parallelEdges (period-1)) |>.parallel
      ((TwoTerminal.StripDrawing.parallelEdges front).series
        (TwoTerminal.StripDrawing.parallelEdges (period-front)))).planarEdgeGadget.planar
  exact (incidence positive bound).planar_iff.mp (planar.reverseWhere flip)

/-- Reorienting every occurrence gives the right-rooted presentation. -/
theorem macro_rightPlanar {period front : ℕ} (positive : 0 < period) (bound : front ≤ period) :
    (rooted positive bound).toRightRootedGraph.Planar :=
  (macro_leftPlanar positive bound).reverse

end ProductPendant

end SymPlGH.TwoSorted
