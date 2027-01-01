module

public import SymPlGH.Problem.Twin.TwinSplitBasePlane
public import PlanarHom.FisherLeafAttachments

/-!
# Planarity of one rooted twin moment package

The package is a path rooted at its external first vertex, together
with the prescribed indexed loops at every path position. The copied
Apache PlanarHom attachment theorem supplies the loop drawing for all
positions simultaneously.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open Classical

/-- Position zero is the root; every later position is one private
vertex of the rooted package. -/
def rootedPackagePositionEquiv (n : ℕ) :
    PUnit ⊕ Fin n ≃ Fin (n + 1) where
  toFun
    | .inl _ => 0
    | .inr i => i.succ
  invFun := Fin.cases (.inl PUnit.unit) (fun i => .inr i)
  left_inv := by
    rintro (u | i)
    · cases u
      rfl
    · rfl
  right_inv := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i _ => rfl

/-- The ordinary path on `n + 1` positions, named as a rooted graph
with `n` private vertices. -/
def rootedPackagePath (n : ℕ) :
    PlanarHom.RootedGraph (Fin n) (Fin n) :=
  (PlanarHom.Fisher.pointPath (n + 1)).reindex
    (rootedPackagePositionEquiv n).symm (Equiv.refl _)

/-- A straight, monotone drawing of the rooted path. -/
theorem rootedPackagePath_planar (n : ℕ) :
    (rootedPackagePath n).Planar := by
  have hmono : StrictMono (fun i : Fin (n + 1) =>
      PlanarHom.Fisher.linearProjection (0 : ℝ)
        ((i.val : ℝ), 0)) := by
    intro i j hij
    have hcast : (i.val : ℝ) < (j.val : ℝ) := by
      exact_mod_cast hij
    simpa [PlanarHom.Fisher.linearProjection] using hcast
  have hpath : (PlanarHom.Fisher.pointPath (n + 1)).Planar :=
    ⟨PlanarHom.Fisher.monotonePathDrawing
      (fun i : Fin (n + 1) => ((i.val : ℝ), 0)) 0 hmono⟩
  exact (PlanarHom.MultiGraph.planar_reindex_iff
    (PlanarHom.Fisher.pointPath (n + 1))
    (rootedPackagePositionEquiv n).symm (Equiv.refl _)).mpr hpath

/-- Separate edge occurrences for every prescribed loop. -/
abbrev TwinPackageLoopEdge (package : TwinMomentPackage) :=
  Σ position : Fin (package.evenDegrees.length + 1),
    Fin (package.loopCountAt position)

/-- The physical package path with all its original-interaction loops,
viewed as a rooted graph for attachment at one edge end. -/
def rootedTwinPackage (package : TwinMomentPackage) :
    PlanarHom.RootedGraph
      (Fin package.evenDegrees.length)
      (Fin package.evenDegrees.length ⊕ TwinPackageLoopEdge package) :=
  (rootedPackagePath package.evenDegrees.length).addIndexedLoops
    (fun loop : TwinPackageLoopEdge package =>
      (rootedPackagePositionEquiv package.evenDegrees.length).symm
        loop.1)

/-- One complete package, including repeated loops at a position,
has an actual crossing-free plane drawing. -/
theorem rootedTwinPackage_planar (package : TwinMomentPackage) :
    (rootedTwinPackage package).Planar := by
  exact (rootedPackagePath_planar package.evenDegrees.length).addIndexedLoops
    (fun loop : TwinPackageLoopEdge package =>
      (rootedPackagePositionEquiv package.evenDegrees.length).symm
        loop.1)

end SymPlGH.GHStatement
