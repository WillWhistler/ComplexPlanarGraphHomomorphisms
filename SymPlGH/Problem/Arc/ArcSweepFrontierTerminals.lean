module

public import SymPlGH.Problem.RoundLegCrossing
public import SymPlGH.Problem.ProperArcFamilyIsotopy
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import SymPlGH.Problem.RedexDiskCrosscutGluing
/-!
# The named physical terminals on the replaced outer frontier

Each already swept child disk carries its original stubs. The
outer frontier follows the old rim outside the maximal children
and follows each moved cut across its child disk. This keeps
one terminal per original port, with an exact read of its place.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set

/-- The physical part of a completed child side is the set of
its disjoint original stubs. The cut hits each stub precisely
at its named terminal. -/
structure ArcSweepStubs {P : Type*} (port : P ↪ Plane) (physical rim disk cut : Set Plane) where
  terminal : {p : P // port p ∈ rim} → Plane
  stub : ∀ p : {p : P // port p ∈ rim}, Path (port p.val) (terminal p)
  exactStubs : physical ∩ disk = ⋃ p, range (stub p)
  separate : Pairwise (fun p q => Disjoint (range (stub p)) (range (stub q)))
  cutInside : cut ⊆ disk
  terminalHit : ∀ p, range (stub p) ∩ cut = {terminal p}

namespace ArcSweepStubs

variable {P : Type*} {port : P ↪ Plane} {physical rim disk cut : Set Plane}

end ArcSweepStubs

end PlanarHom.MultiGraph
