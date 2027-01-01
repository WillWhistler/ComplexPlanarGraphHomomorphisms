module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardInitialRoster
public import SymPlGH.Source.Map.MapOrbitPortListCyclicRotation

/-!
# Unique original host owner of a black socket

The selected face has its supplied start. Every other face starts
at its canonical representative, so the original rows contain
exactly one owner of each black socket.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedNonzeroConnectedInput R
private abbrev graph (x : Input R) := x.val.val.val.val.graph
private abbrev code (x : Input R) := publicBlockFaceMap (graph R x)
private abbrev stamp (x : Input R) (d : Fin (code R x).dartCount) :=
  checkerboardBlackSocketPair (publicNegativeRoster (graph R x)).length d.val

attribute [local irreducible] publicBoundaryDiscMap

end SymPlGH.Record
