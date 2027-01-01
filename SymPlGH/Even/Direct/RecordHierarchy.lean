module

public import SymPlGH.Even.Direct.RecordInterface
public import SymPlGH.Source.Map.MapMoves

/-!
# The planar hierarchy of a terminal drawing: tree contraction and innermost caps

Lemma 14.23 (body fusion) and Lemma 14.34, with Section 12: every component of the old macro graph is read
along the contour of the thickening of a planar spanning tree, and the remaining edges are closed by caps,
innermost first, each cap joining two adjacent occurrences.

On the combinatorial map of the drawing (`Macro.toMap`: darts the ports, rotation the port
order, pairing the two ends of a ribbon) this is an **elimination**: a sequence of moves, each
either the contraction of an edge between two distinct vertices (`MapCode.contractEdge`, the
fusion of two nodes along one ribbon; a spanning tree is contracted by such moves) or the
deletion of a loop whose two darts are consecutive in the rotation (`MapCode.deleteEdge`, a
cap on two adjacent ports of one node), ending at the map without darts.

* `PlanarElimination`: such a sequence of moves.
* `PlanarElimination.exists_of_isPlanar`: every componentwise planar map has one; the moves
  contract edges between distinct vertices while there are any, and then delete an adjacent
  loop (the Euler count gives one in a planar map all of whose edges are loops).
* `PlanarElimination.isPlanar`: conversely a well-formed map with an elimination is planar.
* `TerminalState.planarElimination`: the drawing of every terminal state has one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode

/-- **An elimination of a combinatorial map** (Section 14): contractions of edges between
distinct vertices (the fusion of two nodes along one ribbon) and deletions of loops whose
two darts are consecutive at their vertex (a cap on two adjacent ports), down to the map
without darts. -/
inductive PlanarElimination : MapCode → Type
  | empty {code : MapCode} (noDarts : code.dartCount = 0) : PlanarElimination code
  | contract {code : MapCode} (well : code.WellFormed) (dart : Fin code.dartCount)
      (distinct : ¬(code.rotationPermutation well).SameCycle dart (code.pairing dart))
      (rest : PlanarElimination (code.contractEdge well dart)) : PlanarElimination code
  | cap {code : MapCode} (well : code.WellFormed) (dart : Fin code.dartCount)
      (adjacent : code.rotation dart = code.pairing dart)
      (rest : PlanarElimination (code.deleteEdge well dart)) : PlanarElimination code

namespace PlanarElimination

/-- The number of moves of an elimination. -/
def length : {code : MapCode} → PlanarElimination code → ℕ
  | _, empty _ => 0
  | _, contract _ _ _ rest => rest.length + 1
  | _, cap _ _ _ rest => rest.length + 1

private theorem exists_of_isPlanar_of_edgeCount :
    ∀ (n : ℕ) (code : MapCode), code.edgeCount = n → code.IsPlanar → Nonempty (PlanarElimination code) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n smaller =>
    intro code count plane
    by_cases noDarts : code.dartCount = 0
    · exact ⟨empty noDarts⟩
    let first : Fin code.dartCount := ⟨0,Nat.pos_of_ne_zero noDarts⟩
    by_cases loops : ∀ d, (code.rotationPermutation plane.1).SameCycle d (code.pairing d)
    · obtain ⟨d,adjacent⟩ := code.exists_adjacent_pair_of_planar_of_all_loops plane first loops
      have rest := (code.deleteEdge_isPlanar_iff_adjacent plane.1 d adjacent).mpr plane
      have fewer := code.deleteEdge_edgeCount_add_one plane.1 d
      obtain ⟨e⟩ := smaller _ (by omega) _ rfl rest
      exact ⟨cap plane.1 d adjacent e⟩
    · push Not at loops
      obtain ⟨d,distinct⟩ := loops
      have rest := (code.contractEdge_isPlanar_iff plane.1 d distinct).mpr plane
      have fewer := code.contractEdge_edgeCount_add_one plane.1 d
      obtain ⟨e⟩ := smaller _ (by omega) _ rfl rest
      exact ⟨contract plane.1 d distinct e⟩

/-- **Every planar map has an elimination** (Lemma 14.23): contract edges between
distinct vertices (a spanning forest) while there are any; in a planar map all of whose
edges are loops some loop has consecutive darts, and its deletion keeps the map planar. -/
theorem exists_of_isPlanar {code : MapCode} (plane : code.IsPlanar) : Nonempty (PlanarElimination code) :=
  exists_of_isPlanar_of_edgeCount _ code rfl plane

/-- A well-formed map with an elimination is planar: every move preserves and reflects
planarity, and the map without darts is planar. -/
theorem isPlanar {code : MapCode} (e : PlanarElimination code) (well : code.WellFormed) : code.IsPlanar := by
  induction e with
  | @empty code noDarts =>
      refine ⟨well,?_⟩
      simp [MapCode.eulerCharacteristic,MapCode.componentCount,MapCode.vertexCount,MapCode.faceCount,
        MapCode.edgeCount,MapCode.countOrbits,noDarts]
  | @contract code well' dart distinct rest ih =>
      exact (code.contractEdge_isPlanar_iff well' dart distinct).mp (ih (code.contractEdge_wellFormed well' dart))
  | @cap code well' dart adjacent rest ih =>
      exact (code.deleteEdge_isPlanar_iff_adjacent well' dart adjacent).mp (ih (code.deleteEdge_wellFormed well' dart))

/-- **Planarity is the existence of an elimination** for a well-formed map. -/
theorem isPlanar_iff {code : MapCode} : code.IsPlanar ↔ code.WellFormed ∧ Nonempty (PlanarElimination code) :=
  ⟨fun plane => ⟨plane.1,exists_of_isPlanar plane⟩,fun ⟨well,⟨e⟩⟩ => e.isPlanar well⟩

end PlanarElimination

end SymPlGH.Record.Direct
