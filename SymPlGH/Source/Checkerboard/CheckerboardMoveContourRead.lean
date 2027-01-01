module

public import SymPlGH.Source.Checkerboard.CheckerboardContourRead
public import SymPlGH.Source.Checkerboard.CheckerboardBigonReturns
public import SymPlGH.Source.Checkerboard.CheckerboardLeafReturns

/-!
# The contour certificate survives all three checkerboard cuts

Two primal joins update the vertex walk. Two dual joins update
the face walk. The leaf cut makes one join on each side. In every
case the new successor is read from the same original addresses.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode.CheckerboardContourRead

open Equiv Equiv.Perm Permutation

variable {source : MapCode} {well : source.WellFormed} {D : Type*} [Fintype D] [DecidableEq D]
variable {active : PermutationSystem D} {origin : D → Fin source.dartCount}
variable {primalEdges dualEdges : Set source.CanonicalEdgeDart}
variable (before : CheckerboardContourRead well active origin primalEdges dualEdges)
variable (mate : ∀ d, origin (active.right d) = source.pairing (origin d))

abbrev CheckerboardMoveContourRead.name (d : D) : source.CanonicalEdgeDart := source.checkerboardEdgeName well (origin d)
open CheckerboardMoveContourRead

include before mate

omit [Fintype D] [DecidableEq D] in
private theorem paired_names_ne {a b : D} (different : a ≠ b) (notMate : a ≠ active.right b) :
    name (well := well) (origin := origin) a ≠ name (well := well) (origin := origin) b := by
  intro same
  rcases (source.checkerboardEdgeName_eq_iff_samePhysicalEdge well (origin a) (origin b)).mp same with same | paired
  · exact different (before.injective same)
  · rw [← mate] at paired
    exact notMate (before.injective paired)

omit [Fintype D] in
private theorem add_both_returns {ambient : Perm (Fin source.dartCount)} {returned : Perm D}
    {edges : Set source.CanonicalEdgeDart}
    (reads : FirstReturnOnEmbedding (ambient * checkerboardForestDartSwap well edges) returned origin)
    (a b : D) (freshA : name (well := well) (origin := origin) a ∉ edges)
    (freshB : name (well := well) (origin := origin) b ∉ edges)
    (different : name (well := well) (origin := origin) b ≠ name (well := well) (origin := origin) a) :
    FirstReturnOnEmbedding
      (ambient * checkerboardForestDartSwap well
        (insert (name (well := well) (origin := origin) b) (insert (name (well := well) (origin := origin) a) edges)))
      ((returned * swap (active.right a) a) * swap (active.right b) b) origin := by
  have one := checkerboardForestFirstReturn_insert well reads before.injective _ a (mate a) freshA
  exact checkerboardForestFirstReturn_insert well one before.injective _ b (mate b) (by simp [different,freshB])

/-- Both degree-two edges join primal components. -/
theorem degreeTwo (M : active.DegreeTwoCut) :
    CheckerboardContourRead well M.after (origin ∘ M.origin)
      (insert (name (well := well) (origin := origin) M.nextDart)
        (insert (name (well := well) (origin := origin) M.dart) primalEdges)) dualEdges := by
  have distinct := before.paired_names_ne mate M.dart_ne_next M.secondMate_ne_dart.symm
  have rewired := before.add_both_returns mate before.primal M.dart M.nextDart
    (fun hit => before.fresh M.dart (Or.inl hit)) (fun hit => before.fresh M.nextDart (Or.inl hit)) distinct.symm
  refine before.of_cut M.origin M.dart M.nextDart mate M.origin_not_erased ?_ ?_ ?_
  · intro edge included
    simp only [Set.mem_union,Set.mem_insert_iff] at included ⊢
    tauto
  · exact FirstReturnOnEmbedding.trans _ _ _ origin M.origin before.injective rewired M.left_firstReturn
  · exact FirstReturnOnEmbedding.trans _ _ _ origin M.origin before.injective before.dual M.face_firstReturn

/-- Both bigon edges join dual components. -/
theorem bigon (M : active.faceDual.DegreeTwoCut) :
    CheckerboardContourRead well M.bigonAfter (origin ∘ M.origin) primalEdges
      (insert (name (well := well) (origin := origin) M.nextDart)
        (insert (name (well := well) (origin := origin) M.dart) dualEdges)) := by
  have distinct := before.paired_names_ne mate M.dart_ne_next M.secondMate_ne_dart.symm
  have rewired := before.add_both_returns mate before.dual M.dart M.nextDart
    (fun hit => before.fresh M.dart (Or.inr hit)) (fun hit => before.fresh M.nextDart (Or.inr hit)) distinct.symm
  refine before.of_cut M.origin M.dart M.nextDart mate M.origin_not_erased ?_ ?_ ?_
  · intro edge included
    simp only [Set.mem_union,Set.mem_insert_iff] at included ⊢
    tauto
  · exact FirstReturnOnEmbedding.trans _ _ _ origin M.origin before.injective before.primal M.bigon_left_firstReturn
  · exact FirstReturnOnEmbedding.trans _ _ _ origin M.origin before.injective rewired M.bigon_face_firstReturn

/-- The leaf attachment joins the primal forest, and the other
edge joins the dual forest, including at the terminal empty cut. -/
theorem leaf (M : active.LeafCut) :
    CheckerboardContourRead well M.after (origin ∘ M.origin)
      (insert (name (well := well) (origin := origin) M.dart) primalEdges)
      (insert (name (well := well) (origin := origin) M.nextDart) dualEdges) := by
  have primal := checkerboardForestFirstReturn_insert well before.primal before.injective _
    M.dart (mate M.dart) (fun hit => before.fresh M.dart (Or.inl hit))
  have dual := checkerboardForestFirstReturn_insert well before.dual before.injective _
    M.nextDart (mate M.nextDart) (fun hit => before.fresh M.nextDart (Or.inr hit))
  have kept (d : M.Survivor) : M.origin d ∉ [M.dart, M.nextDart, active.right M.dart, active.right M.nextDart] :=
    (M.survivorEquiv d).prop
  refine before.of_cut M.origin M.dart M.nextDart mate kept ?_ ?_ ?_
  · intro edge included
    simp only [Set.mem_union,Set.mem_insert_iff] at included ⊢
    tauto
  · exact FirstReturnOnEmbedding.trans _ _ _ origin M.origin before.injective primal M.left_firstReturn
  · exact FirstReturnOnEmbedding.trans _ _ _ origin M.origin before.injective dual M.face_firstReturn

end SymPlGH.Source.MapCode.CheckerboardContourRead
