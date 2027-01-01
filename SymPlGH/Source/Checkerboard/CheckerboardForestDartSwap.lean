module

public import SymPlGH.Source.Checkerboard.CheckerboardTrackGraph
public import SymPlGH.Source.Permutation.PermutationEraseFirstReturn
public import SymPlGH.Source.Permutation.PermutationFirstReturnRightFactor

/-!
# Cross the selected original edges in a contour walk

A selected edge swaps its two original flags. Each other dart
keeps its address. Adding a fresh edge composes with precisely
the transposition on its two flags.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation
open scoped Classical

variable {source : MapCode} (well : source.WellFormed)

noncomputable def crossForestDart (edges : Set source.CanonicalEdgeDart)
    (dart : Fin source.dartCount) : Fin source.dartCount :=
  if source.checkerboardEdgeName well dart ∈ edges then source.pairing dart else dart

theorem crossForestDart_involutive (edges : Set source.CanonicalEdgeDart) :
    Function.Involutive (crossForestDart well edges) := by
  intro dart
  by_cases cross : source.checkerboardEdgeName well dart ∈ edges
  · simp [crossForestDart, cross, source.checkerboardEdgeName_mate well, well.2.1 dart]
  · simp [crossForestDart, cross]

/-- The product of disjoint original dart transpositions on the named edges. -/
noncomputable def checkerboardForestDartSwap (edges : Set source.CanonicalEdgeDart) :
    Perm (Fin source.dartCount) :=
  (crossForestDart_involutive well edges).toPerm _

/-- The forest dart swap reverses darts of the selected edges and fixes the others. -/
theorem checkerboardForestDartSwap_apply (edges : Set source.CanonicalEdgeDart)
    (dart : Fin source.dartCount) :
    checkerboardForestDartSwap well edges dart =
      if source.checkerboardEdgeName well dart ∈ edges then source.pairing dart else dart := rfl

/-- The forest dart swap of the empty set is the identity. -/
@[simp] theorem checkerboardForestDartSwap_empty :
    checkerboardForestDartSwap well ∅ = 1 := by
  ext dart
  simp [checkerboardForestDartSwap_apply]

/-- A fresh named edge adds one swap at its actual two addresses. -/
theorem checkerboardForestDartSwap_insert (edges : Set source.CanonicalEdgeDart)
    (dart : Fin source.dartCount) (fresh : source.checkerboardEdgeName well dart ∉ edges) :
    checkerboardForestDartSwap well (insert (source.checkerboardEdgeName well dart) edges) =
      checkerboardForestDartSwap well edges * swap (source.pairing dart) dart := by
  ext d
  by_cases first : d = dart
  · subst d
    rw [checkerboardForestDartSwap_apply, ite_eq_left (Set.mem_insert _ _), Equiv.Perm.mul_apply,
      swap_apply_right, checkerboardForestDartSwap_apply, source.checkerboardEdgeName_mate well,
      ite_eq_right fresh]
  by_cases last : d = source.pairing dart
  · subst d
    rw [checkerboardForestDartSwap_apply, source.checkerboardEdgeName_mate well,
      ite_eq_left (Set.mem_insert _ _), Equiv.Perm.mul_apply, swap_apply_left,
      checkerboardForestDartSwap_apply, ite_eq_right fresh, well.2.1]
  have other : source.checkerboardEdgeName well d ≠ source.checkerboardEdgeName well dart :=
    fun equal => ((source.checkerboardEdgeName_eq_iff_samePhysicalEdge well d dart).mp equal).elim first last
  rw [Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne last first, checkerboardForestDartSwap_apply,
    checkerboardForestDartSwap_apply]
  simp [other]

/-- First return after adding one original active edge to the contour forest. -/
theorem checkerboardForestFirstReturn_insert {D : Type*} [DecidableEq D]
    {ambient : Perm (Fin source.dartCount)} {retained : Perm D} {origin : D → Fin source.dartCount}
    {edges : Set source.CanonicalEdgeDart}
    (reads : FirstReturnOnEmbedding (ambient * checkerboardForestDartSwap well edges) retained origin)
    (injective : Function.Injective origin) (a b : D) (mate : origin a = source.pairing (origin b))
    (fresh : source.checkerboardEdgeName well (origin b) ∉ edges) :
    FirstReturnOnEmbedding (ambient * checkerboardForestDartSwap well
      (insert (source.checkerboardEdgeName well (origin b)) edges)) (retained * swap a b) origin := by
  rw [checkerboardForestDartSwap_insert well edges (origin b) fresh, ← mul_assoc, ← mate]
  exact reads.mul_right_supported (swap (origin a) (origin b)) (swap a b)
    (embedded_swap origin injective a b) (fun _ miss => swap_apply_of_ne_of_ne (miss a) (miss b))

end SymPlGH.Source.MapCode
