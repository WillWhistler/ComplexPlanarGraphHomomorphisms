module

public import Schoenflies.SimpleArc

/-!
# Finitely many specified points in one exterior corridor

Join each tip to the same exterior root by a finite polygonal path.
Their union stays in the corridor and is compact and preconnected.
-/

@[expose] public section

noncomputable section

open Set

namespace Schoenflies

variable {J : Type} [Finite J] [Nonempty J]
variable {U : Set Plane} {root : Plane}

/-- A finite family of specified tips distinct from the root lies
with that root in a preconnected compact union of nondegenerate
segments inside the same open corridor. -/
theorem exists_preconnected_segment_cover (openU : IsOpen U) (connected : IsPreconnected U)
    (rootIn : root ∈ U) (tip : J → Plane) (tipIn : ∀ j, tip j ∈ U) (different : ∀ j, root ≠ tip j) :
    ∃ pieces : List Piece, (∀ p ∈ pieces, p.Nondeg) ∧
      IsCompact (cover pieces) ∧ IsPreconnected (cover pieces) ∧
      cover pieces ⊆ U ∧ root ∈ cover pieces ∧ ∀ j, tip j ∈ cover pieces := by
  classical
  let _ := Fintype.ofFinite J
  have paths (j : J) := exists_poly_of_isPreconnected openU connected rootIn (tipIn j)
  choose vertices nonempty inside first last using paths
  have rootOn (j : J) : root ∈ poly (vertices j) := first j ▸ head_mem_poly (nonempty j)
  have tipOn (j : J) : tip j ∈ poly (vertices j) := last j ▸ getLast_mem_poly (nonempty j)
  let pieces := Finset.univ.toList.flatMap (fun j : J => segsOf (vertices j))
  have exactCover : cover pieces = ⋃ j, poly (vertices j) := by
    simp only [pieces,cover_flatMap_list,Finset.mem_toList,Finset.mem_univ,iUnion_true]
    apply congrArg iUnion
    funext j
    exact cover_segsOf_eq (rootOn j) (tipOn j) (different j)
  have nondegenerate : ∀ p ∈ pieces, Piece.Nondeg p := by
    intro p present
    obtain ⟨j,_,inPath⟩ := List.mem_flatMap.mp present
    exact segsOf_nondeg (vertices j) p inPath
  refine ⟨pieces,nondegenerate,?_,?_,?_,?_,?_⟩
  · rw [exactCover]
    exact isCompact_iUnion fun j => isCompact_poly (vertices j)
  · rw [exactCover]
    exact isPreconnected_iUnion ⟨root,Set.mem_iInter.mpr rootOn⟩
      (fun j => (isConnected_poly (nonempty j)).isPreconnected)
  · rw [exactCover]
    exact Set.iUnion_subset inside
  · rw [exactCover]
    obtain ⟨j⟩ := ‹Nonempty J›
    exact Set.mem_iUnion.mpr ⟨j,rootOn j⟩
  · intro j
    rw [exactCover]
    exact Set.mem_iUnion.mpr ⟨j,tipOn j⟩

end Schoenflies
