module

public import SymPlGH.Even.Direct.Seed.SeedFieldedValue
public import SymPlGH.Even.Direct.DigonPlanar
public import SymPlGH.Problem.BlackFace.BlackFacePublicSitePermutation

/-!
# The rows of the public map of an input

Lemmas 14.2 and 14.23: the vertex rows of the public plane map
of an input are its sites, each with its darts in the order of the rotation: the printed site row
read backwards (`board_vertexRows`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.Rows SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Record.Direct.SeedMap

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **The rows of a public map**: the printed site rows read backwards follow the rotation. -/
theorem publicMap_vertexRows (G : PlaneInput) (well : (publicBlockFaceMap G).WellFormed)
    (hostRot : ∀ d, publicBlockFaceHost G ((publicBlockFaceMap G).rotation d) = publicBlockFaceHost G d)
    (sites : List (PublicExteriorSite G)) (nd : sites.Nodup) (all : ∀ v, v ∈ sites) :
    VertexRows (publicBlockFaceMap G).rotation (sites.map fun v => (checkerboardOriginalSiteRow G v).reverse) := by
  have mem : ∀ v d, d ∈ (checkerboardOriginalSiteRow G v).reverse ↔ publicBlockFaceHost G d = v := fun v d => by
    rw [List.mem_reverse,mem_checkerboardOriginalSiteRow]
  refine ⟨?_,fun d => ?_,fun row hrow d hd => ?_⟩
  · refine List.nodup_flatten.mpr ⟨fun row hrow => ?_,?_⟩
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hrow
      exact List.nodup_reverse.mpr (checkerboardOriginalSiteRow_nodup G v)
    · refine List.pairwise_map.mpr (nd.imp fun {a b} ne d hda hdb => ne ?_)
      exact ((mem a d).mp hda).symm.trans ((mem b d).mp hdb)
  · exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem (all (publicBlockFaceHost G d)),(mem _ d).mpr rfl⟩
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hrow
    have host : publicBlockFaceHost G d = v := (mem v d).mp hd
    have hostR : publicBoundaryDiscHost G.toOrdinaryInput ((publicBlockFaceMap G).rotation d) = finSumFinEquiv v := by
      have := (hostRot d).trans host
      unfold publicBlockFaceHost at this
      exact (Equiv.symm_apply_eq _).mp this
    have key := publicSiteDartRow_formPerm G.toOrdinaryInput (finSumFinEquiv v) well _ hostR
    have back : ((publicBlockFaceMap G).rotationPermutation well).symm ((publicBlockFaceMap G).rotation d) = d := by
      rw [← MapCode.rotationPermutation_apply (publicBlockFaceMap G) well,Equiv.symm_apply_apply]
    rw [back] at key
    rw [List.formPerm_reverse,Equiv.Perm.inv_eq_iff_eq]
    unfold checkerboardOriginalSiteRow
    convert key.symm using 3

/-- The rows of the public map of an input: one per site, its darts in rotation order. -/
def boardRows (x : Input D) : List (List (Fin (board D x).dartCount)) :=
  (seedSites x).map fun v => (checkerboardOriginalSiteRow (seedGraph x) v).reverse

set_option maxHeartbeats 2000000 in
/-- The board rows are the vertex rows of the board rotation. -/
theorem board_vertexRows (x : Input D) (well : (board D x).WellFormed) :
    VertexRows (board D x).rotation (boardRows x) :=
  publicMap_vertexRows (seedGraph x) well (host_rotation x) (seedSites x) (seedSites_nodup x) (mem_seedSites x)

end SymPlGH.Record.Direct
