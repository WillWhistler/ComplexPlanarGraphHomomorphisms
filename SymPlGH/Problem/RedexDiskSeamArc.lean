module

public import SymPlGH.Problem.RedexDiskGluing
public import Schoenflies.FaceCyclesProof

/-!
# Join disks along a single embedded boundary arc

A given common boundary arc is one of the two pieces between
its endpoints on each Jordan rim. The other pieces are the
exposed boundary of the sewn disk.
-/

@[expose] public section

noncomputable section

namespace Schoenflies

open Set

/-- A literal arc on a Jordan curve determines its other arc,
with exactly the same named endpoints. -/
theorem IsJordanCurve.exists_arcComplement_of_arc {C S : Set Plane} {p q : Plane}
    (curve : IsJordanCurve C) (arc : IsArcBetween S p q) (within : S ⊆ C) (apart : p ≠ q) :
    ∃ T, IsArcBetween T p q ∧ T ∪ S = C ∧ T ∩ S = {p,q} := by
  obtain ⟨A,B,a,b,cover,meet⟩ := curve.two_arcs (within arc.left_mem) (within arc.right_mem) apart
  let J := S \ {p,q}
  have jConn : IsPreconnected J := arc.isPreconnected_diff
  have inAB : J ⊆ A ∪ B := fun _ h => cover.symm ▸ within h.1
  have closedArc {W : Set Plane} (L : IsArcBetween W p q) : IsClosed W := by
    obtain ⟨f,cont,_,rfl,_,_⟩ := L
    exact (isCompact_Icc.image_of_continuousOn cont).isClosed
  have single : J ⊆ A ∨ J ⊆ B := by
    classical
    by_cases allA : J ⊆ A
    · exact Or.inl allA
    by_cases allB : J ⊆ B
    · exact Or.inr allB
    exfalso
    obtain ⟨x,inJ,outA⟩ := Set.not_subset.mp allA
    obtain ⟨y,inJ',outB⟩ := Set.not_subset.mp allB
    have fits : J ⊆ Bᶜ ∪ Aᶜ := by
      intro z hz
      by_cases h : z ∈ B
      · exact Or.inr (fun also => hz.2 (meet ▸ (show z ∈ A ∩ B from ⟨also,h⟩)))
      · exact Or.inl h
    obtain ⟨z,inZ,notB,notA⟩ := jConn _ _ (closedArc b).isOpen_compl (closedArc a).isOpen_compl fits
      ⟨y,inJ',outB⟩ ⟨x,inJ,outA⟩
    exact (inAB inZ).elim notA notB
  rcases single with left | right
  · have all : S ⊆ A := by
      intro z on
      by_cases endp : z ∈ ({p,q} : Set Plane)
      · rcases mem_insert_iff.mp endp with rfl | rfl
        · exact a.left_mem
        · exact a.right_mem
      · exact left ⟨on,endp⟩
    have same := a.eq_of_subset arc all
    exact ⟨B,b,(congrArg (B ∪ ·) same).trans ((union_comm _ _).trans cover),
      (congrArg (B ∩ ·) same).trans ((inter_comm _ _).trans meet)⟩
  · have all : S ⊆ B := by
      intro z on
      by_cases endp : z ∈ ({p,q} : Set Plane)
      · rcases mem_insert_iff.mp endp with rfl | rfl
        · exact b.left_mem
        · exact b.right_mem
      · exact right ⟨on,endp⟩
    have same := b.eq_of_subset arc all
    exact ⟨A,a,(congrArg (A ∪ ·) same).trans cover,(congrArg (A ∩ ·) same).trans meet⟩

end Schoenflies

namespace PlanarHom.MultiGraph

open Set

/-- Every ambient disk chart puts a Jordan loop on its native
frontier in the exact Euclidean coordinates. -/
theorem homeomorphicClosedDisk_frontier_isJordan (H : Plane ≃ₜ Plane) :
    Schoenflies.IsJordanCurve (euclideanCoordinates '' frontier (homeomorphicClosedDisk H)) := by
  let coordinate := euclideanCoordinates.toHomeomorph
  let g := (coordinate.symm.trans H).trans coordinate
  obtain ⟨f,hf,rangeF⟩ := Schoenflies.isJordanCurve_modelCurve
  have chart : g '' Schoenflies.modelCurve = coordinate '' frontier (homeomorphicClosedDisk H) := by
    rw [homeomorphicClosedDisk_frontier_eq,← image_unitSphere_euclideanCoordinates,Set.image_image,Set.image_image]
    apply congrArg (fun k : Plane → Schoenflies.Plane => k '' Metric.sphere (0 : Plane) 1)
    funext p
    change coordinate (H (coordinate.symm (coordinate p))) = coordinate (H p)
    rw [coordinate.symm_apply_apply]
  refine ⟨g ∘ f,⟨g.continuous.comp_continuousOn hf.continuousOn,congrArg g hf.closes,
    g.injective.comp_injOn hf.injOn⟩,?_⟩
  calc
    (g ∘ f) '' (unitInterval : Set ℝ) = g '' (f '' unitInterval) := (Set.image_image g f _).symm
    _ = _ := (congrArg (fun X : Set Schoenflies.Plane => g '' X) rangeF).trans chart

/-- Two actual closed disks sew along a literal shared seam.
Only its two endpoints remain on the union frontier. -/
theorem exists_gluedDisk_of_boundaryArc_with_exact_seam (H K : Plane ≃ₜ Plane) {S : Set Plane} {p q : Plane}
    (arc : Schoenflies.IsArcBetween (euclideanCoordinates '' S) (euclideanCoordinates p) (euclideanCoordinates q))
    (apart : p ≠ q) (seam : homeomorphicClosedDisk H ∩ homeomorphicClosedDisk K = S)
    (seamH : S ⊆ frontier (homeomorphicClosedDisk H))
    (seamK : S ⊆ frontier (homeomorphicClosedDisk K)) :
    ∃ C : Plane ≃ₜ Plane, homeomorphicClosedDisk C = homeomorphicClosedDisk H ∪ homeomorphicClosedDisk K ∧
      frontier (homeomorphicClosedDisk C) ∩ S = {p,q} := by
  obtain ⟨L,l,coversL,meetsL⟩ :=
    (homeomorphicClosedDisk_frontier_isJordan H).exists_arcComplement_of_arc
      arc (Set.image_mono seamH) (euclideanCoordinates.injective.ne apart)
  obtain ⟨R,r,coversR,meetsR⟩ :=
    (homeomorphicClosedDisk_frontier_isJordan K).exists_arcComplement_of_arc
      arc (Set.image_mono seamK) (euclideanCoordinates.injective.ne apart)
  let A := euclideanCoordinates ⁻¹' L
  let B := euclideanCoordinates ⁻¹' R
  have leftShape : euclideanCoordinates '' A = L := Set.image_preimage_eq _ euclideanCoordinates.surjective
  have rightShape : euclideanCoordinates '' B = R := Set.image_preimage_eq _ euclideanCoordinates.surjective
  have frontierH : frontier (homeomorphicClosedDisk H) = A ∪ S := by
    apply Set.image_injective.mpr euclideanCoordinates.injective
    rw [image_union,leftShape,coversL]
  have frontierK : frontier (homeomorphicClosedDisk K) = B ∪ S := by
    apply Set.image_injective.mpr euclideanCoordinates.injective
    rw [image_union,rightShape,coversR]
  have fit (M : Plane ≃ₜ Plane) : frontier (homeomorphicClosedDisk M) ⊆ homeomorphicClosedDisk M := by
    rw [frontier,(homeomorphicClosedDisk_isCompact M).isClosed.closure_eq]
    exact sdiff_subset
  have meet : A ∩ B ⊆ ({p,q} : Set Plane) := by
    rintro z ⟨inA,inB⟩
    have belongs : z ∈ S := seam ▸ (show z ∈ homeomorphicClosedDisk H ∩ homeomorphicClosedDisk K from
      ⟨fit H (frontierH.symm ▸ (show z ∈ A ∪ S from Or.inl inA)),
        fit K (frontierK.symm ▸ (show z ∈ B ∪ S from Or.inl inB))⟩)
    have read : euclideanCoordinates z ∈ ({euclideanCoordinates p,euclideanCoordinates q} : Set _) :=
      meetsL ▸ (show euclideanCoordinates z ∈ L ∩ (euclideanCoordinates '' S) from ⟨inA,⟨z,belongs,rfl⟩⟩)
    rcases mem_insert_iff.mp read with left | right
    · exact Or.inl (euclideanCoordinates.injective left)
    · exact Or.inr (euclideanCoordinates.injective (mem_singleton_iff.mp right))
  obtain ⟨_,⟨z,inS,rfl⟩,off⟩ := arc.nonempty_diff
  have nonempty : (S \ (A ∪ B)).Nonempty := by
    refine ⟨z,inS,?_⟩
    rintro (inA | inB)
    · exact off (meetsL ▸ (show euclideanCoordinates z ∈ L ∩ euclideanCoordinates '' S from ⟨inA,⟨z,inS,rfl⟩⟩))
    · exact off (meetsR ▸ (show euclideanCoordinates z ∈ R ∩ euclideanCoordinates '' S from ⟨inB,⟨z,inS,rfl⟩⟩))
  obtain ⟨C,filled,rim⟩ := exists_gluedDisk_of_sharedBoundary H K (leftShape.symm ▸ l) (rightShape.symm ▸ r)
    meet frontierH frontierK seam nonempty
  have meetA : A ∩ S = ({p,q} : Set Plane) := by
    apply Set.image_injective.mpr euclideanCoordinates.injective
    rw [image_inter euclideanCoordinates.injective,leftShape,meetsL,image_pair]
  have meetB : B ∩ S = ({p,q} : Set Plane) := by
    apply Set.image_injective.mpr euclideanCoordinates.injective
    rw [image_inter euclideanCoordinates.injective,rightShape,meetsR,image_pair]
  refine ⟨C,filled,?_⟩
  rw [homeomorphicClosedDisk_frontier_eq,rim,union_inter_distrib_right,meetA,meetB,union_self]

/-- Sewing along one shared boundary arc gives the exact union
of the two disks. -/
theorem exists_gluedDisk_of_boundaryArc (H K : Plane ≃ₜ Plane) {S : Set Plane} {p q : Plane}
    (arc : Schoenflies.IsArcBetween (euclideanCoordinates '' S) (euclideanCoordinates p) (euclideanCoordinates q))
    (apart : p ≠ q) (seam : homeomorphicClosedDisk H ∩ homeomorphicClosedDisk K = S)
    (seamH : S ⊆ frontier (homeomorphicClosedDisk H))
    (seamK : S ⊆ frontier (homeomorphicClosedDisk K)) :
    ∃ C : Plane ≃ₜ Plane, homeomorphicClosedDisk C = homeomorphicClosedDisk H ∪ homeomorphicClosedDisk K := by
  obtain ⟨C,shape,_⟩ := exists_gluedDisk_of_boundaryArc_with_exact_seam H K arc apart seam seamH seamK
  exact ⟨C,shape⟩

/-- A thin intersection of two closed disks is on both actual
frontiers. -/
theorem thinDiskIntersection_subset_frontiers (H K : Plane ≃ₜ Plane) {S : Set Plane}
    (seam : homeomorphicClosedDisk H ∩ homeomorphicClosedDisk K = S)
    (thin : interior S = ∅) :
    S ⊆ frontier (homeomorphicClosedDisk H) ∩ frontier (homeomorphicClosedDisk K) := by
  let A := homeomorphicClosedDisk H
  let B := homeomorphicClosedDisk K
  have interEmpty : interior A ∩ interior B = ∅ := by
    rw [← interior_inter,seam,thin]
  have apartInside : Disjoint (interior A) (interior B) := Set.disjoint_iff_inter_eq_empty.mpr interEmpty
  have aClear : A ⊆ (interior B)ᶜ := by
    change homeomorphicClosedDisk H ⊆ _
    rw [← homeomorphicClosedDisk_closure_interior H]
    exact closure_minimal (Set.disjoint_left.mp apartInside) isOpen_interior.isClosed_compl
  have bClear : B ⊆ (interior A)ᶜ := by
    change homeomorphicClosedDisk K ⊆ _
    rw [← homeomorphicClosedDisk_closure_interior K]
    exact closure_minimal (Set.disjoint_left.mp apartInside.symm) isOpen_interior.isClosed_compl
  intro x on
  have both : x ∈ A ∩ B := seam.symm ▸ on
  exact ⟨⟨subset_closure both.1,bClear both.2⟩,⟨subset_closure both.2,aClear both.1⟩⟩

/-- An intersection with empty interior is a shared boundary
arc of the two disks. -/
theorem exists_gluedDisk_of_thinArcIntersection (H K : Plane ≃ₜ Plane) {S : Set Plane} {p q : Plane}
    (arc : Schoenflies.IsArcBetween (euclideanCoordinates '' S) (euclideanCoordinates p) (euclideanCoordinates q))
    (apart : p ≠ q) (seam : homeomorphicClosedDisk H ∩ homeomorphicClosedDisk K = S)
    (thin : interior S = ∅) :
    ∃ C : Plane ≃ₜ Plane, homeomorphicClosedDisk C = homeomorphicClosedDisk H ∪ homeomorphicClosedDisk K := by
  have contact := thinDiskIntersection_subset_frontiers H K seam thin
  exact exists_gluedDisk_of_boundaryArc H K arc apart seam
    (contact.trans inter_subset_left) (contact.trans inter_subset_right)

end PlanarHom.MultiGraph
