module

public import SymPlGH.Problem.ProperDiskArcSides
public import SymPlGH.Problem.Finite.FiniteClosedCoverHomeomorph

/-!
# Match two proper crosscuts with the outer boundary fixed

The boundary is fixed pointwise. On the crosscut the map takes
each old path parameter to the identical new path parameter.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

private def nestedPart {A B : Set Plane} (included : A ⊆ B) : (Subtype.val ⁻¹' A : Set B) ≃ₜ A where
  toFun p := ⟨p.val.val,p.prop⟩
  invFun p := ⟨⟨p.val,included p.prop⟩,p.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

private theorem pathBijection_on_ends {p q : Plane} (old new : Path p q)
    (oldSimple : Function.Injective old) (newSimple : Function.Injective new) :
    ∃ track : range old ≃ₜ range new,
      ∀ t : I, (track ⟨old t,⟨t,rfl⟩⟩).val = new t := by
  let a := (old.continuous.isClosedEmbedding oldSimple).isEmbedding.toHomeomorph
  let b := (new.continuous.isClosedEmbedding newSimple).isEmbedding.toHomeomorph
  let h := a.symm.trans b
  have reads (t : I) : (h ⟨old t,⟨t,rfl⟩⟩).val = new t := by
    have atT : (⟨old t,⟨t,rfl⟩⟩ : range old) = a t := rfl
    rw [atT]
    change (b (a.symm (a t))).val = new t
    rw [a.symm_apply_apply]
    rfl
  exact ⟨h,reads⟩

/-- Reparameterize one proper arc as another with the same
ordered endpoints, fixing every original boundary point. -/
theorem exists_properDiskArc_boundaryMap (H : Plane ≃ₜ Plane) {p q : Plane} (old new : Path p q)
    (oldSimple : Function.Injective old) (newSimple : Function.Injective new)
    (pBoundary : p ∈ frontier (homeomorphicClosedDisk H))
    (qBoundary : q ∈ frontier (homeomorphicClosedDisk H))
    (oldInside : ∀ t : I, Inside t → old t ∈ interior (homeomorphicClosedDisk H))
    (newInside : ∀ t : I, Inside t → new t ∈ interior (homeomorphicClosedDisk H)) :
    ∃ h : ↥(frontier (homeomorphicClosedDisk H) ∪ range old : Set Plane) ≃ₜ
      ↥(frontier (homeomorphicClosedDisk H) ∪ range new : Set Plane),
      (∀ x : (frontier (homeomorphicClosedDisk H) ∪ range old : Set Plane),
        x.val ∈ frontier (homeomorphicClosedDisk H) → (h x).val = x.val) ∧
      ∀ t : I, (h ⟨old t,Or.inr ⟨t,rfl⟩⟩).val = new t := by
  let R := frontier (homeomorphicClosedDisk H)
  let A := R ∪ range old
  let B := R ∪ range new
  obtain ⟨track,trackRead⟩ := pathBijection_on_ends old new oldSimple newSimple
  have fixedTrack (x : range old) (border : x.val ∈ R) : (track x).val = x.val := by
    have ends : x.val ∈ ({p,q} : Set Plane) :=
      properDiskArc_inter_frontier H old pBoundary qBoundary oldInside ▸ ⟨x.prop,border⟩
    rcases ends with atP | atQ
    · have read : x = ⟨old 0,⟨0,rfl⟩⟩ := Subtype.ext (atP.trans old.source.symm)
      exact (congrArg (fun z => (track z).val) read).trans ((trackRead 0).trans (new.source.trans atP.symm))
    · have read : x = ⟨old 1,⟨1,rfl⟩⟩ := Subtype.ext ((mem_singleton_iff.mp atQ).trans old.target.symm)
      exact (congrArg (fun z => (track z).val) read).trans
        ((trackRead 1).trans (new.target.trans (mem_singleton_iff.mp atQ).symm))
  have fixedBack (x : range new) (border : x.val ∈ R) : (track.symm x).val = x.val := by
    have ends : x.val ∈ ({p,q} : Set Plane) :=
      properDiskArc_inter_frontier H new pBoundary qBoundary newInside ▸ ⟨x.prop,border⟩
    have reads (t : I) : (track.symm ⟨new t,⟨t,rfl⟩⟩).val = old t := by
      have same : (⟨new t,⟨t,rfl⟩⟩ : range new) = track ⟨old t,⟨t,rfl⟩⟩ :=
        Subtype.ext (trackRead t).symm
      rw [same,track.symm_apply_apply]
    rcases ends with atP | atQ
    · have read : x = ⟨new 0,⟨0,rfl⟩⟩ := Subtype.ext (atP.trans new.source.symm)
      exact (congrArg (fun z => (track.symm z).val) read).trans ((reads 0).trans (old.source.trans atP.symm))
    · have read : x = ⟨new 1,⟨1,rfl⟩⟩ := Subtype.ext ((mem_singleton_iff.mp atQ).trans new.target.symm)
      exact (congrArg (fun z => (track.symm z).val) read).trans
        ((reads 1).trans (old.target.trans (mem_singleton_iff.mp atQ).symm))
  let partA : Bool → Set A
    | false => Subtype.val ⁻¹' range old
    | true => Subtype.val ⁻¹' R
  let partB : Bool → Set B
    | false => Subtype.val ⁻¹' range new
    | true => Subtype.val ⁻¹' R
  let patch : ∀ i, partA i ≃ₜ partB i
    | false => ((nestedPart (A := range old) (B := A) subset_union_right).trans track).trans
      (nestedPart (A := range new) (B := B) subset_union_right).symm
    | true => (nestedPart (A := R) (B := A) subset_union_left).trans
      (nestedPart (A := R) (B := B) subset_union_left).symm
  have reads (t : I) (original : A) (atOld : original.val = old t) (whereOld : original ∈ partA false) :
      (patch false ⟨original,whereOld⟩).val.val = new t := by
    change (track ⟨original.val,whereOld⟩).val = _
    have same : (⟨original.val,whereOld⟩ : range old) = ⟨old t,⟨t,rfl⟩⟩ := Subtype.ext atOld
    rw [same]
    exact trackRead t
  have coversA : ⋃ i, partA i = univ := by
    apply subset_antisymm (subset_univ _)
    intro x _
    rcases x.prop with here | here
    · exact mem_iUnion.mpr ⟨true,here⟩
    · exact mem_iUnion.mpr ⟨false,here⟩
  have coversB : ⋃ i, partB i = univ := by
    apply subset_antisymm (subset_univ _)
    intro x _
    rcases x.prop with here | here
    · exact mem_iUnion.mpr ⟨true,here⟩
    · exact mem_iUnion.mpr ⟨false,here⟩
  have closeA (i : Bool) : IsClosed (partA i) := by
    cases i
    · exact (isCompact_range old.continuous).isClosed.preimage continuous_subtypeVal
    · exact isClosed_frontier.preimage continuous_subtypeVal
  have closeB (i : Bool) : IsClosed (partB i) := by
    cases i
    · exact (isCompact_range new.continuous).isClosed.preimage continuous_subtypeVal
    · exact isClosed_frontier.preimage continuous_subtypeVal
  have agrees (i j : Bool) (z : A) (first : z ∈ partA i) (last : z ∈ partA j) :
      (patch i ⟨z,first⟩).val = (patch j ⟨z,last⟩).val := by
    cases i <;> cases j
    · rfl
    · exact Subtype.ext (fixedTrack ⟨z.val,first⟩ last)
    · exact Subtype.ext (fixedTrack ⟨z.val,last⟩ first).symm
    · rfl
  have undoes (i j : Bool) (z : B) (first : z ∈ partB i) (last : z ∈ partB j) :
      ((patch i).symm ⟨z,first⟩).val = ((patch j).symm ⟨z,last⟩).val := by
    cases i <;> cases j
    · rfl
    · exact Subtype.ext (fixedBack ⟨z.val,first⟩ last)
    · exact Subtype.ext (fixedBack ⟨z.val,last⟩ first).symm
    · rfl
  obtain ⟨h,atPatch,_⟩ := exists_homeomorph_of_finiteClosedCover partA partB coversA coversB closeA closeB patch agrees undoes
  refine ⟨h,?_,?_⟩
  · intro x on
    exact congrArg Subtype.val (atPatch true ⟨x,on⟩)
  · intro t
    let x : A := ⟨old t,Or.inr ⟨t,rfl⟩⟩
    have on : x ∈ partA false := ⟨t,rfl⟩
    exact (congrArg Subtype.val (atPatch false ⟨x,on⟩)).trans (reads t x rfl on)

end PlanarHom.MultiGraph
