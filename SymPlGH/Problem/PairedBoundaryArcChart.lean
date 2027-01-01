module

public import SymPlGH.Problem.ClosedFaceBoundaryExtension
public import SymPlGH.Problem.Finite.FiniteClosedCoverHomeomorph

/-!
# Match an ordered pair of closed-disk boundary paths

Both literal paths retain their parameters. The two endpoint
identifications are the only overlaps in each boundary cover.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

private def patchRange {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {S : Set Y} (inside : range f ⊆ S) :
    range f ≃ₜ (Subtype.val ⁻¹' range f : Set S) where
  toFun x := ⟨⟨x.val,inside x.prop⟩,x.prop⟩
  invFun x := ⟨x.val.val,x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

/-- Arms joining the same two marked endpoints parameterize a
closed-disk rim. The resulting chart takes each model path
point to the actual point with the identical arm and time. -/
theorem exists_ambientFaceMap_of_twoBoundaryPaths (H K : Plane ≃ₜ Plane)
    {p q u v : Plane} (model : Bool → Path p q) (actual : Bool → Path u v)
    (modelSimple : ∀ i, Function.Injective (model i))
    (actualSimple : ∀ i, Function.Injective (actual i))
    (modelRim : range (model false) ∪ range (model true) = frontier (homeomorphicClosedDisk H))
    (actualRim : range (actual false) ∪ range (actual true) = frontier (homeomorphicClosedDisk K))
    (modelMeet : range (model false) ∩ range (model true) ⊆ ({p,q} : Set Plane))
    (actualMeet : range (actual false) ∩ range (actual true) ⊆ ({u,v} : Set Plane)) :
    ∃ F : Plane ≃ₜ Plane, F '' homeomorphicClosedDisk H = homeomorphicClosedDisk K ∧
      ∀ i t, F (model i t) = actual i t := by
  let M := frontier (homeomorphicClosedDisk H)
  let A := frontier (homeomorphicClosedDisk K)
  let m (i : Bool) : Set M := Subtype.val ⁻¹' range (model i)
  let a (i : Bool) : Set A := Subtype.val ⁻¹' range (actual i)
  have modelOn (i : Bool) : range (model i) ⊆ M := by
    change range (model i) ⊆ frontier (homeomorphicClosedDisk H)
    rw [← modelRim]
    cases i
    · exact subset_union_left
    · exact subset_union_right
  have actualOn (i : Bool) : range (actual i) ⊆ A := by
    change range (actual i) ⊆ frontier (homeomorphicClosedDisk K)
    rw [← actualRim]
    cases i
    · exact subset_union_left
    · exact subset_union_right
  let modelParam (i : Bool) : I ≃ₜ m i :=
    ((model i).continuous.isClosedEmbedding (modelSimple i)).isEmbedding.toHomeomorph.trans
      (patchRange (modelOn i))
  let actualParam (i : Bool) : I ≃ₜ a i :=
    ((actual i).continuous.isClosedEmbedding (actualSimple i)).isEmbedding.toHomeomorph.trans
      (patchRange (actualOn i))
  let matchArm (i : Bool) := (modelParam i).symm.trans (actualParam i)
  have atModel (i : Bool) (t : I) : (modelParam i t).val.val = model i t := rfl
  have atActual (i : Bool) (t : I) : (actualParam i t).val.val = actual i t := rfl
  have forward (i : Bool) (t : I) : (matchArm i (modelParam i t)).val.val = actual i t := by
    change (actualParam i ((modelParam i).symm (modelParam i t))).val.val = _
    rw [Homeomorph.symm_apply_apply,atActual]
  have backward (i : Bool) (t : I) : ((matchArm i).symm (actualParam i t)).val.val = model i t := by
    change (modelParam i ((actualParam i).symm (actualParam i t))).val.val = _
    rw [Homeomorph.symm_apply_apply,atModel]
  have coversM : ⋃ i, m i = univ := by
    apply subset_antisymm (subset_univ _)
    intro x _
    rcases (modelRim.symm ▸ x.prop : x.val ∈ range (model false) ∪ range (model true)) with h | h
    · exact mem_iUnion.mpr ⟨false,h⟩
    · exact mem_iUnion.mpr ⟨true,h⟩
  have coversA : ⋃ i, a i = univ := by
    apply subset_antisymm (subset_univ _)
    intro x _
    rcases (actualRim.symm ▸ x.prop : x.val ∈ range (actual false) ∪ range (actual true)) with h | h
    · exact mem_iUnion.mpr ⟨false,h⟩
    · exact mem_iUnion.mpr ⟨true,h⟩
  have coherent {s t : Plane} (input : Bool → Path s t) {i j : Bool}
      (meet : range (input false) ∩ range (input true) ⊆ ({s,t} : Set Plane))
      (inj : ∀ k, Function.Injective (input k)) (different : i ≠ j)
      {l r : I} (same : input i l = input j r) : l = r ∧ (l = 0 ∨ l = 1) := by
    have shared : input i l ∈ range (input false) ∩ range (input true) := by
      cases i <;> cases j
      · exact (different rfl).elim
      · exact ⟨mem_range_self l,⟨r,same.symm⟩⟩
      · exact ⟨⟨r,same.symm⟩,mem_range_self l⟩
      · exact (different rfl).elim
    rcases meet shared with atStart | atEnd
    · have l0 : l = 0 := inj i (atStart.trans (input i).source.symm)
      have r0 : r = 0 := inj j (same.symm.trans (atStart.trans (input j).source.symm))
      exact ⟨l0.trans r0.symm,Or.inl l0⟩
    · have atTarget := mem_singleton_iff.mp atEnd
      have l1 : l = 1 := inj i (atTarget.trans (input i).target.symm)
      have r1 : r = 1 := inj j (same.symm.trans (atTarget.trans (input j).target.symm))
      exact ⟨l1.trans r1.symm,Or.inr l1⟩
  have agreeM (i j : Bool) (x : M) (inI : x ∈ m i) (inJ : x ∈ m j) :
      (matchArm i ⟨x,inI⟩).val = (matchArm j ⟨x,inJ⟩).val := by
    by_cases same : i = j
    · subst j
      rfl
    obtain ⟨l,hl⟩ := (modelParam i).surjective ⟨x,inI⟩
    obtain ⟨r,hr⟩ := (modelParam j).surjective ⟨x,inJ⟩
    have physical : model i l = model j r := by
      rw [← atModel,← atModel,hl,hr]
    obtain ⟨equal,endpt⟩ := coherent model modelMeet modelSimple same physical
    apply Subtype.ext
    rw [← hl,← hr,forward,forward,← equal]
    rcases endpt with h | h
    · rw [h,(actual i).source,(actual j).source]
    · rw [h,(actual i).target,(actual j).target]
  have agreeA (i j : Bool) (x : A) (inI : x ∈ a i) (inJ : x ∈ a j) :
      ((matchArm i).symm ⟨x,inI⟩).val = ((matchArm j).symm ⟨x,inJ⟩).val := by
    by_cases same : i = j
    · subst j
      rfl
    obtain ⟨l,hl⟩ := (actualParam i).surjective ⟨x,inI⟩
    obtain ⟨r,hr⟩ := (actualParam j).surjective ⟨x,inJ⟩
    have physical : actual i l = actual j r := by
      rw [← atActual,← atActual,hl,hr]
    obtain ⟨equal,endpt⟩ := coherent actual actualMeet actualSimple same physical
    apply Subtype.ext
    rw [← hl,← hr,backward,backward,← equal]
    rcases endpt with h | h
    · rw [h,(model i).source,(model j).source]
    · rw [h,(model i).target,(model j).target]
  obtain ⟨mark,spot,_⟩ := exists_homeomorph_of_finiteClosedCover m a coversM coversA
    (fun i => (isCompact_range (model i).continuous).isClosed.preimage continuous_subtypeVal)
    (fun i => (isCompact_range (actual i).continuous).isClosed.preimage continuous_subtypeVal)
    matchArm agreeM agreeA
  obtain ⟨F,region,read⟩ := exists_ambientFaceMap_of_boundaryHomeomorph H K mark
  refine ⟨F,region,fun i t => ?_⟩
  change F (modelParam i t).val.val = _
  rw [read (modelParam i t).val,spot i (modelParam i t),forward]

end PlanarHom.MultiGraph
