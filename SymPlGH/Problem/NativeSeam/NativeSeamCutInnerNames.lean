module

public import SymPlGH.Problem.NativeSeam.NativeSeamCutContraction

/-!
# Read a square cut by its literal internal rail names
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamGraph

open SymPlGH.TwoSorted.NativeSourceOneRoster
open scoped Classical BigOperators

variable {q : ℕ} {P : Presentation q q} {C Wire : Type} {Port : C → Type}
  (A : NativeSeamGraph P Port Wire) (internal : Set Wire)
  {I : Type} (names : I ≃ {w : Wire // w ∈ internal})

/-- Retain the two shore-typed assignments while indexing both by
the original lane names of the selected square cut. -/
def cutInteriorByNames : (I → Fin q) ≃ A.CutInterior internal where
  toFun a := (fun w => a (names.symm ⟨w.val.val,w.property⟩),
    fun w => a (names.symm ⟨w.val.val,w.property⟩))
  invFun a i :=
    let w := names i
    if h : A.side w.val = false then a.1 ⟨⟨w.val,h⟩,w.property⟩
    else a.2 ⟨⟨w.val,Bool.eq_true_of_ne_false h⟩,w.property⟩
  left_inv a := by
    funext i
    dsimp only
    split <;> exact congrArg a (names.symm_apply_apply i)
  right_inv a := by
    apply Prod.ext
    · funext w
      have id : names (names.symm ⟨w.val.val,w.property⟩) = ⟨w.val.val,w.property⟩ :=
        names.apply_symm_apply _
      simp only [id,dite_eq_left w.val.property]
    · funext w
      have id : names (names.symm ⟨w.val.val,w.property⟩) = ⟨w.val.val,w.property⟩ :=
        names.apply_symm_apply _
      have right : A.side w.val.val ≠ false := by simp [w.val.property]
      simp only [id,dite_eq_right right]

/-- Every internal slot of an assembled assignment reads its own
numbered colour and retains its original shore. -/
theorem cutInteriorByNames_sharedColour (outside : A.CutExterior internal)
    (pins : I → Fin q) (i : I) :
    let w := names i
    A.sharedColour ((A.cutColourChart internal).symm (outside,A.cutInteriorByNames internal names pins)) w.val =
      if A.side w.val = false then .inl (pins i) else .inr (pins i) := by
  intro w
  let inner := A.cutInteriorByNames internal names pins
  unfold sharedColour
  split
  · rename_i side
    change Sum.inl (if h : w.val ∈ internal then inner.1 ⟨⟨w.val,side⟩,h⟩
      else outside.1 ⟨⟨w.val,side⟩,h⟩) = _
    rw [dite_eq_left w.property]
    exact congrArg Sum.inl (congrArg pins (names.symm_apply_apply i))
  · rename_i side
    have right := Bool.eq_true_of_ne_false side
    change Sum.inr (if h : w.val ∈ internal then inner.2 ⟨⟨w.val,right⟩,h⟩
      else outside.2 ⟨⟨w.val,right⟩,h⟩) = _
    rw [dite_eq_left w.property]
    exact congrArg Sum.inr (congrArg pins (names.symm_apply_apply i))

/-- Keeping the exterior and the named colour at a wire keeps its
exact shore-tagged shared state. -/
theorem cutInteriorByNames_sharedColour_congr (outside : A.CutExterior internal)
    (first second : I → Fin q) (w : Wire)
    (equal : ∀ i : I, (names i).val = w → first i = second i) :
    A.sharedColour ((A.cutColourChart internal).symm (outside,A.cutInteriorByNames internal names first)) w =
      A.sharedColour ((A.cutColourChart internal).symm (outside,A.cutInteriorByNames internal names second)) w := by
  let fuse := (A.cutColourChart internal).symm
  let f := A.cutInteriorByNames internal names first
  let s := A.cutInteriorByNames internal names second
  by_cases inRegion : w ∈ internal
  · obtain ⟨i,read⟩ := names.surjective ⟨w,inRegion⟩
    have wire : (names i).val = w := congrArg Subtype.val read
    have same := equal i wire
    rw [← wire, A.cutInteriorByNames_sharedColour internal names outside first i,
      A.cutInteriorByNames_sharedColour internal names outside second i, same]
  · by_cases left : A.side w = false
    · let lane : A.TypedWire false := ⟨w,left⟩
      change A.sharedColour (fuse (outside,f)) lane.val = A.sharedColour (fuse (outside,s)) lane.val
      rw [A.sharedColour_left _ lane, A.sharedColour_left _ lane]
      change Sum.inl (if h : w ∈ internal then f.1 ⟨lane,h⟩ else outside.1 ⟨lane,h⟩) =
        Sum.inl (if h : w ∈ internal then s.1 ⟨lane,h⟩ else outside.1 ⟨lane,h⟩)
      simp only [dite_eq_right inRegion]
    · let lane : A.TypedWire true := ⟨w,Bool.eq_true_of_ne_false left⟩
      change A.sharedColour (fuse (outside,f)) lane.val = A.sharedColour (fuse (outside,s)) lane.val
      rw [A.sharedColour_right _ lane, A.sharedColour_right _ lane]
      change Sum.inr (if h : w ∈ internal then f.2 ⟨lane,h⟩ else outside.2 ⟨lane,h⟩) =
        Sum.inr (if h : w ∈ internal then s.2 ⟨lane,h⟩ else outside.2 ⟨lane,h⟩)
      simp only [dite_eq_right inRegion]

variable [Fintype Wire] [Fintype I]

/-- Contract the same marked pieces over their exact internal
lane indices while holding every exterior label fixed. -/
theorem cutInsideTensor_byNames (region : Finset C) (outside : A.CutExterior internal) :
    A.cutInsideTensor internal region outside =
      ∑ pins : I → Fin q, ∏ c ∈ region, entranceLocalTensor A
        ((A.cutColourChart internal).symm (outside,A.cutInteriorByNames internal names pins)) c := by
  unfold cutInsideTensor
  exact ((A.cutInteriorByNames internal names).sum_comp _).symm

end SymPlGH.TwoSorted.NativeSeamGraph
