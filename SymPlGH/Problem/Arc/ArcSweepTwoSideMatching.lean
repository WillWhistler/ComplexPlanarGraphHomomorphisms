module

public import SymPlGH.Problem.ProperArcFamilyIsotopy

/-!
# Match the local cut in the two halves of a wire window

Independent proper subarcs on the two sides of the marked
wire can be moved together. Every point off the two half-disk
interiors, including the marked wire and the outer rim,
is fixed during the motion.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- Matching the proper arc families of two disjoint open halves
compares the actual old cut with its local model while fixing
the intervening wire and every exterior point. -/
theorem exists_relativeDiskIsotopy_matchingTwoSideArcs {A : Type*} [Finite A]
    (H : Bool → Plane ≃ₜ Plane) (side : A → Bool)
    (disjoint : Disjoint (interior (homeomorphicClosedDisk (H false)))
      (interior (homeomorphicClosedDisk (H true))))
    (p q : A → Plane) (old new : ∀ i, Path (p i) (q i))
    (oldSimple : ∀ i, Function.Injective (old i)) (newSimple : ∀ i, Function.Injective (new i))
    (pOn : ∀ i, p i ∈ frontier (homeomorphicClosedDisk (H (side i))))
    (qOn : ∀ i, q i ∈ frontier (homeomorphicClosedDisk (H (side i))))
    (oldProper : ∀ i (t : I), Inside t → old i t ∈ interior (homeomorphicClosedDisk (H (side i))))
    (newProper : ∀ i (t : I), Inside t → new i t ∈ interior (homeomorphicClosedDisk (H (side i))))
    (oldApart : ∀ i j, side i = side j → i ≠ j → Disjoint (range (old i)) (range (old j)))
    (newApart : ∀ i j, side i = side j → i ≠ j → Disjoint (range (new i)) (range (new j))) :
    ∃ move : I → (Plane ≃ₜ Plane),
      move 0 = Homeomorph.refl Plane ∧
      (∀ i (t : I), move 1 (old i t) = new i t) ∧
      (∀ t, EqOn (move t) id ((interior (homeomorphicClosedDisk (H false))) ∪
        interior (homeomorphicClosedDisk (H true)))ᶜ) ∧
      Continuous (fun p : I × Plane => move p.1 p.2) ∧
      Continuous (fun p : I × Plane => (move p.1).symm p.2) := by
  let Group (b : Bool) := {i : A // side i = b}
  have each (b : Bool) : ∃ move : I → (Plane ≃ₜ Plane),
      move 0 = Homeomorph.refl Plane ∧
      (∀ i : Group b, ∀ t : I, move 1 (old i.val t) = new i.val t) ∧
      (∀ t, EqOn (move t) id (interior (homeomorphicClosedDisk (H b)))ᶜ) ∧
      Continuous (fun p : I × Plane => move p.1 p.2) ∧
      Continuous (fun p : I × Plane => (move p.1).symm p.2) := by
    have : Finite (Group b) := Finite.of_injective (fun i : Group b => i.val) (fun _ _ h => Subtype.ext h)
    exact exists_relativeDiskIsotopy_matchingProperArcFamily (H b)
      (fun i : Group b => p i.val) (fun i : Group b => q i.val)
      (fun i : Group b => old i.val) (fun i : Group b => new i.val)
      (fun i => oldSimple i.val) (fun i => newSimple i.val)
      (fun i => by simpa only [i.prop] using pOn i.val)
      (fun i => by simpa only [i.prop] using qOn i.val)
      (fun i t h => by simpa only [i.prop] using oldProper i.val t h)
      (fun i t h => by simpa only [i.prop] using newProper i.val t h)
      (fun i j neq => oldApart i.val j.val (i.prop.trans j.prop.symm) (fun same => neq (Subtype.ext same)))
      (fun i j neq => newApart i.val j.val (i.prop.trans j.prop.symm) (fun same => neq (Subtype.ext same)))
  obtain ⟨L,startL,readL,fixedL,moveL,undoL⟩ := each false
  obtain ⟨R,startR,readR,fixedR,moveR,undoR⟩ := each true
  have leftClosed : homeomorphicClosedDisk (H false) ⊆ (interior (homeomorphicClosedDisk (H true)))ᶜ := by
    rw [← homeomorphicClosedDisk_closure_interior]
    exact closure_minimal (fun _ hl hr => Set.disjoint_left.mp disjoint hl hr) isOpen_interior.isClosed_compl
  have rightClosed : homeomorphicClosedDisk (H true) ⊆ (interior (homeomorphicClosedDisk (H false)))ᶜ := by
    rw [← homeomorphicClosedDisk_closure_interior]
    exact closure_minimal (fun _ hr hl => Set.disjoint_left.mp disjoint hl hr) isOpen_interior.isClosed_compl
  let move (t : I) := (L t).trans (R t)
  refine ⟨move,?_,?_,?_,?_,?_⟩
  · change (L 0).trans (R 0) = _
    rw [startL,startR]
    rfl
  · intro i t
    change R 1 (L 1 (old i t)) = new i t
    cases branch : side i
    · have inL : new i t ∈ homeomorphicClosedDisk (H false) := arcPoint_mem_closedDisk (H false) (new i)
        (by simpa only [branch] using pOn i) (by simpa only [branch] using qOn i)
        (fun s h => by simpa only [branch] using newProper i s h) t
      rw [readL ⟨i,branch⟩ t]
      exact fixedR 1 (leftClosed inL)
    · have inR : old i t ∈ homeomorphicClosedDisk (H true) := arcPoint_mem_closedDisk (H true) (old i)
        (by simpa only [branch] using pOn i) (by simpa only [branch] using qOn i)
        (fun s h => by simpa only [branch] using oldProper i s h) t
      rw [show L 1 (old i t) = old i t from fixedL 1 (rightClosed inR)]
      exact readR ⟨i,branch⟩ t
  · intro t x off
    change R t (L t x) = x
    have left : L t x = x := fixedL t (fun h => off (Or.inl h))
    have right : R t x = x := fixedR t (fun h => off (Or.inr h))
    rw [left,right]
  · exact moveR.comp (continuous_fst.prodMk moveL)
  · exact undoL.comp (continuous_fst.prodMk undoR)

end PlanarHom.MultiGraph
