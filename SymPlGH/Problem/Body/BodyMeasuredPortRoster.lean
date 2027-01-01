module

public import SymPlGH.Problem.CayleyRecut
public import SymPlGH.Problem.Body.BodyOriginalExteriorLeads
public import Mathlib.Data.Finset.Sort

/-!
# Number the literal named boundary points

Different directed old occurrences have different cut points.
Reading a finite named roster at its actual Cayley heights gives
a strictly ordered word with exactly the same labels.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set Kasteleyn unitInterval

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {U : V → Set Plane}
variable (C : ∀ v, ExactDrawingVertexDisk D v (U v))

/-- Distinct darts have distinct cut points. -/
theorem originalDartCutPoint_injective : Function.Injective (originalDartCutPoint C) := by
  let time (a : Dart E) : I := if a.2 then edgeCoreSourceTime C a.1 else edgeCoreTargetTime C a.1
  have within (a : Dart E) : Inside (time a) := by
    apply inside_edgeCoreTime C (e := a.1)
    rcases a with ⟨e,⟨⟩ | ⟨⟩⟩
    · exact ⟨(edgeCoreTime_lt C e).le,le_rfl⟩
    · exact ⟨le_rfl,(edgeCoreTime_lt C e).le⟩
  have cutRead (a : Dart E) : originalDartCutPoint C a = D.curve a.1 (time a) := by
    rcases a with ⟨e,⟨⟩ | ⟨⟩⟩ <;> rfl
  rintro ⟨e,s⟩ ⟨f,t⟩ equal
  obtain ⟨same,atTime⟩ := D.interior_injective e f _ _ (within (e,s)) (within (f,t))
    ((cutRead _).symm.trans (equal.trans (cutRead _)))
  subst f
  congr 1
  cases s <;> cases t
  · rfl
  · exact ((edgeCoreTime_lt C e).ne atTime.symm).elim
  · exact ((edgeCoreTime_lt C e).ne atTime).elim
  · rfl

end PlanarHom.MultiGraph.PlaneDrawing

namespace PlanarHom.CirclePoleChart

open MultiGraph Set

/-- A finite set of names with distinct heights can be listed in strictly increasing height. -/
theorem exists_strict_heightWord {J : Type*} [DecidableEq J] (names : Finset J) (height : J → ℝ)
    (distinct : Set.InjOn height (names : Set J)) :
    ∃ word : List J, word.Nodup ∧ word.Pairwise (fun a b => height a < height b) ∧
      ∀ j, j ∈ word ↔ j ∈ names := by
  let f (p : names) := height p.val
  have fInj : Function.Injective f := fun a b h => Subtype.ext (distinct a.property b.property h)
  let _ : LinearOrder names := LinearOrder.lift' f fInj
  let row : List names := Finset.univ.sort
  have nodup : row.Nodup := Finset.sort_nodup Finset.univ (· ≤ ·)
  have weak : row.Pairwise (fun a b : names => a ≤ b) := Finset.pairwise_sort Finset.univ (· ≤ ·)
  have strict : row.Pairwise (fun a b : names => f a < f b) := by
    rw [List.pairwise_iff_getElem] at weak ⊢
    intro i j hi hj around
    exact lt_of_le_of_ne (weak _ _ hi hj around) (fun h =>
      around.ne (nodup.getElem_inj_iff.mp (fInj h)))
  refine ⟨row.map Subtype.val,nodup.map Subtype.val_injective,?_,?_⟩
  · rw [List.pairwise_map]
    exact strict
  · intro j
    refine ⟨?_,?_⟩
    · rintro h
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
      exact p.property
    · intro live
      exact List.mem_map.mpr ⟨⟨j,live⟩,by simp [row],rfl⟩

end PlanarHom.CirclePoleChart
