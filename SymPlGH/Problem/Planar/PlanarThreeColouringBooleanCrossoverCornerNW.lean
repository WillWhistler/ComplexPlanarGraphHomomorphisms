module

public import SymPlGH.Problem.Planar.PlanarThreeColouringBooleanCrossoverFiveComponentMap
public import SymPlGH.Problem.Planar.PlanarThreeColouringBooleanCrossoverCornerCell
public import SymPlGH.Source.Map.MapVertexCycleClosedSet
public import SymPlGH.Source.Map.MapFaceCycleIterate

/-!
# First physical corner of the Boolean crossing

The northwest wheel triangle joins the west and north converter frame
vertices. Its two unused rim vertices provide a new ordered gray/black
pair on the resulting outer face.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

set_option maxRecDepth 8192

/-- The first join of the northwest corner cell to the five-component skeleton. -/
def booleanCrossNWFirst : MapCode :=
  (booleanCrossFiveComponentCode.disjointSum booleanCrossCornerCode).joinVertexCorners
      (finSumFinEquiv (Sum.inl (36 : Fin 624)))
      (finSumFinEquiv (Sum.inr (26 : Fin 28)))

/-- The first join of this corner is plane. -/
theorem booleanCrossNWFirst_isPlane : booleanCrossNWFirst.IsPlane := by
  exact booleanCrossFiveComponentCode.disjointSum_joinVertexCorners_isPlane
    booleanCrossCornerCode booleanCrossFiveComponentCode_isPlane
      booleanCrossCornerCode_isPlane
        (36 : Fin 624) (26 : Fin 28)

/-- The second join of the northwest corner cell. -/
def booleanCrossNWSecond : MapCode :=
  booleanCrossNWFirst.joinVertexCorners
    ⟨41, by decide⟩ ⟨633, by decide⟩

/-- The two sites of the second join lie at different vertices. -/
theorem booleanCrossNWSecond_sites_separate :
    ¬(booleanCrossNWFirst.rotationPermutation
      booleanCrossNWFirst_isPlane.1).SameCycle
        (⟨41, by decide⟩ : Fin booleanCrossNWFirst.dartCount)
        (⟨633, by decide⟩ : Fin booleanCrossNWFirst.dartCount) := by
  apply booleanCrossNWFirst.not_sameVertex_of_closedFinset
      booleanCrossNWFirst_isPlane.1 _ _
        ({⟨41, by decide⟩, ⟨132, by decide⟩, ⟨134, by decide⟩,
          ⟨130, by decide⟩, ⟨57, by decide⟩, ⟨63, by decide⟩} :
          Finset (Fin booleanCrossNWFirst.dartCount))
  · decide
  · intro dart hdart
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdart
    rcases hdart with h | h | h | h | h | h
    all_goals subst dart; decide
  · decide

/-- The second join of this corner is plane. -/
theorem booleanCrossNWSecond_isPlane : booleanCrossNWSecond.IsPlane := by
  apply booleanCrossNWFirst.joinVertexCorners_isPlane
    booleanCrossNWFirst_isPlane ⟨41, by decide⟩ ⟨633, by decide⟩
  · exact booleanCrossNWSecond_sites_separate
  · apply booleanCrossNWFirst.sameFace_of_faceRotation_iterate
      booleanCrossNWFirst_isPlane.1 52
    rfl

/-- The third join of the northwest corner cell. -/
def booleanCrossNWThird : MapCode :=
  booleanCrossNWSecond.joinVertexCorners
    ⟨278, by decide⟩ ⟨631, by decide⟩

/-- The two sites of the third join lie at different vertices. -/
theorem booleanCrossNWThird_sites_separate :
    ¬(booleanCrossNWSecond.rotationPermutation
      booleanCrossNWSecond_isPlane.1).SameCycle
        (⟨278, by decide⟩ : Fin booleanCrossNWSecond.dartCount)
        (⟨631, by decide⟩ : Fin booleanCrossNWSecond.dartCount) := by
  intro hsame
  let darts : Finset (Fin booleanCrossNWSecond.dartCount) :=
      {⟨631, by decide⟩, ⟨632, by decide⟩, ⟨644, by decide⟩}
  have hseparate :
      ¬(booleanCrossNWSecond.rotationPermutation
        booleanCrossNWSecond_isPlane.1).SameCycle
          (⟨631, by decide⟩ : Fin booleanCrossNWSecond.dartCount)
          (⟨278, by decide⟩ : Fin booleanCrossNWSecond.dartCount) := by
    apply booleanCrossNWSecond.not_sameVertex_of_closedFinset
      booleanCrossNWSecond_isPlane.1 _ _ darts
    · decide
    · intro dart hdart
      simp only [darts, Finset.mem_insert, Finset.mem_singleton] at hdart
      rcases hdart with h | h | h
      all_goals subst dart; decide
    · decide
  exact hseparate hsame.symm

/-- The third join of this corner is plane. -/
theorem booleanCrossNWThird_isPlane : booleanCrossNWThird.IsPlane := by
  apply booleanCrossNWSecond.joinVertexCorners_isPlane
    booleanCrossNWSecond_isPlane ⟨278, by decide⟩ ⟨631, by decide⟩
  · exact booleanCrossNWThird_sites_separate
  · apply booleanCrossNWSecond.sameFace_of_faceRotation_iterate
      booleanCrossNWSecond_isPlane.1 46
    rfl

/-- The map with the northwest corner attached. -/
def booleanCrossNWCode : MapCode :=
  booleanCrossNWThird.joinVertexCorners
    ⟨230, by decide⟩ ⟨629, by decide⟩

/-- The two sites of the final join lie at different vertices. -/
theorem booleanCrossNWCode_sites_separate :
    ¬(booleanCrossNWThird.rotationPermutation
      booleanCrossNWThird_isPlane.1).SameCycle
        (⟨230, by decide⟩ : Fin booleanCrossNWThird.dartCount)
        (⟨629, by decide⟩ : Fin booleanCrossNWThird.dartCount) := by
  intro hsame
  let darts : Finset (Fin booleanCrossNWThird.dartCount) :=
      {⟨629, by decide⟩, ⟨630, by decide⟩, ⟨642, by decide⟩}
  have hseparate :
      ¬(booleanCrossNWThird.rotationPermutation
        booleanCrossNWThird_isPlane.1).SameCycle
          (⟨629, by decide⟩ : Fin booleanCrossNWThird.dartCount)
          (⟨230, by decide⟩ : Fin booleanCrossNWThird.dartCount) := by
    apply booleanCrossNWThird.not_sameVertex_of_closedFinset
      booleanCrossNWThird_isPlane.1 _ _ darts
    · decide
    · intro dart hdart
      simp only [darts, Finset.mem_insert, Finset.mem_singleton] at hdart
      rcases hdart with h | h | h
      all_goals subst dart; decide
    · decide
  exact hseparate hsame.symm

/-- The north-west crossover corner map is plane. -/
theorem booleanCrossNWCode_isPlane : booleanCrossNWCode.IsPlane := by
  apply booleanCrossNWThird.joinVertexCorners_isPlane
    booleanCrossNWThird_isPlane ⟨230, by decide⟩ ⟨629, by decide⟩
  · exact booleanCrossNWCode_sites_separate
  · apply booleanCrossNWThird.sameFace_of_faceRotation_iterate
      booleanCrossNWThird_isPlane.1 42
    rfl

end SymPlGH.Problem
