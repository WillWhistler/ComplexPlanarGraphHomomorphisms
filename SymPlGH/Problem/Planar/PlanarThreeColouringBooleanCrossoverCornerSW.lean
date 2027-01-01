module

public import SymPlGH.Problem.Planar.PlanarThreeColouringBooleanCrossoverCornerSE
public import SymPlGH.Source.Map.MapFacePathCertificate

/-!
# Southwest physical corner and complete four-corner exterior

The final wheel triangle joins the south dark and west light frames.
All four primary Boolean ports and one spare ordered gray/black pair
per sector remain on the 24-dart exterior face.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

set_option maxRecDepth 8192

/-- The first join of the southwest corner cell. -/
def booleanCrossSWFirst : MapCode :=
  (booleanCrossSECode.disjointSum booleanCrossCornerCode).joinVertexCorners
    (finSumFinEquiv (Sum.inl (⟨492, by decide⟩ : Fin 708)))
    (finSumFinEquiv (Sum.inr (⟨3, by decide⟩ : Fin 28)))

/-- The first join of this corner is plane. -/
theorem booleanCrossSWFirst_isPlane : booleanCrossSWFirst.IsPlane := by
  exact booleanCrossSECode.disjointSum_joinVertexCorners_isPlane
    booleanCrossCornerCode booleanCrossSECode_isPlane
      booleanCrossCornerCode_isPlane
        ⟨492, by decide⟩ ⟨3, by decide⟩

/-- The second join of the southwest corner cell. -/
def booleanCrossSWSecond : MapCode :=
  booleanCrossSWFirst.joinVertexCorners
    ⟨497, by decide⟩ ⟨732, by decide⟩

private def booleanCrossSWFirstPath : Fin 36 → Fin 736 := ![
  588, 579, 6, 120, 127, 75, 72, 79, 21, 18,
  37, 649, 626, 628, 173, 170, 189, 656, 658, 660,
  325, 322, 341, 705, 682, 684, 477, 474, 493, 712,
  714, 716, 718, 735, 733, 710]

set_option maxHeartbeats 1300000 in
private theorem booleanCrossSWFirstPath_step (index : Fin 35) :
    booleanCrossSWFirst.faceRotation
      (booleanCrossSWFirstPath index.castSucc) =
        booleanCrossSWFirstPath index.succ := by
  fin_cases index <;> rfl

/-- The two sites of the second join lie at different vertices. -/
theorem booleanCrossSWSecond_sites_separate :
    ¬(booleanCrossSWFirst.rotationPermutation
      booleanCrossSWFirst_isPlane.1).SameCycle
        (⟨497, by decide⟩ : Fin booleanCrossSWFirst.dartCount)
        (⟨732, by decide⟩ : Fin booleanCrossSWFirst.dartCount) := by
  intro hsame
  let darts : Finset (Fin booleanCrossSWFirst.dartCount) :=
      {⟨709, by decide⟩, ⟨732, by decide⟩,
        ⟨710, by decide⟩, ⟨722, by decide⟩}
  have hseparate :
      ¬(booleanCrossSWFirst.rotationPermutation
        booleanCrossSWFirst_isPlane.1).SameCycle
          (⟨732, by decide⟩ : Fin booleanCrossSWFirst.dartCount)
          (⟨497, by decide⟩ : Fin booleanCrossSWFirst.dartCount) := by
    apply booleanCrossSWFirst.not_sameVertex_of_closedFinset
      booleanCrossSWFirst_isPlane.1 _ _ darts
    · decide
    · intro dart hdart
      simp only [darts, Finset.mem_insert, Finset.mem_singleton] at hdart
      rcases hdart with h | h | h | h
      all_goals subst dart; decide
    · decide
  exact hseparate hsame.symm

/-- The second join of this corner is plane. -/
theorem booleanCrossSWSecond_isPlane : booleanCrossSWSecond.IsPlane := by
  apply booleanCrossSWFirst.joinVertexCorners_isPlane
    booleanCrossSWFirst_isPlane ⟨497, by decide⟩ ⟨732, by decide⟩
  · exact booleanCrossSWSecond_sites_separate
  · apply booleanCrossSWFirst.sameFace_of_facePath
      booleanCrossSWFirst_isPlane.1 35 booleanCrossSWFirstPath
        booleanCrossSWFirstPath_step
    · rfl
    · rfl

/-- The third join of the southwest corner cell. -/
def booleanCrossSWThird : MapCode :=
  booleanCrossSWSecond.joinVertexCorners
    ⟨126, by decide⟩ ⟨734, by decide⟩

private def booleanCrossSWSecondPath : Fin 30 → Fin 736 := ![
  75, 72, 79, 21, 18, 37, 649, 626, 628, 173,
  170, 189, 656, 658, 660, 325, 322, 341, 705, 682,
  684, 477, 474, 493, 712, 714, 716, 718, 735, 733]

set_option maxHeartbeats 800000 in
private theorem booleanCrossSWSecondPath_step (index : Fin 29) :
    booleanCrossSWSecond.faceRotation
      (booleanCrossSWSecondPath index.castSucc) =
        booleanCrossSWSecondPath index.succ := by
  fin_cases index <;> rfl

/-- The two sites of the third join lie at different vertices. -/
theorem booleanCrossSWThird_sites_separate :
    ¬(booleanCrossSWSecond.rotationPermutation
      booleanCrossSWSecond_isPlane.1).SameCycle
        (⟨126, by decide⟩ : Fin booleanCrossSWSecond.dartCount)
        (⟨734, by decide⟩ : Fin booleanCrossSWSecond.dartCount) := by
  intro hsame
  let darts : Finset (Fin booleanCrossSWSecond.dartCount) :=
      {⟨733, by decide⟩, ⟨734, by decide⟩}
  have hseparate :
      ¬(booleanCrossSWSecond.rotationPermutation
        booleanCrossSWSecond_isPlane.1).SameCycle
          (⟨734, by decide⟩ : Fin booleanCrossSWSecond.dartCount)
          (⟨126, by decide⟩ : Fin booleanCrossSWSecond.dartCount) := by
    apply booleanCrossSWSecond.not_sameVertex_of_closedFinset
      booleanCrossSWSecond_isPlane.1 _ _ darts
    · decide
    · intro dart hdart
      simp only [darts, Finset.mem_insert, Finset.mem_singleton] at hdart
      rcases hdart with h | h
      all_goals subst dart; decide
    · decide
  exact hseparate hsame.symm

/-- The third join of this corner is plane. -/
theorem booleanCrossSWThird_isPlane : booleanCrossSWThird.IsPlane := by
  apply booleanCrossSWSecond.joinVertexCorners_isPlane
    booleanCrossSWSecond_isPlane ⟨126, by decide⟩ ⟨734, by decide⟩
  · exact booleanCrossSWThird_sites_separate
  · apply booleanCrossSWSecond.sameFace_of_facePath
      booleanCrossSWSecond_isPlane.1 29 booleanCrossSWSecondPath
        booleanCrossSWSecondPath_step
    · rfl
    · rfl

/-- The map with all four corners attached. -/
def booleanCrossFourCornerCode : MapCode :=
  booleanCrossSWThird.joinVertexCorners
    ⟨78, by decide⟩ ⟨717, by decide⟩

private def booleanCrossSWThirdPath : Fin 25 → Fin 736 := ![
  21, 18, 37, 649, 626, 628, 173, 170, 189, 656,
  658, 660, 325, 322, 341, 705, 682, 684, 477, 474,
  493, 712, 714, 716, 718]

set_option maxHeartbeats 600000 in
private theorem booleanCrossSWThirdPath_step (index : Fin 24) :
    booleanCrossSWThird.faceRotation
      (booleanCrossSWThirdPath index.castSucc) =
        booleanCrossSWThirdPath index.succ := by
  fin_cases index <;> rfl

/-- The two sites of the final join lie at different vertices. -/
theorem booleanCrossFourCornerCode_sites_separate :
    ¬(booleanCrossSWThird.rotationPermutation
      booleanCrossSWThird_isPlane.1).SameCycle
        (⟨78, by decide⟩ : Fin booleanCrossSWThird.dartCount)
        (⟨717, by decide⟩ : Fin booleanCrossSWThird.dartCount) := by
  intro hsame
  let darts : Finset (Fin booleanCrossSWThird.dartCount) :=
      {⟨717, by decide⟩, ⟨718, by decide⟩, ⟨730, by decide⟩}
  have hseparate :
      ¬(booleanCrossSWThird.rotationPermutation
        booleanCrossSWThird_isPlane.1).SameCycle
          (⟨717, by decide⟩ : Fin booleanCrossSWThird.dartCount)
          (⟨78, by decide⟩ : Fin booleanCrossSWThird.dartCount) := by
    apply booleanCrossSWThird.not_sameVertex_of_closedFinset
      booleanCrossSWThird_isPlane.1 _ _ darts
    · decide
    · intro dart hdart
      simp only [darts, Finset.mem_insert, Finset.mem_singleton] at hdart
      rcases hdart with h | h | h
      all_goals subst dart; decide
    · decide
  exact hseparate hsame.symm

/-- The four-corner crossover map is plane. -/
theorem booleanCrossFourCornerCode_isPlane :
    booleanCrossFourCornerCode.IsPlane := by
  apply booleanCrossSWThird.joinVertexCorners_isPlane
    booleanCrossSWThird_isPlane ⟨78, by decide⟩ ⟨717, by decide⟩
  · exact booleanCrossFourCornerCode_sites_separate
  · apply booleanCrossSWThird.sameFace_of_facePath
      booleanCrossSWThird_isPlane.1 24 booleanCrossSWThirdPath
        booleanCrossSWThirdPath_step
    · rfl
    · rfl

/-- Exterior order: W, NW spare gray/black, N, NE spare gray/black,
E, SE spare gray/black, S, SW spare gray/black. -/
def booleanCrossFourCornerOuterFaceWalk : Fin 24 → Fin 736 := ![
  18, 37, 649, 626, 628, 173,
  170, 189, 656, 658, 660, 325,
  322, 341, 705, 682, 684, 477,
  474, 493, 712, 714, 716, 21]

end SymPlGH.Problem
