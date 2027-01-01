module

public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoSplice

/-!
# A shared root dart after the degree-two splice

A surviving root retains its address. If it is one of the two
removed mates, the successor on the other opposite star is on the
same old face and the same merged new vertex. This gives a single
numbered dart for the protected vertex and outside face.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem.DegreeTwoCut

open Equiv Equiv.Perm Permutation

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {S : PermutationSystem D} (M : S.DegreeTwoCut)

def firstStarExit : M.Survivor :=
  ⟨M.afterOne.left M.remainingCentre,
    fun equal => M.second_separate (by
      rw [← equal]
      exact TwoDartCycle.sameCycle_next.symm),
    M.remainingCentre_moved⟩

def secondStarExit : M.Survivor :=
  ⟨M.afterOne.left M.remainingMate,M.second_moved,
    fun equal => M.second_separate (by
      rw [← equal]
      exact TwoDartCycle.sameCycle_next)⟩

private theorem firstStarExit_origin : M.origin M.firstStarExit = S.left M.firstMate :=
  M.first_remainingCentre_step

private theorem secondStarExit_origin : M.origin M.secondStarExit = S.left M.secondMate :=
  M.first_remainingMate_step

private theorem exits_joined : M.after.left.SameCycle M.firstStarExit M.secondStarExit := by
  apply (M.afterOne.contractNonloopEdge_sameCycle_iff_normalisedOldOrbit M.remainingMate M.remainingCentre
    M.remainingMate_ne_centre M.second_separate M.firstStarExit M.secondStarExit).mpr
  change normaliseMergedOrbit M.afterOne.left (M.afterOne.left M.remainingMate)
      (M.afterOne.left M.remainingCentre) ⟦M.afterOne.left M.remainingCentre⟧ =
    normaliseMergedOrbit M.afterOne.left (M.afterOne.left M.remainingMate)
      (M.afterOne.left M.remainingCentre) ⟦M.afterOne.left M.remainingMate⟧
  have separate : ¬M.afterOne.left.SameCycle
      (M.afterOne.left M.remainingMate) (M.afterOne.left M.remainingCentre) :=
    fun same => M.second_separate (sameCycle_apply_left.mp (sameCycle_apply_right.mp same))
  rw [normaliseMergedOrbit_second, normaliseMergedOrbit_first _ _ _ separate]

omit [DecidableEq D] in
theorem root_survives (first : M.root ≠ M.firstMate) (second : M.root ≠ M.secondMate) :
    M.root ∉ M.erased := by
  have away : M.root ≠ M.dart ∧ M.root ≠ M.nextDart :=
    not_or.mp ((not_congr M.eligible.1.sameCycle_iff).mp M.eligible.2.1)
  simp [erased,away.1,away.2,first,second]

/-- The root of the contracted map, with its surviving original flag. -/
def afterRoot : M.Survivor :=
  if first : M.root = M.firstMate then M.secondStarExit
  else if second : M.root = M.secondMate then M.firstStarExit
  else M.survivorEquiv.symm ⟨M.root,M.root_survives first second⟩

/-- The exact same two-gap replacement is used for rotation targets
and for the root address. -/
theorem afterRoot_origin : M.origin M.afterRoot = M.spliceTarget M.root := by
  by_cases first : M.root = M.firstMate
  · rw [afterRoot,dite_eq_left first,spliceTarget,ite_eq_left first,M.secondStarExit_origin]
  · by_cases second : M.root = M.secondMate
    · rw [afterRoot,dite_eq_right first,dite_eq_left second,spliceTarget,ite_eq_right first,ite_eq_left second,M.firstStarExit_origin]
    · rw [afterRoot,dite_eq_right first,dite_eq_right second,spliceTarget,ite_eq_right first,ite_eq_right second]
      exact M.origin_survivorEquiv_symm _

/-- The printed root lies on the original outside face. -/
theorem afterRoot_oldFace : (S.left * S.right).SameCycle M.root (M.origin M.afterRoot) := by
  rw [M.afterRoot_origin,spliceTarget]
  by_cases first : M.root = M.firstMate
  · rw [ite_eq_left first,first]
    have step : (S.left * S.right) M.firstMate = M.nextDart := by
      rw [Equiv.Perm.mul_apply,M.first_paired]
    have same := TwoDartCycle.sameCycle_next (p := S.left * S.right) (d := M.firstMate)
    rw [step] at same
    exact same.trans (TwoDartCycle.sameCycle_next (p := S.left * S.right) (d := M.nextDart))
  · rw [ite_eq_right first]
    by_cases second : M.root = M.secondMate
    · rw [ite_eq_left second,second]
      have step : (S.left * S.right) M.secondMate = M.dart := by
        rw [Equiv.Perm.mul_apply,show S.right M.secondMate = M.nextDart from M.colouring.pairInvolutive M.nextDart,
          M.eligible.1.second_to_first]
      have same := TwoDartCycle.sameCycle_next (p := S.left * S.right) (d := M.secondMate)
      rw [step] at same
      exact same.trans (TwoDartCycle.sameCycle_next (p := S.left * S.right) (d := M.dart))
    · rw [ite_eq_right second]

/-- The new root vertex is the contraction image of the old one.
The witness is a retained dart literally in the old root vertex. -/
theorem afterRoot_oldVertex : ∃ dart : M.Survivor,
    S.left.SameCycle M.root (M.origin dart) ∧ M.after.left.SameCycle dart M.afterRoot := by
  by_cases first : M.root = M.firstMate
  · refine ⟨M.firstStarExit,?_,?_⟩
    · rw [first,M.firstStarExit_origin]
      exact TwoDartCycle.sameCycle_next
    · rw [afterRoot,dite_eq_left first]
      exact M.exits_joined
  · by_cases second : M.root = M.secondMate
    · refine ⟨M.secondStarExit,?_,?_⟩
      · rw [second,M.secondStarExit_origin]
        exact TwoDartCycle.sameCycle_next
      · rw [afterRoot,dite_eq_right first,dite_eq_left second]
        exact M.exits_joined.symm
    · refine ⟨M.afterRoot,?_,SameCycle.refl _ _⟩
      rw [M.afterRoot_origin,spliceTarget,ite_eq_right first,ite_eq_right second]

end SymPlGH.Source.PermutationSystem.DegreeTwoCut
