module

public import SymPlGH.Problem.Checkerboard.CheckerboardLastWhiteLeaf
public import SymPlGH.Problem.Projected.ProjectedHostInverseFace
public import SymPlGH.Source.Map.MapOrbitPortListCyclicRow

/-!
# Read the two terminal COPY flags inside the selected projected host

At the last clock the protected black face has a two-dart orbit.
The already selected projected host contains those two original
flags, even if one of them lies inside a paid strip.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted Equiv.Perm

private theorem twoCornerOrbit_inverse {n : ℕ} (turn : Equiv.Perm (Fin n)) (base tip : Fin n)
    (distinct : base ≠ tip) (forward : turn base = tip) (backward : turn tip = base) :
    orbitPortList turn.symm base = [base,tip] := by
  apply orbitPortList_eq_of_cyclicRow turn.symm [base,tip] (by simp) (by simp [distinct])
  intro i
  fin_cases i
  · exact turn.symm_apply_eq.mpr backward.symm
  · exact turn.symm_apply_eq.mpr forward.symm

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev Input_terminalProjectedMarks (R : ResiduePalette P) := FieldedEvenEdgefulInput R
abbrev TerminalProjectedMarks.source (x : Input_terminalProjectedMarks R) := publicBlockFaceMap x.val.val.graph
open TerminalProjectedMarks
abbrev TerminalProjectedMarks.trace (x : Input_terminalProjectedMarks R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- The selected live row containing the original base has
exactly the two distinct terminal labels. Their numbers and
opposite shores are the ones printed by the last folded cut. -/
theorem fieldedEvenCheckerboardTraceProgram_terminalProjectedMarks (x : Input_terminalProjectedMarks R)
    (plane : (source R x).IsPlane) (clock : ℕ) (active : clock < (trace R x).length)
    (C : FieldedCheckerboardCutRead (source R x) plane.1 ((trace R x).get ⟨clock,active⟩))
    (last : clock+1 = (trace R x).length) (start : Fin C.current.dartCount) (tree : ProjectedHostTree)
    (read : ProjectedHostReadsInverseFace (C.current.facePermutation C.plane.1) (Fin.val ∘ C.origin) start tree)
    (selected : originalProjectedHostMark (C.origin C.root).val ∈ (projectedHostCornerOccurrences tree).map Prod.fst) :
    let marks := foldedWhiteStepSlotsProgram.run ((trace R x).get ⟨clock,active⟩)
    marks.1 ≠ marks.2.1 ∧ openedLeafShore marks.2.1 = !openedLeafShore marks.1 ∧
      ((projectedHostCornerOccurrences tree).map Prod.fst).Perm
        [originalProjectedHostMark marks.1,originalProjectedHostMark marks.2.1] := by
  intro marks
  have tag := fieldedEvenCheckerboardTraceProgram_last_is_foldedWhiteLeaf R x plane clock active C last
  obtain ⟨tip,distinct,printed,opposite,_⟩ := fieldedEvenCheckerboardTraceProgram_terminalHostSlots_withShore R x plane
    clock active C last
  change marks = ((C.origin C.root).val,(C.origin tip).val,(C.origin C.root).val,true) at printed
  obtain ⟨M,_,_,_,_,cut,retains | final⟩ :=
    fieldedEvenCheckerboardTraceProgram_foldedWhiteLeafSlots R x plane clock active C tag
  · obtain ⟨_,_,_,_,later,_⟩ := retains
    exact ((Nat.ne_of_lt later) last).elim
  have baseFlag : M.firstMate = C.root := C.forest.contours.injective (Fin.ext
    (congrArg Prod.fst (cut.symm.trans printed)))
  have tipFlag : M.nextDart = tip := C.forest.contours.injective (Fin.ext
    (congrArg (Prod.fst ∘ Prod.snd) (cut.symm.trans printed)))
  let turn := C.current.facePermutation C.plane.1
  have different : C.root ≠ tip := fun eq => distinct (congrArg C.origin eq.symm)
  have next : turn C.root = tip := by
    rw [← baseFlag,← tipFlag]
    exact M.foldedLeaf_hostSteps.1
  have previous : turn tip = C.root := by
    rw [← baseFlag,← tipFlag,← M.foldedLeaf_hostSteps.1]
    exact final.2.1.second_to_first
  have sameOrbit : Equiv.Perm.SameCycle turn.symm start C.root := by
    rw [show (projectedHostCornerOccurrences tree).map Prod.fst = _ from read] at selected
    obtain ⟨seen,live,original⟩ := List.mem_map.mp selected
    have same : seen = C.root := C.forest.contours.injective
      (Fin.ext (originalProjectedHostMark_injective original))
    rw [same] at live
    exact (mem_orbitPortList_iff_sameCycle turn.symm start C.root).mp live
  have cycle := (orbitPortList_isRotated_of_sameCycle turn.symm sameOrbit).perm.map
    (originalProjectedHostMark ∘ Fin.val ∘ C.origin)
  rw [twoCornerOrbit_inverse turn C.root tip different next previous] at cycle
  have shoreBase := openedLeafShore_at_publicDart x.val.val.graph (C.origin C.root)
  have shoreTip := openedLeafShore_at_publicDart x.val.val.graph (C.origin tip)
  rw [printed]
  refine ⟨fun eq => distinct (Fin.ext eq.symm),?_,?_⟩
  · exact shoreTip.trans (opposite.trans (congrArg Bool.not shoreBase.symm))
  · exact (List.Perm.of_eq read).trans cycle

end SymPlGH.Record
