module

public import SymPlGH.Source.Permutation.PermutationContourConsecutiveSplit
public import SymPlGH.Source.Map.MapVertexCornerSplitPlanarity

/-!
# Planarity of a consecutive contour-row split

The abstract combinatorial map theorem applies to any complete
disjoint contour-row presentation of its vertex rotation. The split
changes no dart or pairing. Its two new rows are consecutive blocks
of one old cycle, and the same-cycle corner-join theorem
therefore preserves componentwise planarity.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open SymPlGH.Source.Permutation
open Equiv Equiv.Perm

/-- A consecutive split of one nonempty contour cycle preserves
componentwise planarity, with all other contour rows unchanged. -/
theorem contourConsecutiveSplit_isPlanar
    (code : MapCode) (hplane : code.IsPlanar)
    (before after : List (List (Fin code.dartCount)))
    (a b : Fin code.dartCount)
    (first second : List (Fin code.dartCount))
    (hnodup : (before ++ (a :: first ++ b :: second) :: after).flatten.Nodup)
    (hfull : ∀ dart : Fin code.dartCount,
      dart ∈ (before ++ (a :: first ++ b :: second) :: after).flatten)
    (hrotation : code.rotationPermutation hplane.1 =
      contourRowsRotation
        (before ++ (a :: first ++ b :: second) :: after)) :
    ({ code with rotation := (contourRowsRotation
        (before ++ (a :: first) :: (b :: second) :: after)) } : MapCode).IsPlanar := by
  let oldRows := before ++ (a :: first ++ b :: second) :: after
  let newRows := before ++ (a :: first) :: (b :: second) :: after
  let rot := code.rotationPermutation hplane.1
  have hrow : (a :: first ++ b :: second).Nodup :=
    (List.nodup_flatten.mp hnodup).1 _ (by simp)
  have hsplitNodup :
      (before.flatten ++ ((a :: first ++ b :: second) ++ after.flatten)).Nodup := by
    simpa [List.flatten_append, List.flatten_cons] using hnodup
  have hdisj := List.disjoint_of_nodup_append hsplitNodup
  have ha : a ∉ before.flatten := by
    intro hm
    exact hdisj hm (by simp)
  have hb : b ∉ before.flatten := by
    intro hm
    exact hdisj hm (by simp)
  have hsame : rot.SameCycle a b := by
    change (code.rotationPermutation hplane.1).SameCycle a b
    rw [hrotation]
    exact (contourRowsRotation_sameCycle_iff hnodup hfull).2
      ⟨a :: first ++ b :: second, by simp, by simp, by simp⟩
  let preA := rot.symm a
  let preB := rot.symm b
  have hsamePre : rot.SameCycle preA preB := by
    exact ((Equiv.Perm.sameCycle_symm_apply_left).2
      ((Equiv.Perm.sameCycle_symm_apply_right).2 hsame))
  have hcut : contourRowsRotation newRows =
      swap a b * contourRowsRotation oldRows :=
    contourRowsRotation_consecutiveSplit before after a b first second
      hrow ha hb
  have hjoin :
      ({ code with rotation := (contourRowsRotation newRows) } : MapCode) =
      code.joinVertexCorners preA preB := by
    cases code with
    | mk dartCount oldRotation pairing =>
        dsimp [MapCode.joinVertexCorners]
        congr 1
        funext dart
        have hpreA : rot preA = a := rot.apply_symm_apply a
        have hpreB : rot preB = b := rot.apply_symm_apply b
        change (contourRowsRotation newRows) dart =
          swap (rot preA) (rot preB) (rot dart)
        rw [hpreA, hpreB, hcut, ← hrotation]
        rfl
  rw [hjoin]
  exact code.joinVertexCorners_isPlanar_of_sameVertexDarts
    hplane preA preB hsamePre

end SymPlGH.Source.MapCode
