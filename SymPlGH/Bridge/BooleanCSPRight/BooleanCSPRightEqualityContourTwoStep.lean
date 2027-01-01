module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityContourHeadContraction

/-!
# Two-edge EQ₂ contour path

The first selected edge joins the first variable contour to the
binary equality contour. Its remaining equality dart is the head of
the next contraction after a cyclic cut. This file records that exact
intermediate rotation and row order, including singleton variables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source.Permutation

variable {A : Type} [Fintype A] [DecidableEq A]

/-- After contracting the first edge of a length-two equality row,
the remaining equality dart can be chosen as the head of the joined
row. The other selected edge still heads the second variable row. -/
theorem rightEquality_firstContourContraction_oriented
    (a b c d : A) (left right : List A) (other : List (List A))
    (hab : a ≠ b)
    (hc : c ≠ a ∧ c ≠ b)
    (hd : d ≠ a ∧ d ≠ b)
    (hnodup : ((a :: left) :: (b :: [c]) :: (d :: right) :: other).flatten.Nodup) :
    let c' : PairSurvivor a b := ⟨c, hc⟩
    let d' : PairSurvivor a b := ⟨d, hd⟩
    let left' := left.filterMap (rightEqualityContourSurvivorOption a b)
    let right' := right.filterMap (rightEqualityContourSurvivorOption a b)
    let other' := rightEqualityContourSurvivorRows a b other
    contractNonloopRotation
        (contourRowsRotation
          ((a :: left) :: (b :: [c]) :: (d :: right) :: other))
        a b hab =
      contourRowsRotation ((c' :: left') :: (d' :: right') :: other') := by
  dsimp only
  let c' : PairSurvivor a b := ⟨c, hc⟩
  let d' : PairSurvivor a b := ⟨d, hd⟩
  let left' := left.filterMap (rightEqualityContourSurvivorOption a b)
  let right' := right.filterMap (rightEqualityContourSurvivorOption a b)
  let other' := rightEqualityContourSurvivorRows a b other
  have hrows :
      rightEqualityContourSurvivorRows a b
          ((left ++ [c]) :: (d :: right) :: other) =
        (left' ++ [c']) :: (d' :: right') :: other' := by
    simp [rightEqualityContourSurvivorRows, left', right', other',
      c', d', rightEqualityContourSurvivorOption, hc, hd,
      List.filterMap_append]
  have hn := rightEquality_contractContourHeads_survivorRows_nodup
    a b left [c] ((d :: right) :: other) hnodup
  rw [hrows] at hn
  have hfirstN : (left' ++ [c']).Nodup :=
    (List.nodup_flatten.mp hn).1 _ List.mem_cons_self
  have hrot : (left' ++ [c']).formPerm = (c' :: left').formPerm := by
    apply List.formPerm_eq_of_isRotated hfirstN
    simpa only [List.singleton_append] using
      (List.isRotated_append : (left' ++ [c']) ~r ([c'] ++ left'))
  rw [rightEquality_contractContourHeads_eq_survivorRows
    a b left [c] ((d :: right) :: other) hab hnodup,
    hrows]
  simp only [contourRowsRotation_cons, hrot]
  rfl

/-- Two consecutive nonloop contractions through a binary equality
row have exactly one joined variable contour. The statement retains
the nested physical survivor carrier, so it can be transported to
the printed two-edge-deletion IDs without any intermediate choice. -/
theorem rightEquality_twoContourContractions
    (a b c d : A) (left right : List A) (other : List (List A))
    (hab : a ≠ b) (hcd : c ≠ d)
    (hc : c ≠ a ∧ c ≠ b)
    (hd : d ≠ a ∧ d ≠ b)
    (hnodup : ((a :: left) :: (b :: [c]) :: (d :: right) :: other).flatten.Nodup) :
    let c' : PairSurvivor a b := ⟨c, hc⟩
    let d' : PairSurvivor a b := ⟨d, hd⟩
    let left' := left.filterMap (rightEqualityContourSurvivorOption a b)
    let right' := right.filterMap (rightEqualityContourSurvivorOption a b)
    let other' := rightEqualityContourSurvivorRows a b other
    let hcd' : c' ≠ d' := fun heq => hcd (congrArg Subtype.val heq)
    contractNonloopRotation
        (contractNonloopRotation
          (contourRowsRotation
            ((a :: left) :: (b :: [c]) :: (d :: right) :: other))
          a b hab)
        c' d' hcd' =
      contourRowsRotation
        (rightEqualityContourSurvivorRows c' d'
          ((left' ++ right') :: other')) := by
  dsimp only
  let c' : PairSurvivor a b := ⟨c, hc⟩
  let d' : PairSurvivor a b := ⟨d, hd⟩
  let left' := left.filterMap (rightEqualityContourSurvivorOption a b)
  let right' := right.filterMap (rightEqualityContourSurvivorOption a b)
  let other' := rightEqualityContourSurvivorRows a b other
  have hrows :
      rightEqualityContourSurvivorRows a b
          ((left ++ [c]) :: (d :: right) :: other) =
        (left' ++ [c']) :: (d' :: right') :: other' := by
    simp [rightEqualityContourSurvivorRows, left', right', other',
      c', d', rightEqualityContourSurvivorOption, hc, hd,
      List.filterMap_append]
  have hn := rightEquality_contractContourHeads_survivorRows_nodup
    a b left [c] ((d :: right) :: other) hnodup
  rw [hrows] at hn
  have hperm : (left' ++ [c']).Perm (c' :: left') := by
    simpa only [List.singleton_append] using
      (List.perm_append_comm : (left' ++ [c']).Perm ([c'] ++ left'))
  have hnOrient : ((c' :: left') :: (d' :: right') :: other').flatten.Nodup := by
    have hp := hperm.append
      (List.Perm.refl (((d' :: right') :: other').flatten))
    exact hp.nodup_iff.mp hn
  have hcd' : c' ≠ d' := fun heq => hcd (congrArg Subtype.val heq)
  rw [rightEquality_firstContourContraction_oriented
    a b c d left right other hab hc hd hnodup]
  exact rightEquality_contractContourHeads_eq_survivorRows
    c' d' left' right' other' hcd' hnOrient

end SymPlGH.Bridge
