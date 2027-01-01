module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityJoinedContourTransport

/-!
# Generic successor on a two-contraction joined row

The two physical nonloop contractions merge three cyclic contours.
This module proves the successor law for their joined row under any
carrier equivalence and any literal printed word equal to that row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source.Permutation

/-- Two head contractions act as the cyclic successor of the joined
tail word after an exact carrier renaming. Empty and singleton tails
are included. -/
theorem rightEquality_twoContourContractions_joinedStep
    {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]
    (a b c d : A) (left right : List A) (other : List (List A))
    (hab : a ≠ b) (hcd : c ≠ d)
    (hc : c ≠ a ∧ c ≠ b) (hd : d ≠ a ∧ d ≠ b)
    (hnodup : ((a :: left) :: (b :: [c]) :: (d :: right) :: other).flatten.Nodup)
    (E : B ≃ PairSurvivor (⟨c, hc⟩ : PairSurvivor a b)
      (⟨d, hd⟩ : PairSurvivor a b))
    (printed : List B)
    (hword :
      ((left.filterMap (rightEqualityContourSurvivorOption a b) ++
        right.filterMap (rightEqualityContourSurvivorOption a b)).filterMap
          (rightEqualityContourSurvivorOption
            (⟨c, hc⟩ : PairSurvivor a b)
            (⟨d, hd⟩ : PairSurvivor a b))) =
        printed.map E) :
    ∀ x ∈ printed,
      transportPerm E.symm
        (contractNonloopRotation
          (contractNonloopRotation
            (contourRowsRotation
              ((a :: left) :: (b :: [c]) :: (d :: right) :: other))
            a b hab)
          (⟨c, hc⟩ : PairSurvivor a b)
          (⟨d, hd⟩ : PairSurvivor a b)
          (fun heq => hcd (congrArg Subtype.val heq))) x =
        printed.formPerm x := by
  let c' : PairSurvivor a b := ⟨c, hc⟩
  let d' : PairSurvivor a b := ⟨d, hd⟩
  let first := rightEqualityContourSurvivorOption a b
  let second := rightEqualityContourSurvivorOption c' d'
  let left' := left.filterMap first
  let right' := right.filterMap first
  let other' := rightEqualityContourSurvivorRows a b other
  let joined := (left' ++ right').filterMap second
  let rows := rightEqualityContourSurvivorRows c' d'
    ((left' ++ right') :: other')
  have hrowsFirst :
      rightEqualityContourSurvivorRows a b
        ((left ++ [c]) :: (d :: right) :: other) =
      (left' ++ [c']) :: (d' :: right') :: other' := by
    have hcSome : first c = some c' := by
      simp [first, rightEqualityContourSurvivorOption, hc, c']
    have hdSome : first d = some d' := by
      simp [first, rightEqualityContourSurvivorOption, hd, d']
    change ((left ++ [c]).filterMap first) ::
      ((d :: right).filterMap first) :: other' =
        (left' ++ [c']) :: (d' :: right') :: other'
    simp only [List.filterMap_append, List.filterMap_cons,
      List.filterMap_nil, hcSome, hdSome]
    rfl
  have hnFirst := rightEquality_contractContourHeads_survivorRows_nodup
    a b left [c] ((d :: right) :: other) hnodup
  rw [hrowsFirst] at hnFirst
  have hperm : (left' ++ [c']).Perm (c' :: left') := by
    simpa only [List.singleton_append] using
      (List.perm_append_comm : (left' ++ [c']).Perm ([c'] ++ left'))
  have hnOrient : ((c' :: left') :: (d' :: right') :: other').flatten.Nodup := by
    have hp := hperm.append
      (List.Perm.refl (((d' :: right') :: other').flatten))
    exact hp.nodup_iff.mp hnFirst
  have hnRows : rows.flatten.Nodup :=
    rightEquality_contractContourHeads_survivorRows_nodup
      c' d' left' right' other' hnOrient
  have hjoined : joined ∈ rows := List.mem_cons_self
  have hword' : joined = printed.map E := by
    simpa only [joined, left', right', first, second,
      List.filterMap_append] using hword
  rw [rightEquality_twoContourContractions
    a b c d left right other hab hcd hc hd hnodup]
  intro x hx
  exact rightEquality_joinedContour_transport_step
    rows joined hnRows hjoined E printed hword' x hx

/-- The same joined-row law for any rotation already identified with
the three headed input contours. Keeping that equality as an argument
avoids expanding a concrete source rotation during transport. -/
theorem rightEquality_twoContourContractions_joinedStep_of_rotation
    {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]
    (rotation : Equiv.Perm A)
    (a b c d : A) (left right : List A) (other : List (List A))
    (hrot : rotation = contourRowsRotation
      ((a :: left) :: (b :: [c]) :: (d :: right) :: other))
    (hab : a ≠ b) (hcd : c ≠ d)
    (hc : c ≠ a ∧ c ≠ b) (hd : d ≠ a ∧ d ≠ b)
    (hnodup : ((a :: left) :: (b :: [c]) :: (d :: right) :: other).flatten.Nodup)
    (E : B ≃ PairSurvivor (⟨c, hc⟩ : PairSurvivor a b)
      (⟨d, hd⟩ : PairSurvivor a b))
    (printed : List B)
    (hword :
      ((left.filterMap (rightEqualityContourSurvivorOption a b) ++
        right.filterMap (rightEqualityContourSurvivorOption a b)).filterMap
          (rightEqualityContourSurvivorOption
            (⟨c, hc⟩ : PairSurvivor a b)
            (⟨d, hd⟩ : PairSurvivor a b))) =
        printed.map E) :
    ∀ x ∈ printed,
      transportPerm E.symm
        (contractNonloopRotation
          (contractNonloopRotation rotation a b hab)
          (⟨c, hc⟩ : PairSurvivor a b)
          (⟨d, hd⟩ : PairSurvivor a b)
          (fun heq => hcd (congrArg Subtype.val heq))) x =
        printed.formPerm x := by
  subst rotation
  exact rightEquality_twoContourContractions_joinedStep
    a b c d left right other hab hcd hc hd hnodup E printed hword

/-- The terminal heads may be supplied as already named physical
survivors. Their underlying old darts determine the same contraction,
while their literal types avoid any source-level carrier coercion. -/
theorem rightEquality_twoContourContractions_joinedStep_named
    {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]
    (rotation : Equiv.Perm A)
    (a b c d : A) (left right : List A) (other : List (List A))
    (hrot : rotation = contourRowsRotation
      ((a :: left) :: (b :: [c]) :: (d :: right) :: other))
    (hab : a ≠ b) (hcd : c ≠ d)
    (hc : c ≠ a ∧ c ≠ b) (hd : d ≠ a ∧ d ≠ b)
    (hnodup : ((a :: left) :: (b :: [c]) :: (d :: right) :: other).flatten.Nodup)
    (c' d' : PairSurvivor a b)
    (hc' : c'.val = c) (hd' : d'.val = d)
    (hcd' : c' ≠ d')
    (E : B ≃ PairSurvivor c' d')
    (printed : List B)
    (hword :
      ((left.filterMap (rightEqualityContourSurvivorOption a b) ++
        right.filterMap (rightEqualityContourSurvivorOption a b)).filterMap
          (rightEqualityContourSurvivorOption c' d')) =
        printed.map E) :
    ∀ x ∈ printed,
      transportPerm E.symm
        (contractNonloopRotation
          (contractNonloopRotation rotation a b hab)
          c' d' hcd') x = printed.formPerm x := by
  have hceq : c' = (⟨c, hc⟩ : PairSurvivor a b) :=
    Subtype.ext hc'
  have hdeq : d' = (⟨d, hd⟩ : PairSurvivor a b) :=
    Subtype.ext hd'
  subst c'
  subst d'
  exact rightEquality_twoContourContractions_joinedStep_of_rotation
    rotation a b c d left right other hrot hab hcd hc hd hnodup
    E printed hword

end SymPlGH.Bridge
