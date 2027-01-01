module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityContourHeadContraction
public import SymPlGH.Source.Permutation.PermutationMarkedWordErasure

/-!
# The cyclic word at a repeated-variable equality loop

The first incidence contraction leaves the selected right dart at the end
of the joined variable row.  The second, loop, deletion removes that dart
and the second selected variable dart from the same cyclic word.  This
file isolates the exact finite-permutation identity, including adjacent
selected ports and a row with no surviving ports.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source.Permutation

variable {A : Type} [DecidableEq A]

/-- Deleting a marker fixed by an untouched row permutation commutes with
that row permutation. -/
private theorem eraseReturnPoint_mul_of_fixed_self
    (first other : Equiv.Perm A) (marker : A)
    (hfixed : other marker = marker) :
    eraseReturnPoint (first * other) marker =
      eraseReturnPoint first marker * other := by
  unfold eraseReturnPoint
  rw [Equiv.Perm.mul_apply, hfixed, mul_assoc]

/-- Removing the final marker of a duplicate-free cyclic word leaves the
preceding word's cyclic permutation. -/
private theorem eraseReturnPoint_formPerm_snoc_self
    (initial : List A) (last : A)
    (hnodup : (initial ++ [last]).Nodup) :
    eraseReturnPoint (initial ++ [last]).formPerm last =
      initial.formPerm := by
  cases initial with
  | nil => simp [eraseReturnPoint]; rfl
  | cons first rest =>
      simpa only [List.cons_append] using
        eraseReturnPoint_formPerm_last first last rest hnodup

/-- The physical loop erasure deletes the left dart first.  The same
surviving cyclic word is obtained in this actual deletion order. -/
theorem rightEquality_selfLoopRow_twoErasures_leftFirst
    (left : List A) (rightDart leftDart : A)
    (hnodup : (left ++ [rightDart]).Nodup)
    (hselected : leftDart ∈ left) :
    ∃ before after : List A,
      left = before ++ leftDart :: after ∧
      eraseReturnPoint
          (eraseReturnPoint (left ++ [rightDart]).formPerm leftDart)
          rightDart =
        (after ++ before).formPerm := by
  obtain ⟨before, after, hsplit⟩ := List.mem_iff_append.mp hselected
  refine ⟨before, after, hsplit, ?_⟩
  subst left
  have hrot₁ :
      (before ++ leftDart :: after ++ [rightDart]).formPerm =
        (leftDart :: after ++ [rightDart] ++ before).formPerm := by
    apply List.formPerm_eq_of_isRotated hnodup
    simpa only [List.cons_append, List.append_assoc] using
      (List.isRotated_append :
        (before ++ (leftDart :: after ++ [rightDart])) ~r
          ((leftDart :: after ++ [rightDart]) ++ before))
  have hrotN : (leftDart :: after ++ [rightDart] ++ before).Nodup := by
    exact (List.isRotated_append :
      (before ++ (leftDart :: after ++ [rightDart])) ~r
        ((leftDart :: after ++ [rightDart]) ++ before)).nodup_iff.mp
          (by simpa only [List.cons_append, List.append_assoc] using hnodup)
  rw [hrot₁]
  have hEraseFirst :
      eraseReturnPoint
        (leftDart :: after ++ [rightDart] ++ before).formPerm
        leftDart = (after ++ [rightDart] ++ before).formPerm := by
    simpa only [List.cons_append, List.append_assoc] using
      eraseReturnPoint_formPerm_head leftDart
        (after ++ [rightDart] ++ before) hrotN
  rw [hEraseFirst]
  have hrot₂ :
      (after ++ [rightDart] ++ before).formPerm =
        (before ++ after ++ [rightDart]).formPerm := by
    have hN : (after ++ [rightDart] ++ before).Nodup :=
      (List.nodup_cons.mp hrotN).2
    apply List.formPerm_eq_of_isRotated hN
    simpa only [List.append_assoc] using
      (List.isRotated_append :
        ((after ++ [rightDart]) ++ before) ~r
          (before ++ (after ++ [rightDart])))
  rw [hrot₂]
  have hlastN : (before ++ after ++ [rightDart]).Nodup := by
    simpa only [List.append_assoc] using (List.isRotated_append :
      ((after ++ [rightDart]) ++ before) ~r
        (before ++ (after ++ [rightDart]))).nodup_iff.mp
          ((List.nodup_cons.mp hrotN).2)
  rw [eraseReturnPoint_formPerm_snoc_self _ _ hlastN]
  have hleftN : (before ++ after).Nodup :=
    (List.nodup_append.mp hlastN).1
  exact List.formPerm_eq_of_isRotated hleftN List.isRotated_append

/-- The ordered physical loop erasure uses the left selected dart first
and the right selected dart second.  Its full surviving contour rotation
is the old variable contour with both selected darts removed. -/
theorem rightEquality_selfLoopContour_twoErasures_leftFirst
    [Fintype A]
    (left : List A) (rightDart leftDart : A)
    (other : List (List A))
    (hdifferent : leftDart ≠ rightDart)
    (hnodup : ((left ++ [rightDart]) :: other).flatten.Nodup)
    (hselected : leftDart ∈ left) :
    ∃ before after : List A,
      left = before ++ leftDart :: after ∧
      ∀ survivor : PairSurvivor leftDart rightDart,
        (erasePair
          (contourRowsRotation ((left ++ [rightDart]) :: other))
          leftDart rightDart hdifferent survivor).val =
        contourRowsRotation ((after ++ before) :: other) survivor.val := by
  have hrow : (left ++ [rightDart]).Nodup :=
    (List.nodup_flatten.mp hnodup).1 _ List.mem_cons_self
  have hwhole : ((left ++ [rightDart]) ++ other.flatten).Nodup := by
    simpa only [List.flatten_cons] using hnodup
  have hdisjoint := List.disjoint_of_nodup_append hwhole
  have hnotRight : rightDart ∉ other.flatten :=
    fun h => hdisjoint (by simp) h
  have hnotLeft : leftDart ∉ other.flatten :=
    fun h => hdisjoint (List.mem_append_left _ hselected) h
  have hfixedRight : contourRowsRotation other rightDart = rightDart :=
    contourRowsRotation_apply_of_notMem_flatten hnotRight
  have hfixedLeft : contourRowsRotation other leftDart = leftDart :=
    contourRowsRotation_apply_of_notMem_flatten hnotLeft
  obtain ⟨before, after, hsplit, hrowErase⟩ :=
    rightEquality_selfLoopRow_twoErasures_leftFirst
      left rightDart leftDart hrow hselected
  refine ⟨before, after, hsplit, ?_⟩
  intro survivor
  calc
    _ = eraseReturnPoint
          (eraseReturnPoint
            (contourRowsRotation ((left ++ [rightDart]) :: other))
            leftDart) rightDart survivor.val :=
      erasePair_apply_val_eq_eraseReturnPoint
        (contourRowsRotation ((left ++ [rightDart]) :: other))
        leftDart rightDart hdifferent survivor
    _ = contourRowsRotation ((after ++ before) :: other) survivor.val := by
      simp only [contourRowsRotation_cons]
      rw [eraseReturnPoint_mul_of_fixed_self _ _ leftDart hfixedLeft,
        eraseReturnPoint_mul_of_fixed_self _ _ rightDart hfixedRight,
        hrowErase]

/-- A degree-two equality row joins the variable contour on its first
incidence.  If its second incidence also lies on that same variable
contour, deleting the resulting loop leaves exactly the variable word
with the two incidence darts removed.  The other cyclic rows are carried
unchanged, even when the surviving variable word is empty. -/
theorem rightEquality_selfContour_contractThenErase
    [Fintype A]
    (firstLeft firstRight secondRight secondLeft : A)
    (left : List A) (other : List (List A))
    (hfirst : firstLeft ≠ firstRight)
    (hsecondRight : secondRight ≠ firstLeft ∧
      secondRight ≠ firstRight)
    (hsecondLeft : secondLeft ≠ firstLeft ∧
      secondLeft ≠ firstRight)
    (hsecondDistinct : secondLeft ≠ secondRight)
    (hselected : secondLeft ∈ left)
    (hnodup :
      ((firstLeft :: left) :: (firstRight :: [secondRight]) :: other).flatten.Nodup) :
    let rightSurvivor : PairSurvivor firstLeft firstRight :=
      ⟨secondRight, hsecondRight⟩
    let leftSurvivor : PairSurvivor firstLeft firstRight :=
      ⟨secondLeft, hsecondLeft⟩
    let left' := left.filterMap
      (rightEqualityContourSurvivorOption firstLeft firstRight)
    let other' := rightEqualityContourSurvivorRows
      firstLeft firstRight other
    let hdistinct : leftSurvivor ≠ rightSurvivor :=
      fun h => hsecondDistinct (congrArg Subtype.val h)
    ∃ before after : List (PairSurvivor firstLeft firstRight),
      left' = before ++ leftSurvivor :: after ∧
      ∀ terminal : PairSurvivor leftSurvivor rightSurvivor,
        (erasePair
          (contractNonloopRotation
            (contourRowsRotation
              ((firstLeft :: left) ::
                (firstRight :: [secondRight]) :: other))
            firstLeft firstRight hfirst)
          leftSurvivor rightSurvivor hdistinct terminal).val =
        contourRowsRotation ((after ++ before) :: other') terminal.val := by
  dsimp only
  let rightSurvivor : PairSurvivor firstLeft firstRight :=
    ⟨secondRight, hsecondRight⟩
  let leftSurvivor : PairSurvivor firstLeft firstRight :=
    ⟨secondLeft, hsecondLeft⟩
  let left' := left.filterMap
    (rightEqualityContourSurvivorOption firstLeft firstRight)
  let other' := rightEqualityContourSurvivorRows
    firstLeft firstRight other
  let hdistinct : leftSurvivor ≠ rightSurvivor :=
    fun h => hsecondDistinct (congrArg Subtype.val h)
  have hrows :
      rightEqualityContourSurvivorRows firstLeft firstRight
        ((left ++ [secondRight]) :: other) =
      (left' ++ [rightSurvivor]) :: other' := by
    simp [rightEqualityContourSurvivorRows, left', other',
      rightSurvivor, rightEqualityContourSurvivorOption,
      hsecondRight, List.filterMap_append]
  have hfirstRotation :=
    rightEquality_contractContourHeads_eq_survivorRows
      firstLeft firstRight left [secondRight] other hfirst hnodup
  rw [hrows] at hfirstRotation
  have hnodup' :
      ((left' ++ [rightSurvivor]) :: other').flatten.Nodup := by
    rw [← hrows]
    exact rightEquality_contractContourHeads_survivorRows_nodup
      firstLeft firstRight left [secondRight] other hnodup
  have hmem : leftSurvivor ∈ left' := by
    exact List.mem_filterMap.mpr
      ⟨secondLeft, hselected, by
        simp [rightEqualityContourSurvivorOption,
          hsecondLeft, leftSurvivor]⟩
  obtain ⟨before, after, hsplit, hrotation⟩ :=
    rightEquality_selfLoopContour_twoErasures_leftFirst
      left' rightSurvivor leftSurvivor other' hdistinct
      hnodup' hmem
  refine ⟨before, after, hsplit, ?_⟩
  intro terminal
  rw [hfirstRotation]
  exact hrotation terminal

end SymPlGH.Bridge
