module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySelfSelectedLeft

/-!
# Selected-row successor through a self equality loop

The contour calculation is read back at an arbitrary surviving dart of
the selected variable row.  It agrees with the cyclic successor of that
row after both selected left darts are filtered out.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source.Permutation


/-- At a selected dart, the self-contour rotation after contracting the nonloop edge and erasing
    the pair agrees with the cyclic permutation of the first word with `a` and `d` removed. -/
theorem rightEquality_selfContour_selectedStep
    {A : Type} [Fintype A] [DecidableEq A]
    (a b c d : A) (left : List A) (other : List (List A))
    (firstWord : List A)
    (hab : a ≠ b)
    (hc : c ≠ a ∧ c ≠ b)
    (hd : d ≠ a ∧ d ≠ b)
    (hcd : d ≠ c)
    (hselected : d ∈ left)
    (hnodup : ((a :: left) :: (b :: [c]) :: other).flatten.Nodup)
    (hcut : firstWord ~r a :: left)
    (point : PairSurvivor
      (⟨d, hd⟩ : PairSurvivor a b)
      (⟨c, hc⟩ : PairSurvivor a b))
    (hpoint : point.val.val ∈ firstWord) :
    let leftPoint : PairSurvivor a b := ⟨d, hd⟩
    let rightPoint : PairSurvivor a b := ⟨c, hc⟩
    let hdistinct : leftPoint ≠ rightPoint :=
      fun h => hcd (congrArg Subtype.val h)
    ((erasePair
      (contractNonloopRotation
        (contourRowsRotation ((a :: left) :: (b :: [c]) :: other))
        a b hab)
      leftPoint rightPoint hdistinct point).val).val =
      (firstWord.filter (fun x => x ≠ a ∧ x ≠ d)).formPerm
        point.val.val := by
  dsimp only
  let leftPoint : PairSurvivor a b := ⟨d, hd⟩
  let rightPoint : PairSurvivor a b := ⟨c, hc⟩
  let hdistinct : leftPoint ≠ rightPoint :=
    fun h => hcd (congrArg Subtype.val h)
  let left' := left.filterMap (rightEqualityContourSurvivorOption a b)
  let other' := rightEqualityContourSurvivorRows a b other
  have hfirstN : (a :: left).Nodup :=
    (List.nodup_flatten.mp hnodup).1 _ List.mem_cons_self
  have hpairN : ((a :: left) ++ (b :: [c]) ++ other.flatten).Nodup := by
    simpa only [List.flatten_cons, List.append_assoc] using hnodup
  have hpairN' : ((a :: left) ++ ([b, c] ++ other.flatten)).Nodup := by
    simpa only [List.append_assoc] using hpairN
  have hdisj := List.disjoint_of_nodup_append hpairN'
  have havoid : ∀ x ∈ left, x ≠ a ∧ x ≠ b := by
    intro x hx
    constructor
    · exact fun heq => (List.nodup_cons.mp hfirstN).1 (heq ▸ hx)
    · intro heq
      exact hdisj (List.mem_cons_of_mem _ hx)
        (List.mem_append_left _ (by simp [heq]))
  have hmap (xs : List A)
      (hav : ∀ x ∈ xs, x ≠ a ∧ x ≠ b) :
      (xs.filterMap (rightEqualityContourSurvivorOption a b)).map
          Subtype.val = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        have hx := hav x List.mem_cons_self
        have hxs : ∀ y ∈ xs, y ≠ a ∧ y ≠ b :=
          fun y hy => hav y (List.mem_cons_of_mem _ hy)
        simp [rightEqualityContourSurvivorOption, hx, ih hxs]
  have hleftMap : left'.map Subtype.val = left := hmap left havoid
  have hrows :
      rightEqualityContourSurvivorRows a b
        ((left ++ [c]) :: other) =
      (left' ++ [rightPoint]) :: other' := by
    simp [rightEqualityContourSurvivorRows, left', other',
      rightPoint, rightEqualityContourSurvivorOption,
      hc, List.filterMap_append]
  have hnested : ((left' ++ [rightPoint]) :: other').flatten.Nodup := by
    rw [← hrows]
    exact rightEquality_contractContourHeads_survivorRows_nodup
      a b left [c] other hnodup
  obtain ⟨before, after, hsplit, hterminal⟩ :=
    rightEquality_selfContour_contractThenErase
      a b c d left other hab hc hd hcd hselected hnodup
  have holdSplit : left = before.map Subtype.val ++
      d :: after.map Subtype.val := by
    have hMapped := congrArg (List.map Subtype.val) hsplit
    simpa only [List.map_append, List.map_cons, List.map_nil,
      leftPoint] using hleftMap.symm.trans hMapped
  have hcut' : firstWord ~r
      a :: before.map Subtype.val ++ d :: after.map Subtype.val := by
    rw [holdSplit] at hcut
    simpa only [List.cons_append] using hcut
  have hcutN :
      (a :: before.map Subtype.val ++ d :: after.map Subtype.val).Nodup := by
    rw [holdSplit] at hfirstN
    simpa only [List.cons_append] using hfirstN
  have hfilteredRot := rightEqualitySelfCut_filtered_isRotated
    firstWord a d (before.map Subtype.val) (after.map Subtype.val)
    hcut' hcutN
  have hwordN : firstWord.Nodup := hcut.nodup_iff.mpr hfirstN
  have hfilteredN :
      (firstWord.filter (fun x => x ≠ a ∧ x ≠ d)).Nodup :=
    hwordN.filter _
  have hform :
      (firstWord.filter (fun x => x ≠ a ∧ x ≠ d)).formPerm =
        ((after ++ before).map Subtype.val).formPerm := by
    simpa only [List.map_append] using
      List.formPerm_eq_of_isRotated hfilteredN hfilteredRot
  have hpointLeft : point.val ∈ left' := by
    have hmem : point.val.val ∈ left := by
      have hword : point.val.val ∈ a :: left := hcut.mem_iff.mp hpoint
      rcases List.mem_cons.mp hword with h | h
      · exact False.elim (point.val.prop.1 h)
      · exact h
    have hmapMem : point.val.val ∈ left'.map Subtype.val := by
      rw [hleftMap]
      exact hmem
    obtain ⟨candidate, hcand, hval⟩ := List.mem_map.mp hmapMem
    have : candidate = point.val := Subtype.ext hval
    simpa only [this] using hcand
  have hpointSurvivors : point.val ∈ after ++ before := by
    change left' = before ++ leftPoint :: after at hsplit
    rw [hsplit] at hpointLeft
    rcases List.mem_append.mp hpointLeft with hbefore | hrest
    · exact List.mem_append_right _ hbefore
    · rcases List.mem_cons.mp hrest with heq | hafter
      · exact False.elim (point.prop.1 heq)
      · exact List.mem_append_left _ hafter
  have hnotOther : point.val ∉ other'.flatten := by
    have hdisj' := List.disjoint_of_nodup_append
      (show ((left' ++ [rightPoint]) ++ other'.flatten).Nodup by
        simpa only [List.flatten_cons] using hnested)
    exact fun hm => hdisj' (List.mem_append_left _ hpointLeft) hm
  have hterminalPoint := hterminal point
  have hrowStep :
      contourRowsRotation ((after ++ before) :: other') point.val =
        (after ++ before).formPerm point.val := by
    simp [contourRowsRotation_cons,
      contourRowsRotation_apply_of_notMem_flatten hnotOther]
  have hmapStep :=
    PlanarHom.ListRotationErasure.formPerm_map_apply
      (Subtype.val : PairSurvivor a b → A)
      (fun x y h => Subtype.ext h)
      (after ++ before) point.val
  calc
    ((erasePair
      (contractNonloopRotation
        (contourRowsRotation ((a :: left) :: (b :: [c]) :: other))
        a b hab)
      leftPoint rightPoint hdistinct point).val).val =
        (contourRowsRotation ((after ++ before) :: other') point.val).val :=
      congrArg Subtype.val hterminalPoint
    _ = ((after ++ before).formPerm point.val).val :=
      congrArg Subtype.val hrowStep
    _ = ((after ++ before).map Subtype.val).formPerm point.val.val :=
      hmapStep.symm
    _ = (firstWord.filter (fun x => x ≠ a ∧ x ≠ d)).formPerm
        point.val.val := by rw [hform]

end SymPlGH.Bridge
