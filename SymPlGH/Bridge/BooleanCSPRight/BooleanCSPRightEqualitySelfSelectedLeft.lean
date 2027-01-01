module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySelfUnchangedLeft

/-!
# The selected variable row after self equality erasure

The selected variable row retains its original ordered occurrence list
with exactly the two chosen equality incidences removed.  The canonical
new edge names are read back through the survivor equivalence, so the
identity holds for the actual printed row, including zero and one
surviving ports.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- Filtering two marked points from an ordered cyclic row agrees with
the cyclic tail after the second point, followed by the preceding
segment.  It covers adjacent selected points and an empty result. -/
theorem rightEqualitySelfCut_filtered_isRotated
    {A : Type} [DecidableEq A]
    (word : List A) (first second : A)
    (before after : List A)
    (hcut : word ~r first :: before ++ second :: after)
    (hnodup : (first :: before ++ second :: after).Nodup) :
    word.filter (fun x => x ≠ first ∧ x ≠ second) ~r
      after ++ before := by
  let keep : A → Prop := fun x => x ≠ first ∧ x ≠ second
  let marked : A → Option A := fun x => if keep x then some x else none
  have hfilter (xs : List A) : xs.filterMap marked = xs.filter keep := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        by_cases hx : keep x <;> simp [marked, hx, ih]
  have hrot := PlanarHom.ListRotationErasure.filterMap_isRotated
    marked hcut
  rw [hfilter, hfilter] at hrot
  have hfirst : ¬ keep first := by simp [keep]
  have hsecond : ¬ keep second := by simp [keep]
  have hshort : (before ++ second :: after).Nodup :=
    (List.nodup_cons.mp hnodup).2
  have hfirstTail : first ∉ before ++ second :: after :=
    (List.nodup_cons.mp hnodup).1
  have hsecondBefore : second ∉ before := by
    have hdisjoint := List.disjoint_of_nodup_append hshort
    exact fun hm => hdisjoint hm List.mem_cons_self
  have hsecondAfter : second ∉ after := by
    have hrest : (second :: after).Nodup :=
      (List.nodup_append.mp hshort).2.1
    exact (List.nodup_cons.mp hrest).1
  have hkeep : ∀ x ∈ before ++ after, keep x := by
    intro x hx
    have hmem : x ∈ before ∨ x ∈ after := List.mem_append.mp hx
    constructor
    · intro heq
      exact hfirstTail (by
        subst x
        rcases hmem with hm | hm
        · exact List.mem_append_left _ hm
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm))
    · intro heq
      subst x
      rcases hmem with hm | hm
      · exact hsecondBefore hm
      · exact hsecondAfter hm
  have hfiltered : (before ++ after).filter keep = before ++ after := by
    apply List.filter_eq_self.mpr
    intro x hx
    exact decide_eq_true (hkeep x hx)
  have htail : (first :: before ++ second :: after).filter keep =
      before ++ after := by
    have hremove : (first :: before ++ second :: after).filter keep =
        (before ++ after).filter keep := by
      simp [List.filter_append, keep]
    exact hremove.trans hfiltered
  rw [htail] at hrot
  exact hrot.trans List.isRotated_append

/-- Pulling the printed survivor edge names back through the canonical
numbering yields the old port list with both deleted edge IDs filtered. -/
theorem rightEqualitySurvivingPorts_oldEdge
    (edgeCount blockStart : ℕ)
    (hbinary : blockStart + 1 < edgeCount)
    (ports : List (Fin edgeCount)) :
    (rightEqualitySurvivingPorts edgeCount blockStart hbinary ports).map
        (rightEqualityOldEdge edgeCount blockStart hbinary) =
      ports.filter (fun edge =>
        edge.val ≠ blockStart ∧ edge.val ≠ blockStart + 1) := by
  induction ports with
  | nil => rfl
  | cons edge rest ih =>
      by_cases hkeep : edge.val ≠ blockStart ∧
          edge.val ≠ blockStart + 1
      · have hright : rightEqualityOldEdge edgeCount blockStart hbinary
            (rightEqualityNewEdge edgeCount blockStart hbinary
              ⟨edge, hkeep⟩) = edge :=
          congrArg Subtype.val
            ((rightEqualitySurvivorEdgeEquiv edgeCount blockStart
              hbinary).right_inv ⟨edge, hkeep⟩)
        simpa [rightEqualitySurvivingPorts,
          rightEqualitySurvivingPort, hkeep, hright] using
          congrArg (List.cons edge) ih
      · simpa [rightEqualitySurvivingPorts,
          rightEqualitySurvivingPort, hkeep] using ih

end SymPlGH.Bridge
