module

public import SymPlGH.Diagram.CodeClosedEdgeCut
public import Mathlib.Tactic.FinCases

/-!
# Structural validity of a numeric closed-edge cut

Cutting one paired flag pair into two boundary legs preserves the
well-formedness of every numeric half-edge table. No planarity or
palette claim is needed for this structural theorem.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

private theorem castAdd_ne_natAdd
    {n : ℕ} (old : Fin n) (fresh : Fin 2) :
    Fin.castAdd 2 old ≠ Fin.natAdd n fresh := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- The old mate is redirected to the second new boundary flag. -/
@[simp] theorem cutEdge_pairing_mate
    (code : ShapeCode) (hwell : code.WellFormed)
    (selected : Fin code.flag_count) :
    (code.cutEdge selected).pairing
        (Fin.castAdd 2 (code.pairing selected)) =
      Fin.natAdd code.flag_count (1 : Fin 2) := by
  have hne := hwell.pairing_fixedPointFree selected
  simp [cutEdge, cutEdgePairing, hne]

/-- All unselected old edges retain their original paired flags. -/
@[simp] theorem cutEdge_pairing_other
    (code : ShapeCode) (selected old : Fin code.flag_count)
    (hfirst : old ≠ selected)
    (hsecond : old ≠ code.pairing selected) :
    (code.cutEdge selected).pairing (Fin.castAdd 2 old) =
      Fin.castAdd 2 (code.pairing old) := by
  simp [cutEdge, cutEdgePairing, hfirst, hsecond]

/-- The selected cut gives a valid involutive, fixed-point-free
pairing and complete attachment/port tables. -/
theorem cutEdge_wellFormed
    (code : ShapeCode) (hwell : code.WellFormed)
    (selected : Fin code.flag_count) :
    (code.cutEdge selected).WellFormed := by
  refine {
    pairing_involutive := ?_
    pairing_fixedPointFree := ?_
    attach_portFlag := ?_
    portFlag_injective := ?_
    portFlag_complete := ?_
    attach_boundaryFlag := ?_
    boundaryFlag_complete := ?_ }
  · intro flag
    refine Fin.addCases ?_ ?_ flag
    · intro old
      by_cases hselected : old = selected
      · subst old
        simp
      by_cases hmate : old = code.pairing selected
      · subst old
        simp [cutEdge_pairing_mate code hwell]
      have hpairSelected : code.pairing old ≠ selected := by
        intro heq
        have h := congrArg code.pairing heq
        rw [hwell.pairing_involutive old] at h
        exact hmate h
      have hpairMate :
          code.pairing old ≠ code.pairing selected := by
        intro heq
        have h := congrArg code.pairing heq
        rw [hwell.pairing_involutive old,
          hwell.pairing_involutive selected] at h
        exact hselected h
      simp [cutEdge_pairing_other code selected old
        hselected hmate,
        cutEdge_pairing_other code selected (code.pairing old)
          hpairSelected hpairMate,
        hwell.pairing_involutive old]
    · intro fresh
      fin_cases fresh
      · simp
      · simp [cutEdge_pairing_mate code hwell]
  · intro flag
    refine Fin.addCases ?_ ?_ flag
    · intro old
      by_cases hselected : old = selected
      · subst old
        rw [cutEdge_pairing_selected]
        exact (castAdd_ne_natAdd selected 0).symm
      by_cases hmate : old = code.pairing selected
      · subst old
        rw [cutEdge_pairing_mate code hwell]
        exact (castAdd_ne_natAdd (code.pairing selected) 1).symm
      rw [cutEdge_pairing_other code selected old hselected hmate]
      intro h
      exact hwell.pairing_fixedPointFree old
        (Fin.castAdd_injective _ _ h)
    · intro fresh
      fin_cases fresh
      · simpa [cutEdge, cutEdgePairing] using
          (castAdd_ne_natAdd selected (0 : Fin 2))
      · simpa [cutEdge, cutEdgePairing] using
          (castAdd_ne_natAdd (code.pairing selected) (1 : Fin 2))
  · intro vertex port
    have hp := hwell.attach_portFlag vertex port
    simp only [cutEdge, Fin.addCases_left, hp]
    rfl
  · intro vertex first second heq
    apply hwell.portFlag_injective vertex
    exact Fin.castAdd_injective _ _ heq
  · intro vertex flag
    refine Fin.addCases ?_ ?_ flag
    · intro old hattach
      have hold : code.attach old = Sum.inl vertex := by
        rcases h : code.attach old with oldVertex | oldBoundary
        · have hv : oldVertex = vertex :=
            Sum.inl.inj (by simpa [cutEdge, h] using hattach)
          subst oldVertex
          rfl
        · simp [cutEdge, h] at hattach
      obtain ⟨port, hport⟩ :=
        hwell.portFlag_complete vertex old hold
      refine ⟨port, ?_⟩
      simp [cutEdge, hport]
    · intro fresh hattach
      simp [cutEdge] at hattach
  · intro boundary
    refine Fin.addCases ?_ ?_ boundary
    · intro old
      simp [cutEdge, hwell.attach_boundaryFlag]
    · intro fresh
      simp [cutEdge]
  · intro boundary
    refine Fin.addCases ?_ ?_ boundary
    · intro old flag
      refine Fin.addCases ?_ ?_ flag
      · intro oldFlag hattach
        have hold : code.attach oldFlag = Sum.inr old := by
          rcases h : code.attach oldFlag with oldVertex | oldBoundary
          · simp [cutEdge, h] at hattach
          · have hv : oldBoundary = old := by
              have hb : Fin.castAdd 2 oldBoundary =
                  Fin.castAdd 2 old := by
                simpa [cutEdge, h] using hattach
              exact Fin.castAdd_injective _ _ hb
            subst oldBoundary
            rfl
        have hflag := hwell.boundaryFlag_complete old oldFlag hold
        simp [cutEdge, hflag]
      · intro fresh hattach
        have hb : Fin.natAdd code.boundaryCount fresh =
            Fin.castAdd 2 old := by
          simpa [cutEdge] using hattach
        exact False.elim ((castAdd_ne_natAdd old fresh) hb.symm)
    · intro freshBoundary flag
      refine Fin.addCases ?_ ?_ flag
      · intro oldFlag hattach
        exfalso
        rcases h : code.attach oldFlag with oldVertex | oldBoundary
        · simp [cutEdge, h] at hattach
        · have hb : Fin.castAdd 2 oldBoundary =
              Fin.natAdd code.boundaryCount freshBoundary := by
            simpa [cutEdge, h] using hattach
          exact (castAdd_ne_natAdd oldBoundary freshBoundary) hb
      · intro freshFlag hattach
        have h : freshFlag = freshBoundary := by
          simpa [cutEdge] using hattach
        simp [cutEdge, h]

end SymPlGH.Diagram.ShapeCode
