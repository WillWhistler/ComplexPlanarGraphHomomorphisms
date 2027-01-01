module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotExpr
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCapStep

/-!
# The runs of a closed content

A closing composes a content `x` with the identities on the ports `A`, the pairing of the node `y` and the
identities on the ports `B` (`PlusCatalogue.capStepM`). Every letter of the closing goes back to a letter of `x`
(`PlusCatalogue.closeBack`): itself, or the letter of the target of `x` that it continues. Two letters of the closing
lie on one run exactly when the letters they go back to lie on one run of `x` joined at the closed pairs, the
letters at the positions `|A| + k` and `|A| + 2m - 1 - k` of the target of `x`, `m` the length of `y`
(`close_linked_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (x : CExpr P.R.signature) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool))

/-- The position in the target of `x` that a letter of the closing continues. -/
def PlusCatalogue.closePos (u : ℕ × ℕ) : ℕ :=
  if u.1 < leafCount x + leafCount (Cat.idPorts ws A) then
    (tgtL (Cat.plusProgram ws) (Cat.idPorts ws A) (leafCount x)).idxOf u
  else if u.1 = leafCount x + leafCount (Cat.idPorts ws A) then Cat.pLen ws A + (Cat.plen ws y - 1 - u.2)
  else Cat.pLen ws A + 2 * Cat.plen ws y +
    (tgtL (Cat.plusProgram ws) (Cat.idPorts ws B) (leafCount x + leafCount (Cat.idPorts ws A) + 1)).idxOf u

/-- **The letter of `x` that a letter of its closing goes back to.** -/
def PlusCatalogue.closeBack (u : ℕ × ℕ) : ℕ × ℕ :=
  if u.1 < leafCount x then u else (tgtL (Cat.plusProgram ws) x 0).getD (Cat.closePos ws x A y B u) (0, 0)

/-- **The runs of `x` joined at the closed pairs.** -/
def PlusCatalogue.CloseRel (a b : ℕ × ℕ) : Prop :=
  JoinsAt (Cat.plusProgram ws) x 0 a b ∨ ∃ k < Cat.plen ws y,
    (tgtL (Cat.plusProgram ws) x 0)[Cat.pLen ws A + k]? = some a ∧
    (tgtL (Cat.plusProgram ws) x 0)[Cat.pLen ws A + 2 * Cat.plen ws y - 1 - k]? = some b

theorem capStepM_eq : Cat.capStepM ws A y B =
    .tensor (Cat.idPorts ws A) (.tensor (Cat.capPorts ws [y]) (Cat.idPorts ws B)) := rfl

theorem srcLs_capStepM (o : ℕ) : srcLs (Cat.plusProgram ws) (Cat.capStepM ws A y B) o =
    tgtL (Cat.plusProgram ws) (Cat.idPorts ws A) o ++
      ((lts (o + leafCount (Cat.idPorts ws A)) (Cat.plen ws y)).reverse ++
        lts (o + leafCount (Cat.idPorts ws A)) (Cat.plen ws y)) ++
      tgtL (Cat.plusProgram ws) (Cat.idPorts ws B) (o + leafCount (Cat.idPorts ws A) + 1) := by
  unfold srcLs tgtL
  rw [PlusCatalogue.runSrc_capStepM]
  simp only [List.map_append, List.map_reverse, lettersAt_fst_lts, PlusCatalogue.plen]

variable {Cat ws x A y B}

/-- **Every letter of the closing lies on the run of the letter it goes back to.** -/
theorem close_cover {u : ℕ × ℕ}
    (hu : LetterAt (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 u)
    (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws A + 2 * Cat.plen ws y + Cat.pLen ws B) :
    LinkedAt (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 u (Cat.closeBack ws x A y B u) := by
  have hS := srcLs_capStepM Cat ws A y B (leafCount x)
  have hlA := length_tgtL_idPorts' Cat ws A (leafCount x)
  have hlB := length_tgtL_idPorts' Cat ws B (leafCount x + leafCount (Cat.idPorts ws A) + 1)
  have hmd : Cat.plen ws y = (portWordAt (Cat.plusProgram ws) y).length := rfl
  unfold PlusCatalogue.closeBack
  split
  · exact Relation.EqvGen.refl _
  · next hlt =>
    rcases letterAt_comp.mp hu with h | h
    · exact absurd (letterAt_range h).2 (by simp only [Nat.zero_add]; omega)
    rw [Nat.zero_add, capStepM_eq, letterAt_tensor, letterAt_tensor] at h
    -- the source position of `u` and the letter of `x` there
    have zip : ∀ k, (srcLs (Cat.plusProgram ws) (Cat.capStepM ws A y B) (leafCount x))[k]? = some u →
        LinkedAt (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 u ((tgtL (Cat.plusProgram ws) x 0).getD k (0, 0)) := by
      intro k hk
      have hk' : k < (tgtL (Cat.plusProgram ws) x 0).length := by
        have := (List.getElem?_eq_some_iff.mp hk).1
        rw [hS] at this; simp only [List.length_append, List.length_reverse, length_lts] at this; omega
      have hx : (tgtL (Cat.plusProgram ws) x 0)[k]? = some ((tgtL (Cat.plusProgram ws) x 0).getD k (0, 0)) := by
        rw [List.getD_eq_getElem _ _ hk', List.getElem?_eq_getElem hk']
      exact (linkedAt_zipL' Cat ws hx (by simpa using hk)).symm'
    rcases h with h | h | h
    · have hmem := (passPiece_idPorts Cat ws A (leafCount x)).letters u h
      obtain ⟨j, hj, hju⟩ := List.getElem_of_mem hmem
      have hr := tgtL_idPorts_range Cat ws A (leafCount x) hmem
      have hpos : Cat.closePos ws x A y B u = j := by
        unfold PlusCatalogue.closePos
        rw [ite_t (by omega)]
        exact idxOf_eq_of_getElem? (passPiece_idPorts Cat ws A (leafCount x)).nodup (by rw [List.getElem?_eq_getElem hj, hju])
      rw [hpos]
      exact zip j (by rw [hS, List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_eq_getElem hj,
        hju])
    · obtain ⟨h1, h2⟩ := mem_lts (letterAt_cap' Cat ws (by simpa [PlusCatalogue.capPorts] using h))
      have hpos : Cat.closePos ws x A y B u = Cat.pLen ws A + (Cat.plen ws y - 1 - u.2) := by
        unfold PlusCatalogue.closePos
        rw [ite_f (by omega), ite_t (by omega)]
      rw [hpos]
      refine zip (Cat.pLen ws A + (Cat.plen ws y - 1 - u.2)) ?_
      rw [hS, List.append_assoc, List.getElem?_append_right (by omega), hlA, List.append_assoc,
        List.getElem?_append_left (by simp only [List.length_reverse, length_lts]; omega), lts_rev_getElem?,
        ite_t (by omega)]
      congr 1; ext <;> simp <;> omega
    · have h' : LetterAt (Cat.plusProgram ws) (Cat.idPorts ws B)
          (leafCount x + leafCount (Cat.idPorts ws A) + 1) u := by
        have e : leafCount (Cat.capPorts ws [y]) = 1 := rfl
        rw [← e]; simpa [Nat.add_assoc] using h
      have hmem := (passPiece_idPorts Cat ws B (leafCount x + leafCount (Cat.idPorts ws A) + 1)).letters u h'
      obtain ⟨j, hj, hju⟩ := List.getElem_of_mem hmem
      have hr := tgtL_idPorts_range Cat ws B _ hmem
      have hpos : Cat.closePos ws x A y B u = Cat.pLen ws A + 2 * Cat.plen ws y + j := by
        unfold PlusCatalogue.closePos
        rw [ite_f (by omega), ite_f (by omega)]
        rw [idxOf_eq_of_getElem? (passPiece_idPorts Cat ws B _).nodup (by rw [List.getElem?_eq_getElem hj, hju])]
      rw [hpos]
      refine zip _ ?_
      rw [hS, List.getElem?_append_right (by simp only [List.length_append, List.length_reverse, length_lts]; omega)]
      simp only [List.length_append, List.length_reverse, length_lts, hlA]
      rw [show Cat.pLen ws A + 2 * Cat.plen ws y + j - (Cat.pLen ws A + (Cat.plen ws y + Cat.plen ws y)) = j by omega, List.getElem?_eq_getElem hj, hju]

/-- **A join of the closing goes back to letters on one run of `x` joined at the closed pairs.** -/
theorem close_join {u v : ℕ × ℕ}
    (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws A + 2 * Cat.plen ws y + Cat.pLen ws B)
    (h : JoinsAt (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 u v) :
    Relation.EqvGen (Cat.CloseRel ws x A y) (Cat.closeBack ws x A y B u) (Cat.closeBack ws x A y B v) := by
  have hS := srcLs_capStepM Cat ws A y B (leafCount x)
  have hlA := length_tgtL_idPorts' Cat ws A (leafCount x)
  have hlB := length_tgtL_idPorts' Cat ws B (leafCount x + leafCount (Cat.idPorts ws A) + 1)
  have hmd : Cat.plen ws y = (portWordAt (Cat.plusProgram ws) y).length := rfl
  obtain ⟨φ, h⟩ := h
  simp only [RunJoins, Nat.zero_add] at h
  rcases h with h | h | ⟨k, a, b, hx, hy, -⟩
  · obtain ⟨⟨-, hu⟩, ⟨-, hv⟩⟩ := joinsAt_range (ws := Cat.plusProgram ws) x 0 ⟨φ, h⟩
    unfold PlusCatalogue.closeBack
    rw [ite_t (by omega), ite_t (by omega)]
    exact Relation.EqvGen.rel _ _ (.inl ⟨φ, h⟩)
  · exact absurd h (PlusCatalogue.runJoins_capStepM _ A y B _ u v φ)
  · have hxk : (tgtL (Cat.plusProgram ws) x 0)[k]? = some u := by
      simp only [tgtL, List.getElem?_map, hx]; rfl
    have hyk : (srcLs (Cat.plusProgram ws) (Cat.capStepM ws A y B) (leafCount x))[k]? = some v := by
      simp only [srcLs, List.getElem?_map, hy]; rfl
    have hkl : k < (tgtL (Cat.plusProgram ws) x 0).length := (List.getElem?_eq_some_iff.mp hxk).1
    have hu1 : u.1 < leafCount x := by
      have := tgtL_lt Cat ws x (List.mem_of_getElem? hxk); omega
    have hbu : Cat.closeBack ws x A y B u = u := by unfold PlusCatalogue.closeBack; rw [ite_t hu1]
    have hget : ∀ j, (tgtL (Cat.plusProgram ws) x 0).getD j (0, 0) = u → j = k →
        Relation.EqvGen (Cat.CloseRel ws x A y) (Cat.closeBack ws x A y B u)
          ((tgtL (Cat.plusProgram ws) x 0).getD j (0, 0)) := by
      intro j hj _; rw [hbu, hj]; exact Relation.EqvGen.refl _
    have hgetk : (tgtL (Cat.plusProgram ws) x 0).getD k (0, 0) = u := by
      rw [List.getD_eq_getElem _ _ hkl]; exact (List.getElem?_eq_some_iff.mp hxk).2
    rw [hS] at hyk
    by_cases hk1 : k < Cat.pLen ws A
    · rw [List.append_assoc, List.getElem?_append_left (by omega)] at hyk
      have hmem := List.mem_of_getElem? hyk
      have hr := tgtL_idPorts_range Cat ws A (leafCount x) hmem
      have hpos : Cat.closePos ws x A y B v = k := by
        unfold PlusCatalogue.closePos
        rw [ite_t (by omega)]
        exact idxOf_eq_of_getElem? (passPiece_idPorts Cat ws A (leafCount x)).nodup hyk
      have hbv : Cat.closeBack ws x A y B v = (tgtL (Cat.plusProgram ws) x 0).getD k (0, 0) := by
        unfold PlusCatalogue.closeBack; rw [ite_f (by omega), hpos]
      rw [hbv]; exact hget k hgetk rfl
    by_cases hk2 : k < Cat.pLen ws A + Cat.plen ws y
    · rw [List.append_assoc, List.getElem?_append_right (by omega), hlA, List.append_assoc,
        List.getElem?_append_left (by simp only [List.length_reverse, length_lts]; omega), lts_rev_getElem?,
        ite_t (by omega)] at hyk
      cases hyk
      have hpos : Cat.closePos ws x A y B (leafCount x + leafCount (Cat.idPorts ws A),
          Cat.plen ws y - 1 - (k - Cat.pLen ws A)) = k := by
        unfold PlusCatalogue.closePos
        rw [ite_f (by simp), ite_t rfl]; simp only; omega
      have hbv : Cat.closeBack ws x A y B (leafCount x + leafCount (Cat.idPorts ws A),
          Cat.plen ws y - 1 - (k - Cat.pLen ws A)) = (tgtL (Cat.plusProgram ws) x 0).getD k (0, 0) := by
        unfold PlusCatalogue.closeBack; rw [ite_f (by simp), hpos]
      rw [hbv]; exact hget k hgetk rfl
    by_cases hk3 : k < Cat.pLen ws A + 2 * Cat.plen ws y
    · rw [List.append_assoc, List.getElem?_append_right (by omega), hlA, List.append_assoc,
        List.getElem?_append_right (by simp only [List.length_reverse, length_lts]; omega)] at hyk
      simp only [List.length_reverse, length_lts] at hyk
      rw [List.getElem?_append_left (by simp only [length_lts]; omega), lts_getElem?, ite_t (by omega)] at hyk
      cases hyk
      have hpos : Cat.closePos ws x A y B (leafCount x + leafCount (Cat.idPorts ws A),
          k - Cat.pLen ws A - Cat.plen ws y) = Cat.pLen ws A + (2 * Cat.plen ws y - 1 - (k - Cat.pLen ws A)) := by
        unfold PlusCatalogue.closePos
        rw [ite_f (by simp), ite_t rfl]; simp only; omega
      have hbv : Cat.closeBack ws x A y B (leafCount x + leafCount (Cat.idPorts ws A),
          k - Cat.pLen ws A - Cat.plen ws y) = (tgtL (Cat.plusProgram ws) x 0).getD
            (Cat.pLen ws A + (2 * Cat.plen ws y - 1 - (k - Cat.pLen ws A))) (0, 0) := by
        unfold PlusCatalogue.closeBack; rw [ite_f (by simp), hpos]
      rw [hbu, hbv]
      have hlt2 : Cat.pLen ws A + (2 * Cat.plen ws y - 1 - (k - Cat.pLen ws A)) <
          (tgtL (Cat.plusProgram ws) x 0).length := by omega
      refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
        (.inr ⟨2 * Cat.plen ws y - 1 - (k - Cat.pLen ws A), by omega, ?_, ?_⟩))
      · rw [List.getElem?_eq_getElem hlt2, List.getD_eq_getElem _ _ hlt2]
      · rw [show Cat.pLen ws A + 2 * Cat.plen ws y - 1 - (2 * Cat.plen ws y - 1 - (k - Cat.pLen ws A)) = k by omega]
        exact hxk
    · rw [List.getElem?_append_right (by simp only [List.length_append, List.length_reverse, length_lts]; omega)]
        at hyk
      simp only [List.length_append, List.length_reverse, length_lts, hlA] at hyk
      have hmem := List.mem_of_getElem? hyk
      have hr := tgtL_idPorts_range Cat ws B _ hmem
      have hpos : Cat.closePos ws x A y B v = k := by
        unfold PlusCatalogue.closePos
        rw [ite_f (by omega), ite_f (by omega),
          idxOf_eq_of_getElem? (passPiece_idPorts Cat ws B _).nodup hyk]
        omega
      have hbv : Cat.closeBack ws x A y B v = (tgtL (Cat.plusProgram ws) x 0).getD k (0, 0) := by
        unfold PlusCatalogue.closeBack; rw [ite_f (by omega), hpos]
      rw [hbv]; exact hget k hgetk rfl

/-- **Letters of `x` on one run joined at the closed pairs lie on one run of the closing.** -/
theorem close_rel {a b : ℕ × ℕ} (h : Relation.EqvGen (Cat.CloseRel ws x A y) a b) :
    LinkedAt (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 a b := by
  have hS := srcLs_capStepM Cat ws A y B (leafCount x)
  have hlA := length_tgtL_idPorts' Cat ws A (leafCount x)
  induction h with
  | rel a b hab =>
    rcases hab with ⟨φ, hj⟩ | ⟨k, hk, ha, hb⟩
    · exact Relation.EqvGen.rel _ _ ⟨φ, Or.inl hj⟩
    · set c : ℕ × ℕ := (leafCount x + leafCount (Cat.idPorts ws A), Cat.plen ws y - 1 - k)
      have h1 : (srcLs (Cat.plusProgram ws) (Cat.capStepM ws A y B) (leafCount x))[Cat.pLen ws A + k]? = some c := by
        rw [hS, List.append_assoc, List.getElem?_append_right (by omega), hlA, List.append_assoc,
          List.getElem?_append_left (by simp only [List.length_reverse, length_lts]; omega), lts_rev_getElem?,
          ite_t (by omega)]
        simp [c]
      have h2 : (srcLs (Cat.plusProgram ws) (Cat.capStepM ws A y B) (leafCount x))[Cat.pLen ws A +
          2 * Cat.plen ws y - 1 - k]? = some c := by
        rw [hS, List.append_assoc, List.getElem?_append_right (by omega), hlA, List.append_assoc,
          List.getElem?_append_right (by simp only [List.length_reverse, length_lts]; omega)]
        simp only [List.length_reverse, length_lts]
        rw [List.getElem?_append_left (by simp only [length_lts]; omega), lts_getElem?, ite_t (by omega)]
        simp only [c, Option.some.injEq, Prod.mk.injEq, true_and]; omega
      exact (linkedAt_zipL' Cat ws ha (by simpa using h1)).trans' (linkedAt_zipL' Cat ws hb (by simpa using h2)).symm'
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm'
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans' ih₂

/-- **Two letters of the closing lie on one run exactly when the letters they go back to lie on one run of `x`
joined at the closed pairs.** -/
theorem close_linked_iff {u v : ℕ × ℕ}
    (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws A + 2 * Cat.plen ws y + Cat.pLen ws B)
    (hu : LetterAt (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 u)
    (hv : LetterAt (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 v) :
    LinkedAt (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 u v ↔
      Relation.EqvGen (Cat.CloseRel ws x A y) (Cat.closeBack ws x A y B u) (Cat.closeBack ws x A y B v) := by
  constructor
  · intro h
    clear hu hv
    induction h with
    | rel a b hab => exact close_join hm hab
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    exact (close_cover hu hm).trans' ((close_rel h).trans' (close_cover hv hm).symm')

end SymPlGH.Paper.Section14Record
