module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTgtSteps

/-!
# The letters of an inherited occurrence go back to the old letters (Theorem 14.10, `The diagram`)

A letter of the merged content at a leaf of one of the two contents, at its place, goes back (`mergeBack`) to the
letter of that content: the closings and the rotations leave the leaves of their contents in place
(`PlusCatalogue.closeBack`, `PlusCatalogue.rotBack`), and the juxtaposition sends its first leaves to the face
beyond and the others to the disk. So the letters of an inherited occurrence (`mgInhB`) go back to the letters of the
old occurrence (`mergeBack_inh`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem occAt_leaf_lt_count {c : CExpr P.R.signature} {Q : ℕ} {B : OccBlock} (h : OccAt (Cat.plusProgram ws) c Q B) :
    B.leaf < leafCount c := by
  obtain ⟨e, he, h1, -⟩ := h
  have := (leavesFrom_fst_bounds c 0 he).2
  omega

theorem leafCount_rotO_ge (o : Option (List (ℕ × Bool) × List (ℕ × Bool))) (x : CExpr P.R.signature) :
    Cat.rotOShift ws o + leafCount x ≤ leafCount (Cat.rotO ws o x) := by
  cases o with
  | none => simp [PlusCatalogue.rotOShift, PlusCatalogue.rotO]
  | some YC =>
    simp only [PlusCatalogue.rotOShift, PlusCatalogue.rotO, PlusCatalogue.rotE, PlusCatalogue.rotD, leafCount]
    omega

theorem leafCount_closeO_ge (o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) (x : CExpr P.R.signature) :
    leafCount x ≤ leafCount (Cat.closeO ws o x) := by
  cases o with
  | none => exact le_refl _
  | some t => simp only [PlusCatalogue.closeO, leafCount]; omega

theorem rotOBack_shift (o : Option (List (ℕ × Bool) × List (ℕ × Bool))) (x : CExpr P.R.signature) {w : ℕ × ℕ}
    (hw : w.1 < leafCount x) : Cat.rotOBack ws o x (shiftL (Cat.rotOShift ws o) w) = w := by
  cases o with
  | none => simp [PlusCatalogue.rotOBack, PlusCatalogue.rotOShift, shiftL]
  | some YC => exact rotBack_shift (Cat := Cat) (ws := ws) (x := x) (Y := YC.1) (C := YC.2) hw

theorem closeOBack_lt (o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) (x : CExpr P.R.signature)
    {w : ℕ × ℕ} (hw : w.1 < leafCount x) : Cat.closeOBack ws o x w = w := by
  cases o with
  | none => rfl
  | some t => simp only [PlusCatalogue.closeOBack, PlusCatalogue.closeBack, if_pos hw]

variable {fB fD : ℕ} {xB xD : CExpr P.R.signature} {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
  {o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))}

/-- **The letters of an inherited occurrence go back to the old letters.** -/
theorem mergeBack_inh (hne : fB ≠ fD) {fx : ℕ} (hfx : fx = fB ∨ fx = fD) {Q : ℕ} {X : OccBlock}
    (hX : OccAt (Cat.plusProgram ws) (if fx = fB then xB else xD) Q X) (p : ℕ) :
    mergeBack Cat ws fB fD xB xD o₁ o₂ o₅ o₃ o₆
        (blockLetter (Cat.plusProgram ws) Q (mgInhB Cat ws fB xB o₁ o₂ o₅ fx X) p) =
      .content fx (blockLetter (Cat.plusProgram ws) Q X p) := by
  have hl := occAt_leaf_lt_count hX
  have hT1 := leafCount_rotO_ge (ws := ws) (Cat := Cat) o₁ xB
  have hT2 := leafCount_rotO_ge (ws := ws) (Cat := Cat) o₂ xD
  have h3 : leafCount (mgT Cat ws xB xD o₁ o₂) ≤ leafCount (mgZ3 Cat ws xB xD o₁ o₂ o₃) :=
    leafCount_closeO_ge (ws := ws) (Cat := Cat) o₃ _
  have h5 : Cat.rotOShift ws o₅ + leafCount (mgZ3 Cat ws xB xD o₁ o₂ o₃) ≤ leafCount (mgZ5 Cat ws xB xD o₁ o₂ o₅ o₃) :=
    leafCount_rotO_ge (ws := ws) (Cat := Cat) o₅ _
  have hlT : leafCount (mgT Cat ws xB xD o₁ o₂) = leafCount (Cat.rotO ws o₁ xB) + leafCount (Cat.rotO ws o₂ xD) := rfl
  set u := blockLetter (Cat.plusProgram ws) Q X p with hu
  have hu1 : u.1 = X.leaf := rfl
  have e0 : mergeBack Cat ws fB fD xB xD o₁ o₂ o₅ o₃ o₆ = fun v => mgBackT Cat ws fB fD xB xD o₁ o₂
      (Cat.closeOBack ws o₃ (mgT Cat ws xB xD o₁ o₂) (Cat.rotOBack ws o₅ (mgZ3 Cat ws xB xD o₁ o₂ o₃)
        (Cat.closeOBack ws o₆ (mgZ5 Cat ws xB xD o₁ o₂ o₅ o₃) v))) := rfl
  rw [e0]
  rcases hfx with rfl | rfl
  · simp only [if_true] at hX hl
    have hb : blockLetter (Cat.plusProgram ws) Q (mgInhB Cat ws fx xB o₁ o₂ o₅ fx X) p =
        shiftL (Cat.rotOShift ws o₅) (shiftL (Cat.rotOShift ws o₁) u) := by simp [mgInhB, blockLetter_shiftB, hu]
    rw [hb]
    beta_reduce
    have k1 : (shiftL (Cat.rotOShift ws o₅) (shiftL (Cat.rotOShift ws o₁) u)).1 <
        leafCount (mgZ5 Cat ws xB xD o₁ o₂ o₅ o₃) := by simp only [shiftL]; omega
    rw [closeOBack_lt o₆ _ k1, rotOBack_shift o₅ _ (by simp only [shiftL]; omega),
      closeOBack_lt o₃ _ (by simp only [shiftL]; omega)]
    have e1 : mgBackT Cat ws fx fD xB xD o₁ o₂ (shiftL (Cat.rotOShift ws o₁) u) =
        .content fx (Cat.rotOBack ws o₁ xB (shiftL (Cat.rotOShift ws o₁) u)) := by
      simp only [mgBackT]; rw [if_pos (by simp only [shiftL]; omega)]
    rw [e1, rotOBack_shift o₁ xB (by rw [hu1]; exact hl)]
  · simp only [Ne.symm hne, if_false] at hX hl
    have hb : blockLetter (Cat.plusProgram ws) Q (mgInhB Cat ws fB xB o₁ o₂ o₅ fx X) p =
        shiftL (Cat.rotOShift ws o₅) (shiftL (leafCount (Cat.rotO ws o₁ xB)) (shiftL (Cat.rotOShift ws o₂) u)) := by
      simp [mgInhB, blockLetter_shiftB, hu, Ne.symm hne]
    rw [hb]
    beta_reduce
    have k1 : (shiftL (Cat.rotOShift ws o₅) (shiftL (leafCount (Cat.rotO ws o₁ xB)) (shiftL (Cat.rotOShift ws o₂) u))).1 <
        leafCount (mgZ5 Cat ws xB xD o₁ o₂ o₅ o₃) := by simp only [shiftL]; omega
    rw [closeOBack_lt o₆ _ k1, rotOBack_shift o₅ _ (by simp only [shiftL]; omega),
      closeOBack_lt o₃ _ (by simp only [shiftL]; omega)]
    have e1 : mgBackT Cat ws fB fx xB xD o₁ o₂ (shiftL (leafCount (Cat.rotO ws o₁ xB)) (shiftL (Cat.rotOShift ws o₂) u)) =
        .content fx (Cat.rotOBack ws o₂ xD (shiftL (Cat.rotOShift ws o₂) u)) := by
      simp only [mgBackT]; rw [if_neg (by simp only [shiftL]; omega)]
      simp [unshiftL, shiftL]
    rw [e1, rotOBack_shift o₂ xD (by rw [hu1]; exact hl)]

end SymPlGH.Paper.Section14Record
