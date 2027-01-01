module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupTrace

/-!
# The runs of an expression followed by a part without joins

A closing (`capStepM`) and a placing of a cup (`cupStepM`) follow an expression `E` by a part `Q` that has no joins
of its own: the identities around a bend. The joins of the composite are those of `E` and, letter by letter, a letter
of the target of `E` with the letter at its place in the source of `Q` (`runJoins_comp_free`). The joins of an
expression lie on its leaves (`runJoins_lt`). A run of `E` that meets no letter of its target is a run of the
composite (`runLinked_comp_free_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section CompRight

variable {n : ℕ} {S : CouponSignature n} (W : WordProgram)

/-- The letters of the target of an expression lie on its leaves. -/
theorem runTgt_bound : ∀ (c : CExpr S) (o : ℕ), ∀ vb ∈ runTgt W c o, vb.1.1 < o + leafCount c
  | .comp f g, o, vb, h => by
      simp only [runTgt] at h; have := runTgt_bound g _ vb h; simp only [leafCount]; omega
  | .tensor f g, o, vb, h => by
      simp only [runTgt, List.mem_append] at h
      simp only [leafCount]
      rcases h with h | h
      · have := runTgt_bound f o vb h; omega
      · have := runTgt_bound g _ vb h; omega
  | .occ _, o, vb, h => by simp [runTgt] at h; obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
  | .read _, o, vb, h => by simp [runTgt] at h; subst h; simp [leafCount]
  | .select _, o, vb, h => by simp [runTgt] at h; obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
  | .table _ _ _, o, vb, h => by simp [runTgt] at h; obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
  | .identity _, o, vb, h => by simp [runTgt, lettersAt] at h; obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
  | .cup _, o, vb, h => by
      simp [runTgt, lettersAt] at h
      rcases h with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ <;> simp [leafCount]
  | .cap _, o, vb, h => by simp [runTgt] at h

/-- The letters of the source of an expression lie on its leaves. -/
theorem runSrc_bound : ∀ (c : CExpr S) (o : ℕ), ∀ vb ∈ runSrc W c o, vb.1.1 < o + leafCount c
  | .comp f g, o, vb, h => by
      simp only [runSrc] at h; have := runSrc_bound f o vb h; simp only [leafCount]; omega
  | .tensor f g, o, vb, h => by
      simp only [runSrc, List.mem_append] at h
      simp only [leafCount]
      rcases h with h | h
      · have := runSrc_bound f o vb h; omega
      · have := runSrc_bound g _ vb h; omega
  | .occ _, o, vb, h => by simp [runSrc, lettersAt] at h; obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
  | .read _, o, vb, h => by simp [runSrc, lettersAt] at h; subst h; simp [leafCount]
  | .select _, o, vb, h => by simp [runSrc, lettersAt] at h; obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
  | .table _ _ _, o, vb, h => by simp [runSrc, lettersAt] at h; obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
  | .identity _, o, vb, h => by simp [runSrc, lettersAt] at h; obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
  | .cup _, o, vb, h => by simp [runSrc] at h
  | .cap _, o, vb, h => by
      simp [runSrc, lettersAt] at h
      rcases h with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ <;> simp [leafCount]

/-- **The joins of an expression lie on its leaves.** -/
theorem runJoins_lt : ∀ (c : CExpr S) (o : ℕ) (x y : ℕ × ℕ) (φ : Bool), RunJoins W c o x y φ →
    x.1 < o + leafCount c ∧ y.1 < o + leafCount c
  | .read _, _, _, _, _, h => by
      obtain ⟨rfl, rfl, -⟩ := h; simp [leafCount]
  | .select _, _, _, _, _, h => by
      obtain ⟨j, -, rfl, rfl, -⟩ := h; simp [leafCount]
  | .table _ _ _, _, _, _, _, h => by
      obtain ⟨j, -, rfl, rfl, -⟩ := h; simp [leafCount]
  | .occ _, _, _, _, _, h => h.elim
  | .identity _, _, _, _, _, h => h.elim
  | .cup _, _, _, _, _, h => h.elim
  | .cap _, _, _, _, _, h => h.elim
  | .comp f g, o, x, y, φ, h => by
      simp only [leafCount]
      rcases h with h | h | ⟨k, a, b, hx, hy, -⟩
      · have := runJoins_lt f o x y φ h; omega
      · have := runJoins_lt g _ x y φ h; omega
      · have l1 := runTgt_bound W f o _ (List.mem_of_getElem? hx)
        have l2 := runSrc_bound W g _ _ (List.mem_of_getElem? hy)
        simp only at l1 l2; omega
  | .tensor f g, o, x, y, φ, h => by
      simp only [leafCount]
      rcases h with h | h
      · have := runJoins_lt f o x y φ h; omega
      · have := runJoins_lt g _ x y φ h; omega

end CompRight

end SymPlGH.Paper.Section14Record
