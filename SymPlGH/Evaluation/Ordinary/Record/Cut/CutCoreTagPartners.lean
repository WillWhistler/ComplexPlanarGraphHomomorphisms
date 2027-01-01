module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreTagFamilies

/-!
# The partner tags of the strand at the cut

A tag specifies a full opened point, including the two centre choices, and the unit is reversed at a bend
(Lemma 17.27). The inverse grade index is the unique inverse for the index product (`gradeIdxInv_iff`)
and an involution (`gradeIdxInv_involutive`); the partner of a refined tag (`tagSwap`) has the inverse
grade index (`tagSwap_fst`) and the two blocks exchanged (`tagSwap_blocks`), and the partner tags of `A` are the
partners of the refined tags (`cutGyA_iotaA`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

variable {q : ℕ} {P : SymPlGH.GHStatement.Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}

section Grades

variable {Gl : Type} [_root_.Group Gl] {D : ℕ} (gtr : Fin D → Gl) (hgtr : Function.Bijective gtr)

/-- **The inverse grade index is the unique inverse for the index product** when the grades read it as the group law
and the neutral index is a left unit. -/
theorem gradeIdxInv_iff {mulIdx : Fin D → Fin D → Fin D} (hm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t) {t₀ : Fin D}
    (hl : ∀ k, mulIdx t₀ k = k) (h k : Fin D) : mulIdx h k = t₀ ↔ Palette.gradeIdxInv hgtr h = k := by
  obtain ⟨-, hr, huniq⟩ := gradeIdxInv_mulIdx gtr hgtr hm hl
  constructor
  · intro he
    rw [huniq h k he, gradeIdxInv_gradeIdxInv]
  · rintro rfl
    exact hr h

/-- The inverse grade index is an involution. -/
theorem gradeIdxInv_involutive : Function.Involutive (Palette.gradeIdxInv hgtr) := gradeIdxInv_gradeIdxInv gtr hgtr

variable (r : ℕ)

/-- **The partner of a refined tag has the inverse grade index.** -/
theorem tagSwap_fst (w : Fin (D * (r * r))) :
    (finProdFinEquiv.symm (tagSwap gtr hgtr r w)).1 = Palette.gradeIdxInv hgtr (finProdFinEquiv.symm w).1 := by
  simp only [tagSwap, Equiv.symm_apply_apply]

/-- **The partner of a refined tag has the two blocks exchanged.** -/
theorem tagSwap_blocks (w : Fin (D * (r * r))) :
    finProdFinEquiv.symm (finProdFinEquiv.symm (tagSwap gtr hgtr r w)).2 =
      (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).swap := by
  simp only [tagSwap, Equiv.symm_apply_apply]
  rfl

end Grades

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
