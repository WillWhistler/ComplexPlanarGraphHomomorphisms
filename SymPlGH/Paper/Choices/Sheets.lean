module

public import SymPlGH.Paper.Choices.OpenTensor
public import SymPlGH.Paper.Statement.Gadget
public import SymPlGH.Paper.Statement.Reindex

/-!
# Sheets at different words, and renumbered sheets

Section 47: the sheets of any two runs have finite raw type simultaneously. Within one presentation
the moments at the word `s` are the
moments at the zero word times the sign `(-1)^{b(d)·s}`, a nonzero factor
independent of the core label, so the sheets at any two pairs of words have
finite raw type together (`GridPresentation.sortedFRT_sheet_word_iff`,
`GridPresentation.ordinaryFRT_ordinarySheet_word_iff`). Finite raw type
does not depend on the numbering of the colours (`sortedFRT_submatrix_iff`,
`ordinaryFRT_submatrix_iff`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Choices

open SymPlGH.Structure SymPlGH.FiniteType
open scoped BigOperators

variable {l r : ℕ}

/-- The sign character of the words never vanishes. -/
theorem wordSign_ne_zero {E : Type} [Fintype E] (b s : E → Bool) : wordSign b s ≠ 0 := by
  unfold wordSign
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split_ifs <;> norm_num

/-- At one degree the moments at two words differ by one nonzero factor. -/
theorem momentLaw_word_ratio {n : ℕ} {C E : Type} [Fintype E] {core : Fin n → C}
    {word : Fin n → E → Bool} {θ : Fin n → ℂ} (law : MomentLaw core word θ) (s s' : E → Bool)
    (d : ℕ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ a, labelMoment core word θ a s' d =
      κ * labelMoment core word θ a s d := by
  obtain ⟨b, hb⟩ := law d
  refine ⟨wordSign b s' / wordSign b s,
    div_ne_zero (wordSign_ne_zero b s') (wordSign_ne_zero b s), fun a => ?_⟩
  rw [hb a s', hb a s]
  have := wordSign_ne_zero b s
  field_simp

/-- **The sheets of one presentation at any two pairs of words** have sorted
finite raw type together (Section 47). -/
theorem _root_.SymPlGH.Structure.GridPresentation.sortedFRT_sheet_word_iff
    {D : Fin l → Fin r → ℂ} (G : GridPresentation D) (s u s' u' : G.Axis → Bool) :
    SortedFRT (G.sheet s u) ↔ SortedFRT (G.sheet s' u') :=
  G.sortedFRT_sheet_iff G (Equiv.refl _) (fun _ _ => rfl) s u s' u'
    (momentLaw_word_ratio G.leftMoment s s') (momentLaw_word_ratio G.rightMoment u u')

/-- **The ordinary sheets of one ordinary presentation at any two words**
have ordinary finite raw type together (Section 47). -/
theorem _root_.SymPlGH.Structure.GridPresentation.ordinaryFRT_ordinarySheet_word_iff
    {D : Fin l → Fin l → ℂ} (G : GridPresentation D) (hG : G.IsOrdinary)
    (s s' : G.Axis → Bool) :
    OrdinaryFRT (G.ordinarySheet s) ↔ OrdinaryFRT (G.ordinarySheet s') :=
  G.ordinaryFRT_ordinarySheet_iff G hG hG (Equiv.refl _) (fun _ _ => rfl) s s'
    (momentLaw_word_ratio G.leftMoment s s')

/-- Sorted finite raw type does not depend on the numbering of the colours. -/
theorem sortedFRT_submatrix_iff {K L R L' R' : Type} [Field K] [Fintype L] [Fintype R]
    [Fintype L'] [Fintype R'] (B : Matrix L R K) (eL : L' ≃ L) (eR : R' ≃ R) :
    SortedFRT (B.submatrix eL eR) ↔ SortedFRT B := by
  rw [← SymPlGH.Paper.finiteTypeBlock_iff_sortedFRT,
    ← SymPlGH.Paper.finiteTypeBlock_iff_sortedFRT]
  exact SymPlGH.Paper.finiteTypeBlock_submatrix B eL eR

/-- Ordinary finite raw type does not depend on the numbering of the colours. -/
theorem ordinaryFRT_submatrix_iff {K C C' : Type} [Field K] [Fintype C] [Fintype C']
    (M : Matrix C C K) (e : C' ≃ C) : OrdinaryFRT (M.submatrix e e) ↔ OrdinaryFRT M := by
  rw [← SymPlGH.Paper.finiteType_iff_ordinaryFRT, ← SymPlGH.Paper.finiteType_iff_ordinaryFRT]
  exact SymPlGH.Paper.finiteType_submatrix M e

end SymPlGH.Paper.Choices
