module

public import SymPlGH.Evaluation.Odd.Record.FineCutScales

@[expose] public section

attribute [local simp] Function.swap

/-!
# The scale of an opened strand is its number of positions (Lemmas 15.16 and 15.17)

Lemma 15.17 (the exposed row `μ (Π_a ⊗ 1) μ^* = 1 / s`), Lemma 15.16
(`μ := s^(1/2) m_C`, the grades of `C` by the product `G` of the two position groups).

An opened strand is special, `μ μ^* = 1`, and its exposed rows sum over the positions to `μ μ^*`; so the scale `s`
of a strand is the number of its positions (`StrandComponent.card_ι_eq_s`). For two strands on one component the
product of the scales is the number of grades of the host (`CutStrands.card_grades`), the column scalar of the host
is its inverse (`CutStrands.host_σ`), and at a fine cut the Gram scalar of the matching-cut algebra in the regular
reading is `(s_R s_L)⁻¹` (`FineCut.cutAlg_gramScalar`) while the square of the scale of the vacuum product is the
number of grades (`FineCut.vacuum_k_sq_card`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Symmetric

universe u v

section Abstract

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

namespace StrandComponent

variable (K : StrandComponent R)

/-- **The scale of an opened strand is the number of its positions**: the exposed rows `μ (Π_a ⊗ 1) μ^* = s⁻¹`
sum to `μ μ^* = 1`. -/
theorem card_ι_eq_s : Fintype.card K.ι = K.s := by
  have hsum : (∑ a, D.adjoint K.A.mul ≫ (K.proj a ▷ K.A.obj) ≫ K.A.mul) = 𝟙 K.A.obj := by
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← CategoryTheory.sum_whiskerRight, K.sum,
      id_whiskerRight, Category.id_comp, K.A.special]
  simp only [K.exposed, Finset.sum_const, Finset.card_univ] at hsum
  have hne : 𝟙 K.A.obj ≠ 0 := by
    intro h0
    apply K.proj_ne_zero K.vac
    rw [← Category.comp_id (K.proj K.vac), h0, Limits.comp_zero]
  have hs : (K.s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr K.s_pos.ne'
  have h1 : ((Fintype.card K.ι : ℂ) * ((K.s : ℂ))⁻¹ - 1) • 𝟙 K.A.obj = 0 := by
    rw [sub_smul, one_smul, mul_smul, Nat.cast_smul_eq_nsmul, hsum, sub_self]
  have h2 := (smul_eq_zero.mp h1).resolve_right hne
  rw [sub_eq_zero, mul_inv_eq_one₀ hs] at h2
  exact_mod_cast h2

end StrandComponent

namespace CutStrands

variable (K : CutStrands R)
/-- **The number of grades of the host is the product of the two scales.** -/
theorem card_grades : Fintype.card (K.KR.ι × K.KL.ι) = K.KR.s * K.KL.s := by
  rw [Fintype.card_prod, K.KR.card_ι_eq_s, K.KL.card_ι_eq_s]


end CutStrands

end Abstract

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

attribute [local instance] StrandComponent.positionGroup

/-- **The square of the scale of the vacuum product of a fine cut is the number of grades of its host.** -/
theorem vacuum_k_sq_card :
    (c.vacuum.k : ℂ) ^ 2 = (Fintype.card (c.strands.KR.ι × c.strands.KL.ι) : ℂ) := by
  rw [c.vacuum_k_sq, c.strands.card_grades, Nat.cast_mul]

end FineCut

end SymPlGH.Evaluation.Odd.Fine
