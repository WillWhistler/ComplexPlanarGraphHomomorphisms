module

public import SymPlGH.Paper.Section15PairGramState

/-!
# The Gram of the product of the pairs of loops on the pair of two block states

At a cut with crossings and a vacuum `W` whose total-zero pairs pass every object, let `p` and `q` be states of the
host that are loops of grade zero, with the frame laws `p s_g = ζ_g p` and `q s_g = ξ_g q` for the supports
`s_g = m (Λ_(-g) ⊗ Λ_g) m^* η` of the loops of the grades.

* `pairState₂ p q`: the pair `p ⊗ q`, a state of the two host letters; it lies in `J′` (`pairState₂_jUncutRange`);
* `pairState₂_gramPart`: each part `F_h` of the Gram acts on it by `ζ_(-h) ξ_(-h)`;
* `gram_eq_sum_mul`: **if the Gram of (2) on `J′` is `ρ J′` and `p ⊗ q ≠ 0`, then `ρ = Σ_g ζ_g ξ_g`**;
* `pairState₂_ne_zero`: **the pair of two nonzero states natural for both strands is nonzero** when the closed
  arrows natural for both strands are scalars: `p ⊗ q`, followed by `p^* ⊗ q^*`, is the product of the two positive
  scalars `p p^*` and `q q^*`. So every pair of summands occurs, through the grade zero.

Paper: Lemma 15.17(b), Section 15.12, step (5a) (the Gram of the product of the pairs on the part over the summands
`i` and `j` is `g₀² |Γ_i ∩ Γ_j|`; every pair `(i, j)` occurs, through the grade zero).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

variable {K : CutStrands R} {Cr : CutCrossingsCore K} {W : CutVacuumCentre Cr}

/-- The pair `p ⊗ q` of two states of the host, a state of the two host letters. -/
def pairState₂ (p q : 𝟙_ C ⟶ K.hostObj) : 𝟙_ C ⟶ K.hostObj ⊗ K.hostObj :=
  (λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ q)

/-- Restricted to the pair of two loops of grade zero, a grade-diagonal family reads only its grade-zero maps. -/
theorem pairState₂_gradeDiag {p q : 𝟙_ C ⟶ K.hostObj} (hp0 : p ≫ (W.piece 0).loopProjH = p)
    (hq0 : q ≫ (W.piece 0).loopProjH = q) (A B : K.KR.ι × K.KL.ι → (K.hostObj ⟶ K.hostObj)) :
    pairState₂ p q ≫ W.gradeDiag A B = (λ_ (𝟙_ C)).inv ≫ ((p ≫ A 0) ⊗ₘ (q ≫ B 0)) := by
  unfold CutVacuumCentre.gradeDiag pairState₂
  rw [Preadditive.comp_sum, Finset.sum_eq_single 0]
  · rw [Category.assoc, tensorHom_comp_tensorHom_assoc, neg_zero, hp0, hq0, tensorHom_comp_tensorHom]
  · intro k _ hk
    have hk' : -k ≠ 0 := neg_ne_zero.mpr hk
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, loop_zero_piece hp0 k, loop_zero_piece hq0 (-k),
      ite_eq_right hk, ite_eq_right hk', MonoidalPreadditive.zero_tensor, Limits.zero_comp,
      Limits.comp_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The pair of two loops of grade zero lies in the range `J′`.** -/
theorem pairState₂_jUncutRange {p q : 𝟙_ C ⟶ K.hostObj} (hp0 : p ≫ (W.piece 0).loopProjH = p)
    (hq0 : q ≫ (W.piece 0).loopProjH = q) :
    pairState₂ p q ≫ W.jUncutRange = pairState₂ p q := by
  rw [W.jUncutRange_eq_gradeDiag, pairState₂_gradeDiag hp0 hq0]
  simp only [Category.comp_id]
  rfl

/-- **Each part of the Gram acts on the pair of two block states by the product of their frame numbers**:
`F_h (p ⊗ q) = ζ_(-h) ξ_(-h) (p ⊗ q)`. -/
theorem pairState₂_gramPart {p q : 𝟙_ C ⟶ K.hostObj} (hp0 : p ≫ (W.piece 0).loopProjH = p)
    (hq0 : q ≫ (W.piece 0).loopProjH = q) (ζ ξ : K.KR.ι × K.KL.ι → ℂ)
    (hζ : ∀ g, p ≫ stateRMul K.hostMul (W.support g) = ζ g • p)
    (hξ : ∀ g, q ≫ stateRMul K.hostMul (W.support g) = ξ g • q) (h : K.KR.ι × K.KL.ι) :
    pairState₂ p q ≫ W.gramPart h = (ζ (-h) * ξ (-h)) • pairState₂ p q := by
  unfold CutVacuumCentre.gramPart
  rw [pairState₂_gradeDiag hp0 hq0, zero_sub, hζ, hξ, CutStrands.smul_tensor_smul, Linear.comp_smul]
  rfl

/-- **The Gram of the product of the pairs counts the common frame numbers of two block states**: if the Gram of
the product (2) on the range `J′` is `ρ J′` and `p ⊗ q ≠ 0`, then `ρ = Σ_g ζ_g ξ_g`. -/
theorem gram_eq_sum_mul (hP : Cr.PairsPass) {p q : 𝟙_ C ⟶ K.hostObj} (hp0 : p ≫ (W.piece 0).loopProjH = p)
    (hq0 : q ≫ (W.piece 0).loopProjH = q) (hne : pairState₂ p q ≠ 0) (ζ ξ : K.KR.ι × K.KL.ι → ℂ)
    (hζ : ∀ g, p ≫ stateRMul K.hostMul (W.support g) = ζ g • p)
    (hξ : ∀ g, q ≫ stateRMul K.hostMul (W.support g) = ξ g • q) {ρ : ℂ}
    (hgram : W.jUncutRange ≫ D.adjoint Cr.pairMulRaw ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫
      W.jUncutRange = ρ • W.jUncutRange) :
    ρ = ∑ g, ζ g * ξ g := by
  have hsum : W.jUncutRange ≫ D.adjoint Cr.pairMulRaw ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫
      W.jUncutRange = ∑ h, W.gramPart h := by
    calc W.jUncutRange ≫ D.adjoint Cr.pairMulRaw ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫
          W.jUncutRange
        = (W.jUncutRange ≫ D.adjoint Cr.pairMulRaw ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw) ≫
            W.jUncutRange := by simp only [Category.assoc]
      _ = ∑ h, W.gramPart h := by
          rw [W.jGram_split hP, Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun h _ => (W.gramPart_range h).1
  have e := congrArg (pairState₂ p q ≫ ·) (hsum.symm.trans hgram)
  simp only [Preadditive.comp_sum, pairState₂_gramPart hp0 hq0 ζ ξ hζ hξ, Linear.comp_smul,
    pairState₂_jUncutRange hp0 hq0, ← Finset.sum_smul] at e
  have e2 : ((∑ h, ζ (-h) * ξ (-h)) - ρ) • pairState₂ p q = 0 := by rw [sub_smul, e, sub_self]
  have hc : (∑ h, ζ (-h) * ξ (-h)) - ρ = 0 := by
    by_contra hc
    apply hne
    rw [← one_smul ℂ (pairState₂ p q), ← inv_mul_cancel₀ hc, mul_smul, e2, smul_zero]
  have hre : ∑ h, ζ (-h) * ξ (-h) = ∑ g, ζ g * ξ g :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  rw [← hre]
  exact (sub_eq_zero.mp hc).symm

/-- **The pair of two nonzero states natural for both strands is nonzero** when the closed arrows natural for both
strands are scalars: followed by `p^* ⊗ q^*` it is the product of the positive scalars `p p^*` and `q q^*`. -/
theorem pairState₂_ne_zero
    (hscal : ∀ z : 𝟙_ C ⟶ 𝟙_ C, (∀ s, (Cr.Xs s).Natural z) → ∃ a : ℂ, z = a • 𝟙 _)
    {p q : 𝟙_ C ⟶ K.hostObj} (hpn : ∀ s, (Cr.Xs s).Natural p) (hqn : ∀ s, (Cr.Xs s).Natural q)
    (hp : p ≠ 0) (hq : q ≠ 0) : pairState₂ p q ≠ 0 := by
  have scal : ∀ {f : 𝟙_ C ⟶ K.hostObj}, (∀ s, (Cr.Xs s).Natural f) → f ≠ 0 →
      ∃ t : ℂ, t ≠ 0 ∧ f ≫ D.adjoint f = t • 𝟙 _ := by
    intro f hf hf0
    obtain ⟨t, ht⟩ := hscal (f ≫ D.adjoint f) fun s =>
      DetectorPassage.natural_comp (hf s) (DetectorPassage.natural_adjoint (hf s))
    refine ⟨t, fun h0 => hf0 (R.faithful f ?_), ht⟩
    rw [ht, h0, zero_smul, map_zero]
  obtain ⟨t₁, ht₁, h₁⟩ := scal hpn hp
  obtain ⟨t₂, ht₂, h₂⟩ := scal hqn hq
  intro h0
  have e : pairState₂ p q ≫ (D.adjoint p ⊗ₘ D.adjoint q) ≫ (λ_ (𝟙_ C)).hom = (t₁ * t₂) • 𝟙 (𝟙_ C) := by
    unfold pairState₂
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, h₁, h₂, CutStrands.smul_tensor_smul,
      Linear.smul_comp, Linear.comp_smul, MonoidalCategory.id_tensorHom_id, Category.id_comp,
      Iso.inv_hom_id]
  rw [h0, Limits.zero_comp] at e
  have hr := congrArg R.read e
  rw [map_zero, map_smul, R.read_id, smul_eq_mul, mul_one] at hr
  exact mul_ne_zero ht₁ ht₂ hr.symm

end SymPlGH.Paper.Section15
