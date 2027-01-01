module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJGramSplit

/-!
# The Gram of the product of the pairs of loops, read on the pair of a block state

At a cut with crossings and a vacuum `W` whose total-zero pairs pass every object, the Gram of the product (2) of the
pairs of loops on the range `J′` is the sum over the grades `h` of the parts `F_h` (`CutVacuumCentre.jGram_split`).
Let `p` be a state of the host that is a nonzero idempotent loop of grade zero, with the frame law in the form
`p s_g = ζ_g p` for the supports `s_g = m (Λ_(-g) ⊗ Λ_g) m^* η` of the loops of the grades.

* `pairState p`: the pair `p ⊗ p`, a state of the two host letters; it lies in `J′` (`pairState_jUncutRange`) and it
  is nonzero (`pairState_ne_zero`), since the host product carries it to `p`;
* `pairState_gramPart`: each part `F_h` acts on it by `ζ_(-h)²`;
* `gram_eq_sum_sq`: **if the Gram of (2) on `J′` is `ρ J′`, then `ρ = Σ_g ζ_g²`**;
* `jMul_gram_eq_sum_sq`: for the product `ν = d_B k² (J′ ⊗ J′)(2)J′` of the comparison code with the Gram `n J′`,
  `n = (d_B k²)² Σ_g ζ_g²`.

Paper: Lemma 15.17(b), Section 15.12, step (5a) (the Gram of the product of the pairs of loops on the part over a
summand counts the grades with a loop there, by the frame law).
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

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- The pair `p ⊗ p` of a state of the host, a state of the two host letters. -/
def pairState (p : 𝟙_ C ⟶ K.hostObj) : 𝟙_ C ⟶ K.hostObj ⊗ K.hostObj :=
  (λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ p)

variable {W}

/-- A loop of grade zero is killed by the loop projections of the other grades. -/
theorem loop_zero_piece {p : 𝟙_ C ⟶ K.hostObj} (hp0 : p ≫ (W.piece 0).loopProjH = p)
    (k : K.KR.ι × K.KL.ι) : p ≫ (W.piece k).loopProjH = if k = 0 then p else 0 := by
  rw [← hp0, Category.assoc, W.piece_loopProjH_orth]
  by_cases hk : k = 0
  · subst hk
    simp only [ite_true, hp0]
  · simp only [Ne.symm hk, hk, ite_false, Limits.comp_zero]

/-- Restricted to the pair of a loop of grade zero, a grade-diagonal family reads only its grade-zero maps. -/
theorem pairState_gradeDiag {p : 𝟙_ C ⟶ K.hostObj} (hp0 : p ≫ (W.piece 0).loopProjH = p)
    (A B : K.KR.ι × K.KL.ι → (K.hostObj ⟶ K.hostObj)) :
    pairState p ≫ W.gradeDiag A B = (λ_ (𝟙_ C)).inv ≫ ((p ≫ A 0) ⊗ₘ (p ≫ B 0)) := by
  unfold CutVacuumCentre.gradeDiag pairState
  rw [Preadditive.comp_sum, Finset.sum_eq_single 0]
  · rw [Category.assoc, tensorHom_comp_tensorHom_assoc, neg_zero, hp0, tensorHom_comp_tensorHom]
  · intro k _ hk
    have hk' : -k ≠ 0 := neg_ne_zero.mpr hk
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, loop_zero_piece hp0 k, loop_zero_piece hp0 (-k),
      ite_eq_right hk, ite_eq_right hk', MonoidalPreadditive.zero_tensor, Limits.zero_comp,
      Limits.comp_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The pair of a loop of grade zero lies in the range `J′`.** -/
theorem pairState_jUncutRange {p : 𝟙_ C ⟶ K.hostObj} (hp0 : p ≫ (W.piece 0).loopProjH = p) :
    pairState p ≫ W.jUncutRange = pairState p := by
  rw [W.jUncutRange_eq_gradeDiag, pairState_gradeDiag hp0]
  simp only [Category.comp_id]
  rfl

/-- **The pair of a nonzero idempotent state is nonzero**: the host product carries it to the state. -/
theorem pairState_ne_zero {p : 𝟙_ C ⟶ K.hostObj} (hpp : p ≫ stateRMul K.hostMul p = p) (hp : p ≠ 0) :
    pairState p ≠ 0 := by
  intro h
  apply hp
  rw [← hpp, state_rmul_eq]
  have e : (λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ p) ≫ K.hostMul = pairState p ≫ K.hostMul := by
    unfold pairState; rw [Category.assoc]
  rw [e, h, Limits.zero_comp]

/-- **Each part of the Gram acts on the pair of a block state by the square of its frame number**: with
`p s_g = ζ_g p`, `F_h (p ⊗ p) = ζ_(-h)² (p ⊗ p)`. -/
theorem pairState_gramPart {p : 𝟙_ C ⟶ K.hostObj} (hp0 : p ≫ (W.piece 0).loopProjH = p) (ζ : K.KR.ι × K.KL.ι → ℂ)
    (hζ : ∀ g, p ≫ stateRMul K.hostMul (W.support g) = ζ g • p) (h : K.KR.ι × K.KL.ι) :
    pairState p ≫ W.gramPart h = (ζ (-h) ^ 2) • pairState p := by
  unfold CutVacuumCentre.gramPart
  rw [pairState_gradeDiag hp0, zero_sub, hζ, CutStrands.smul_tensor_smul, Linear.comp_smul, sq]
  rfl

/-- **The Gram of the product of the pairs counts the frame numbers of a block state**: if the Gram of the product
(2) on the range `J′` is `ρ J′`, then `ρ = Σ_g ζ_g²` for every nonzero idempotent loop `p` of grade zero with the
frame law `p s_g = ζ_g p`. -/
theorem gram_eq_sum_sq (hP : Cr.PairsPass) {p : 𝟙_ C ⟶ K.hostObj} (hp0 : p ≫ (W.piece 0).loopProjH = p)
    (hpp : p ≫ stateRMul K.hostMul p = p) (hp : p ≠ 0) (ζ : K.KR.ι × K.KL.ι → ℂ)
    (hζ : ∀ g, p ≫ stateRMul K.hostMul (W.support g) = ζ g • p) {ρ : ℂ}
    (hgram : W.jUncutRange ≫ D.adjoint Cr.pairMulRaw ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫
      W.jUncutRange = ρ • W.jUncutRange) :
    ρ = ∑ g, ζ g ^ 2 := by
  have hsum : W.jUncutRange ≫ D.adjoint Cr.pairMulRaw ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫
      W.jUncutRange = ∑ h, W.gramPart h := by
    calc W.jUncutRange ≫ D.adjoint Cr.pairMulRaw ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫
          W.jUncutRange
        = (W.jUncutRange ≫ D.adjoint Cr.pairMulRaw ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw) ≫
            W.jUncutRange := by simp only [Category.assoc]
      _ = ∑ h, W.gramPart h := by
          rw [W.jGram_split hP, Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun h _ => (W.gramPart_range h).1
  have e := congrArg (pairState p ≫ ·) (hsum.symm.trans hgram)
  simp only [Preadditive.comp_sum, pairState_gramPart hp0 ζ hζ, Linear.comp_smul,
    pairState_jUncutRange hp0, ← Finset.sum_smul] at e
  have e2 : ((∑ h, ζ (-h) ^ 2) - ρ) • pairState p = 0 := by rw [sub_smul, e, sub_self]
  have hne := pairState_ne_zero hpp hp
  have hc : (∑ h, ζ (-h) ^ 2) - ρ = 0 := by
    by_contra hc
    apply hne
    rw [← one_smul ℂ (pairState p), ← inv_mul_cancel₀ hc, mul_smul, e2, smul_zero]
  have hre : ∑ h, ζ (-h) ^ 2 = ∑ g, ζ g ^ 2 :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  rw [← hre]
  exact (sub_eq_zero.mp hc).symm

/-- **The number of the comparison code from the frame numbers of a block state**: if the product
`ν = d_B k² (J′ ⊗ J′)(2)J′` has the Gram `ν ν^* = n J′`, then `n = (d_B k²)² Σ_g ζ_g²`. -/
theorem jMul_gram_eq_sum_sq (hP : Cr.PairsPass) {p : 𝟙_ C ⟶ K.hostObj} (hp0 : p ≫ (W.piece 0).loopProjH = p)
    (hpp : p ≫ stateRMul K.hostMul p = p) (hp : p ≠ 0) (ζ : K.KR.ι × K.KL.ι → ℂ)
    (hζ : ∀ g, p ≫ stateRMul K.hostMul (W.support g) = ζ g • p) {n : ℂ}
    (hn : D.adjoint W.jMul ≫ W.jMul = n • W.jUncutRange) :
    n = ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2 * ∑ g, ζ g ^ 2 := by
  set c : ℂ := (W.V.dB : ℂ) * (W.k : ℂ) ^ 2 with hcdef
  have hk : (W.k : ℂ) ≠ 0 := fun h0 => by
    have h1 := W.k_mul
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hc0 : c ≠ 0 := mul_ne_zero (RangeCentre.dB_ne_zero (B := W.V)) (pow_ne_zero 2 hk)
  have hcc : (starRingEnd ℂ) c = c := by
    rw [hcdef, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_ofReal]
  have hraw : D.adjoint ((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange) ≫
      (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange = (n / c ^ 2) • W.jUncutRange := by
    have e : D.adjoint W.jMul ≫ W.jMul = (c ^ 2) •
        (D.adjoint ((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange) ≫
          (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange) := by
      unfold CutVacuumCentre.jMul
      rw [LinearMap.map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, smul_smul, hcc]
      congr 1
      rw [hcdef]
      ring
    rw [e] at hn
    rw [← one_smul ℂ (D.adjoint ((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange) ≫
          (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange),
      ← inv_mul_cancel₀ (pow_ne_zero 2 hc0), mul_smul, hn, smul_smul, div_eq_inv_mul]
  have hgram : W.jUncutRange ≫ D.adjoint Cr.pairMulRaw ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫
      W.jUncutRange = (n / c ^ 2) • W.jUncutRange := by
    rw [← hraw, D.adjoint_comp, D.adjoint_comp, adjoint_tensorHom', W.jUncutRange_adjoint]
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, W.jUncutRange_idem]
  have h := gram_eq_sum_sq hP hp0 hpp hp ζ hζ hgram
  rw [← h, mul_div_cancel₀ _ (pow_ne_zero 2 hc0)]

end SymPlGH.Paper.Section15
