module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJProduct
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJClosure

/-!
# The range of the comparison code is a module for the product (Lemma 15.17)

Lemma 15.17 (the grade projections, the Z controls and the crossed-commutant projections are
kept by the crossings, so the product restricts to J), Lemma 15.17 (the Frobenius identities hold summand by summand),
Lemma 15.17 (the loop projection is a module map for its range on either side), Section 15 (the
product carries `Π_a ⊗ Π_b` into `Π_(a + b)`).

At a cut with crossings and a vacuum on the range of its vacuum projection, for the product before scaling:

* `CutStrands.fusion_ne`: four grades whose sum is not zero multiply to zero under the total-zero projection;
* `CutCrossingsCore.totalZero_pairMul_left`: the total-zero projection of two host letters is a left module map for the
  product of its range with any pair, when the total-zero pairs of the strands pass in the passing slot;
* `CutVacuumCentre.loops_pairMul_left`: so are the loop projections of the two letters, by the module laws of the loop
  projection (`loopProjH_mul_left`, `loopProjH_mul_right`) and its passages through the host cable;
* `CutVacuumCentre.jUncutRange_pairMul_left`: **the range `J′` is a left module map for the product**:
  `(J′ ⊗ 1) (2) J′ = (J′ ⊗ J′) (2)`, the closure of `J′` as a range of the pair algebra of the braided host.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutStrands

variable (K : CutStrands R)

/-- **Four grades whose sum is not zero multiply to zero under the total-zero projection** (Section 15). -/
theorem fusion_ne (a b c e : K.KR.ι × K.KL.ι) (h : a + b + (c + e) ≠ 0) :
    ((K.hostProj a ⊗ₘ K.hostProj b) ⊗ₘ (K.hostProj c ⊗ₘ K.hostProj e)) ≫ (K.hostMul ⊗ₘ K.hostMul) ≫ K.totalZero =
      0 := by
  have f1 := K.hostProj_fusion a b
  have f2 := K.hostProj_fusion c e
  have hQ : ((K.hostProj a ⊗ₘ K.hostProj b) ⊗ₘ (K.hostProj c ⊗ₘ K.hostProj e)) ≫ (K.hostMul ⊗ₘ K.hostMul) =
      ((K.hostProj a ⊗ₘ K.hostProj b) ≫ K.hostMul ≫ K.hostProj (a + b)) ⊗ₘ
        ((K.hostProj c ⊗ₘ K.hostProj e) ≫ K.hostMul ≫ K.hostProj (c + e)) := by
    rw [tensorHom_comp_tensorHom, f1, f2]
  rw [← Category.assoc, hQ]
  unfold totalZero
  rw [Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [tensorHom_comp_tensorHom]
  simp only [Category.assoc, K.hostProj_comp_ite]
  by_cases hg : a + b = g
  · have hce : c + e ≠ -g := fun h' => h (by rw [h', ← hg]; abel)
    rw [ite_eq_left hg, ite_eq_right hce, Limits.comp_zero, Limits.comp_zero, MonoidalCategory.tensorHom_def,
      MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]
  · rw [ite_eq_right hg, Limits.comp_zero, Limits.comp_zero, MonoidalCategory.tensorHom_def,
      MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]

/-- The identity of two host letters is the sum of the products of their grade projections. -/
theorem id_pair_sum :
    𝟙 (K.hostObj ⊗ K.hostObj) = ∑ h, ∑ h', K.hostProj h ⊗ₘ K.hostProj h' := by
  have hsum : ∑ b, K.hostProj b = 𝟙 K.hostObj := K.host.sum
  rw [← MonoidalCategory.id_tensorHom_id, ← hsum, CategoryTheory.sum_tensor]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [CategoryTheory.tensor_sum]

end CutStrands

namespace CutCrossingsCore

variable {K : CutStrands R} (Cr : CutCrossingsCore K)

/-- **The total-zero projection is a left module map for the product** with any pair, given that the total-zero
pairs of the strands pass in the passing slot: `(T₀ ⊗ 1) (2) T₀ = (T₀ ⊗ T₀) (2)`. -/
theorem totalZero_pairMul_left (hP : Cr.PairsPass) :
    (K.totalZero ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw ≫ K.totalZero =
      (K.totalZero ⊗ₘ K.totalZero) ≫ Cr.pairMulRaw := by
  have hcab : ∀ h : K.KR.ι × K.KL.ι, (K.totalZero ⊗ₘ K.hostProj h) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (K.hostProj h ⊗ₘ K.totalZero) := by
    intro h
    rw [MonoidalCategory.tensorHom_def, Category.assoc, Cr.hostProj_passed3, ← Category.assoc,
      Cr.totalZero_cable3 hP, Category.assoc, ← MonoidalCategory.tensorHom_def']
  have hterm : ∀ h h' : K.KR.ι × K.KL.ι, (K.totalZero ⊗ₘ (K.hostProj h ⊗ₘ K.hostProj h')) ≫ Cr.pairMulRaw ≫
      K.totalZero = if h' = -h then (K.totalZero ⊗ₘ (K.hostProj h ⊗ₘ K.hostProj h')) ≫ Cr.pairMulRaw else 0 := by
    intro h h'
    rw [Cr.pairMulRaw_eq]
    simp only [Category.assoc]
    rw [reassoc_of% (Cr.pairRoute_natural _ _ _ _ _ (hcab h))]
    split_ifs with hh
    · rw [reassoc_of% (Cr.pairRoute_natural _ _ _ _ _ (hcab h))]
      congr 1
      unfold CutStrands.totalZero
      rw [K.routeOut_sum, Preadditive.sum_comp, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [K.routeOut_tensor]
      exact K.fusion_totalZero h a (-a) h' (by rw [hh]; abel)
    · have hz : K.routeOut (K.hostProj h) K.totalZero (K.hostProj h') ≫ (K.hostMul ⊗ₘ K.hostMul) ≫ K.totalZero =
          0 := by
        unfold CutStrands.totalZero
        rw [K.routeOut_sum, Preadditive.sum_comp]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [K.routeOut_tensor]
        exact K.fusion_ne h a (-a) h' (fun e => hh (by
          have e' : h' = -h := by
            have : h + h' = 0 := by rw [← e]; abel
            exact eq_neg_of_add_eq_zero_right this
          exact e'))
      rw [hz, Limits.comp_zero]
  have hsum : K.totalZero ⊗ₘ K.totalZero = ∑ h, K.totalZero ⊗ₘ (K.hostProj h ⊗ₘ K.hostProj (-h)) := by
    conv_lhs => rw [show K.totalZero = ∑ g, K.hostProj g ⊗ₘ K.hostProj (-g) from rfl]
    rw [CategoryTheory.tensor_sum]
    rfl
  rw [K.id_pair_sum, CategoryTheory.tensor_sum, Preadditive.sum_comp, hsum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [CategoryTheory.tensor_sum, Preadditive.sum_comp]
  simp only [hterm]
  rw [Finset.sum_ite_eq' Finset.univ (-h), ite_eq_left (Finset.mem_univ _)]

end CutCrossingsCore

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- **The loop projections of two host letters are a left module map for the product** with any pair:
`((Λ ⊗ Λ) ⊗ 1) (2) (Λ ⊗ Λ) = ((Λ ⊗ Λ) ⊗ (Λ ⊗ Λ)) (2)`, by the module laws of the loop projection on either side
and its passages through the host cable. -/
theorem loops_pairMul_left :
    ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw ≫
        (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) =
      ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫ Cr.pairMulRaw := by
  have hcab : ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ 𝟙 K.hostObj) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (𝟙 K.hostObj ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) := by
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, W.loopPair_cable3]
  have hR : ((𝟙 K.hostObj ⊗ₘ W.whole.loopProjH) ≫ K.hostMul) ≫ W.whole.loopProjH =
      (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ≫ K.hostMul := by
    have hΛ : (W.V.e ⊗ₘ W.whole.loopProjH) ≫ K.hostMul =
        (W.V.e ⊗ₘ W.whole.loopProjH) ≫ Cr.hostCable ≫ K.hostMul :=
      (W.bimodule_comp_loopProjH_eq_iff W.hostCut_id W.whole.loopProjH (Category.comp_id _)).mp
        W.whole.loopProjH_idem
    rw [MonoidalCategory.id_tensorHom, W.loopProjH_mul_right W.whole.loopProjH hΛ, ← Category.assoc,
      ← MonoidalCategory.tensorHom_def]
  have hL : ((W.whole.loopProjH ⊗ₘ 𝟙 K.hostObj) ≫ K.hostMul) ≫ W.whole.loopProjH =
      (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ≫ K.hostMul := by
    rw [MonoidalCategory.tensorHom_id, W.loopProjH_mul_left W.whole.loopProjH W.whole.loopProjH_idem,
      ← Category.assoc, ← MonoidalCategory.tensorHom_def']
  have hnat := Cr.pairRoute_natural _ _ _ (𝟙 K.hostObj) _ hcab
  rw [K.routeOut_tensor] at hnat
  calc ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw ≫
        (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)
      = (((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (𝟙 K.hostObj ⊗ₘ 𝟙 K.hostObj)) ≫ Cr.pairRoute) ≫
          (K.hostMul ⊗ₘ K.hostMul) ≫ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) := by
        rw [MonoidalCategory.id_tensorHom_id, Cr.pairMulRaw_eq]
        simp only [Category.assoc]
    _ = Cr.pairRoute ≫ (((𝟙 K.hostObj ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ 𝟙 K.hostObj)) ≫
          (K.hostMul ⊗ₘ K.hostMul)) ≫ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) := by
        rw [hnat]
        simp only [Category.assoc]
    _ = Cr.pairRoute ≫ (((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫
          (K.hostMul ⊗ₘ K.hostMul)) := by
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hR, hL, ← tensorHom_comp_tensorHom]
    _ = ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫ Cr.pairMulRaw := by
        rw [Cr.pairMulRaw_eq, ← Category.assoc, ← W.loops_route, Category.assoc]

/-- **The range `J′` is a left module map for the product** (Lemma 15.17): `(J′ ⊗ 1) (2) J′ = (J′ ⊗ J′) (2)`,
given that the total-zero pairs of the strands pass in the passing slot. -/
theorem jUncutRange_pairMul_left (hP : Cr.PairsPass) :
    (W.jUncutRange ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw ≫ W.jUncutRange =
      (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw := by
  have hJ : W.jUncutRange = K.totalZero ≫ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) := by
    unfold jUncutRange
    rw [W.loopPair_comm_totalZero]
  have hJ' : W.jUncutRange = (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ≫ K.totalZero := rfl
  have hPL : W.jUncutRange ⊗ₘ W.jUncutRange =
      ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫
        (K.totalZero ⊗ₘ K.totalZero) := by
    rw [hJ', tensorHom_comp_tensorHom]
  have e1 : W.jUncutRange ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj) =
      (K.totalZero ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫
        ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id, hJ]
  have e3 : (K.totalZero ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫
      ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) =
      ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫
        (K.totalZero ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
      W.loopPair_comm_totalZero]
  calc (W.jUncutRange ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw ≫ W.jUncutRange
      = (K.totalZero ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫
          (((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw ≫
            (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫ K.totalZero := by
        rw [e1, hJ']
        simp only [Category.assoc]
    _ = (K.totalZero ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫
          ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫
            Cr.pairMulRaw ≫ K.totalZero := by
        rw [W.loops_pairMul_left]
        simp only [Category.assoc]
    _ = ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫
          (K.totalZero ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw ≫ K.totalZero := by
        rw [reassoc_of% e3]
    _ = (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw := by
        rw [Cr.totalZero_pairMul_left hP, hPL, Category.assoc]

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
