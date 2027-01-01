module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCross

/-!
# The product restricts to the comparison range (Lemma 15.17)

Lemma 15.17 (the grade projections, the Z controls and the crossed-commutant projections
are kept by the crossings, so the product restricts to J), Lemma 15.17 (on a product of equalizing inputs move the
vacuum strand past the first and then the second; this proves closure), Section 15 (the product
carries `Π_a ⊗ Π_b` into `Π_(a + b)`).

At a cut with crossings and a vacuum on the range of its vacuum projection, for the product before scaling, the
pair `(x₁, y₁)` passing the third letter `x₂` by `hostCable3` and the host products of `x₂' x₁'` and `y₁' y₂`:

* `CutCrossingsCore.pairRoute`, `pairMulRaw_eq`, `pairRoute_natural`: the rerouting `(x₁ y₁)(x₂ y₂) ↦ (x₂' x₁')(y₁' y₂)`
  before the two products, and its naturality for maps of the passing pair and of the two letters `x₂`, `y₂` that the
  cable carries;
* `CutVacuumCentre.loops_route`, `CutVacuumCentre.loops_pairMul`: the loop projections on the four letters are kept by
  the rerouting (`loopPair_cable3`, `loopProjH_passed3`) and by the products (`loopProjH_mul`);
* `CutStrands.fusion_totalZero`, `CutCrossingsCore.totalZero_pairMul`: four grades of total zero multiply into the
  total-zero pair (Section 15), so the total-zero projections of the two pairs are kept by the product when the
  total-zero pairs of the strands pass in the passing slot (`PairsPass`);
* `CutVacuumCentre.jUncutRange_pairMul`, `CutVacuumCentre.jMul_eq`: **the product of two elements of the range lies
  in the range**; `CutVacuumCentre.jMul_assoc`: the product of the comparison code is associative.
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

/-- **Four grades of total zero multiply into the total-zero pair** (Section 15). -/
theorem fusion_totalZero (a b c e : K.KR.ι × K.KL.ι) (h : a + b + (c + e) = 0) :
    ((K.hostProj a ⊗ₘ K.hostProj b) ⊗ₘ (K.hostProj c ⊗ₘ K.hostProj e)) ≫ (K.hostMul ⊗ₘ K.hostMul) ≫ K.totalZero =
      ((K.hostProj a ⊗ₘ K.hostProj b) ⊗ₘ (K.hostProj c ⊗ₘ K.hostProj e)) ≫ (K.hostMul ⊗ₘ K.hostMul) := by
  have hce : c + e = -(a + b) := eq_neg_of_add_eq_zero_right h
  have f1 := K.hostProj_fusion a b
  have f2 := K.hostProj_fusion c e
  rw [hce] at f2
  have hQ : ((K.hostProj a ⊗ₘ K.hostProj b) ⊗ₘ (K.hostProj c ⊗ₘ K.hostProj e)) ≫ (K.hostMul ⊗ₘ K.hostMul) =
      ((K.hostProj a ⊗ₘ K.hostProj b) ≫ K.hostMul ≫ K.hostProj (a + b)) ⊗ₘ
        ((K.hostProj c ⊗ₘ K.hostProj e) ≫ K.hostMul ≫ K.hostProj (-(a + b))) := by
    rw [tensorHom_comp_tensorHom, f1, f2]
  have hT : (((K.hostProj a ⊗ₘ K.hostProj b) ≫ K.hostMul ≫ K.hostProj (a + b)) ⊗ₘ
      ((K.hostProj c ⊗ₘ K.hostProj e) ≫ K.hostMul ≫ K.hostProj (-(a + b)))) ≫ K.totalZero =
      ((K.hostProj a ⊗ₘ K.hostProj b) ≫ K.hostMul ≫ K.hostProj (a + b)) ⊗ₘ
        ((K.hostProj c ⊗ₘ K.hostProj e) ≫ K.hostMul ≫ K.hostProj (-(a + b))) := by
    unfold totalZero
    rw [Preadditive.comp_sum, Finset.sum_eq_single (a + b)]
    · rw [tensorHom_comp_tensorHom]
      simp only [Category.assoc, K.hostProj_comp_ite, ite_true]
    · intro g _ hg
      rw [tensorHom_comp_tensorHom]
      simp only [Category.assoc, K.hostProj_comp_ite, ite_eq_right (Ne.symm hg), Limits.comp_zero]
      rw [MonoidalCategory.tensorHom_def, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  rw [← Category.assoc, hQ, hT]

/-- The map on the rerouted letters: `g₃` on `x₂'`, `P'` on `(x₁', y₁')` and `f₄` on `y₂`. -/
def routeOut (g₃ : K.hostObj ⟶ K.hostObj) (P' : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj)
    (f₄ : K.hostObj ⟶ K.hostObj) :
    (K.hostObj ⊗ K.hostObj) ⊗ (K.hostObj ⊗ K.hostObj) ⟶ (K.hostObj ⊗ K.hostObj) ⊗ (K.hostObj ⊗ K.hostObj) :=
  (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).hom ≫
    (g₃ ⊗ₘ ((α_ K.hostObj K.hostObj K.hostObj).inv ≫ (P' ⊗ₘ f₄) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom)) ≫
    (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv

/-- On four tensor products of maps, the map on the rerouted letters is the tensor in the new order. -/
theorem routeOut_tensor (f₁ f₂ g₃ f₄ : K.hostObj ⟶ K.hostObj) :
    K.routeOut g₃ (f₁ ⊗ₘ f₂) f₄ = (g₃ ⊗ₘ f₁) ⊗ₘ (f₂ ⊗ₘ f₄) := by
  unfold CutStrands.routeOut
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- The map on the rerouted letters is additive in the map of the middle pair. -/
theorem routeOut_sum {ι : Type*} (s : Finset ι) (g₃ f₄ : K.hostObj ⟶ K.hostObj)
    (P' : ι → (K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj)) :
    K.routeOut g₃ (∑ i ∈ s, P' i) f₄ = ∑ i ∈ s, K.routeOut g₃ (P' i) f₄ := by
  unfold CutStrands.routeOut
  rw [CategoryTheory.sum_tensor, Preadditive.sum_comp, Preadditive.comp_sum, CategoryTheory.tensor_sum,
    Preadditive.sum_comp, Preadditive.comp_sum]

end CutStrands

namespace CutCrossingsCore

variable {K : CutStrands R} (Cr : CutCrossingsCore K)

/-- **The rerouting of two pairs before the two products that make up the product of `J`**: the pair `(x₁, y₁)` passes
`x₂`, and the letters are regrouped as `(x₂' x₁')(y₁' y₂)`. -/
def pairRoute :
    (K.hostObj ⊗ K.hostObj) ⊗ (K.hostObj ⊗ K.hostObj) ⟶ (K.hostObj ⊗ K.hostObj) ⊗ (K.hostObj ⊗ K.hostObj) :=
  (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).inv ≫ (Cr.hostCable3 ▷ K.hostObj) ≫
    (α_ K.hostObj (K.hostObj ⊗ K.hostObj) K.hostObj).hom ≫ (K.hostObj ◁ (α_ K.hostObj K.hostObj K.hostObj).hom) ≫
    (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv

/-- The raw pair product is the pair route followed by the square of the host multiplication. -/
theorem pairMulRaw_eq : Cr.pairMulRaw = Cr.pairRoute ≫ (K.hostMul ⊗ₘ K.hostMul) := by
  unfold pairMulRaw pairRoute
  simp only [Category.assoc]

/-- **The rerouting is natural** for maps of the passing pair and of the passed letter that the cable carries, and
for a map of the last letter. -/
theorem pairRoute_natural (P P' : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj) (f₃ f₄ g₃ : K.hostObj ⟶ K.hostObj)
    (h : (P ⊗ₘ f₃) ≫ Cr.hostCable3 = Cr.hostCable3 ≫ (g₃ ⊗ₘ P')) :
    (P ⊗ₘ (f₃ ⊗ₘ f₄)) ≫ Cr.pairRoute = Cr.pairRoute ≫ K.routeOut g₃ P' f₄ := by
  have s1 : (P ⊗ₘ (f₃ ⊗ₘ f₄)) ≫ (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).inv =
      (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).inv ≫ ((P ⊗ₘ f₃) ⊗ₘ f₄) :=
    associator_inv_naturality P f₃ f₄
  have s2 : ((P ⊗ₘ f₃) ⊗ₘ f₄) ≫ (Cr.hostCable3 ▷ K.hostObj) =
      (Cr.hostCable3 ▷ K.hostObj) ≫ ((g₃ ⊗ₘ P') ⊗ₘ f₄) := by
    calc ((P ⊗ₘ f₃) ⊗ₘ f₄) ≫ (Cr.hostCable3 ▷ K.hostObj)
        = ((P ⊗ₘ f₃) ≫ Cr.hostCable3) ⊗ₘ (f₄ ≫ 𝟙 K.hostObj) := by
          rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom]
      _ = (Cr.hostCable3 ≫ (g₃ ⊗ₘ P')) ⊗ₘ (𝟙 K.hostObj ≫ f₄) := by
          rw [h, Category.comp_id, Category.id_comp]
      _ = (Cr.hostCable3 ▷ K.hostObj) ≫ ((g₃ ⊗ₘ P') ⊗ₘ f₄) := by
          rw [← tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_id]
  have s3 : ((g₃ ⊗ₘ P') ⊗ₘ f₄) ≫ (α_ K.hostObj (K.hostObj ⊗ K.hostObj) K.hostObj).hom ≫
      (K.hostObj ◁ (α_ K.hostObj K.hostObj K.hostObj).hom) ≫
      (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv =
      (α_ K.hostObj (K.hostObj ⊗ K.hostObj) K.hostObj).hom ≫ (K.hostObj ◁ (α_ K.hostObj K.hostObj K.hostObj).hom) ≫
      (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv ≫ K.routeOut g₃ P' f₄ := by
    unfold CutStrands.routeOut
    simp only [MonoidalCategory.tensorHom_def]
    monoidal
  unfold pairRoute
  rw [reassoc_of% s1, reassoc_of% s2, s3]
  simp only [Category.assoc]

/-- **The total-zero projections of the two pairs are kept by the product**, given that the total-zero pairs of
the strands pass in the passing slot. -/
theorem totalZero_pairMul (hP : Cr.PairsPass) :
    (K.totalZero ⊗ₘ K.totalZero) ≫ Cr.pairMulRaw ≫ K.totalZero = (K.totalZero ⊗ₘ K.totalZero) ≫ Cr.pairMulRaw := by
  have hcab : ∀ h : K.KR.ι × K.KL.ι, (K.totalZero ⊗ₘ K.hostProj h) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (K.hostProj h ⊗ₘ K.totalZero) := by
    intro h
    rw [MonoidalCategory.tensorHom_def, Category.assoc, Cr.hostProj_passed3, ← Category.assoc,
      Cr.totalZero_cable3 hP, Category.assoc, ← MonoidalCategory.tensorHom_def']
  have hterm : ∀ h : K.KR.ι × K.KL.ι, (K.totalZero ⊗ₘ (K.hostProj h ⊗ₘ K.hostProj (-h))) ≫ Cr.pairMulRaw ≫
      K.totalZero = (K.totalZero ⊗ₘ (K.hostProj h ⊗ₘ K.hostProj (-h))) ≫ Cr.pairMulRaw := by
    intro h
    rw [Cr.pairMulRaw_eq]
    simp only [Category.assoc]
    rw [reassoc_of% (Cr.pairRoute_natural _ _ _ _ _ (hcab h)),
      reassoc_of% (Cr.pairRoute_natural _ _ _ _ _ (hcab h))]
    congr 1
    unfold CutStrands.totalZero
    rw [K.routeOut_sum, Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [K.routeOut_tensor]
    exact K.fusion_totalZero h a (-a) (-h) (by abel)
  have hsum : K.totalZero ⊗ₘ K.totalZero = ∑ h, K.totalZero ⊗ₘ (K.hostProj h ⊗ₘ K.hostProj (-h)) := by
    conv_lhs => rw [show K.totalZero = ∑ g, K.hostProj g ⊗ₘ K.hostProj (-g) from rfl]
    rw [CategoryTheory.tensor_sum]
    rfl
  rw [hsum, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun h _ => hterm h

end CutCrossingsCore

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- **The loop projections of the four letters are kept by the rerouting.** -/
theorem loops_route :
    ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫ Cr.pairRoute =
      Cr.pairRoute ≫ ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) := by
  have h : ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ W.whole.loopProjH) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (W.whole.loopProjH ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, W.loopProjH_passed3, ← Category.assoc, W.loopPair_cable3,
      Category.assoc, ← MonoidalCategory.tensorHom_def']
  rw [Cr.pairRoute_natural _ _ _ _ _ h, K.routeOut_tensor]

/-- **The loop projections are kept by the product.** -/
theorem loops_pairMul :
    ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫ Cr.pairMulRaw ≫
        (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) =
      ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫ Cr.pairMulRaw := by
  have hmul : ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫
      (K.hostMul ⊗ₘ K.hostMul) ≫ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) =
      ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫
        (K.hostMul ⊗ₘ K.hostMul) := by
    simp only [tensorHom_comp_tensorHom, W.loopProjH_mul]
  rw [Cr.pairMulRaw_eq]
  calc ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫
        (Cr.pairRoute ≫ (K.hostMul ⊗ₘ K.hostMul)) ≫ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)
      = Cr.pairRoute ≫ ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫
          (K.hostMul ⊗ₘ K.hostMul) ≫ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) := by
        rw [Category.assoc, reassoc_of% W.loops_route]
    _ = Cr.pairRoute ≫ ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫
          (K.hostMul ⊗ₘ K.hostMul) := by rw [hmul]
    _ = _ := by rw [← reassoc_of% W.loops_route]

/-- **The product of two elements of the range lies in the range** (Lemma 15.17: the product restricts to J), given
that the total-zero pairs of the strands pass in the passing slot. -/
theorem jUncutRange_pairMul (hP : Cr.PairsPass) :
    (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange =
      (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw := by
  have hPL : W.jUncutRange ⊗ₘ W.jUncutRange =
      ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫
        (K.totalZero ⊗ₘ K.totalZero) := by
    unfold jUncutRange
    rw [tensorHom_comp_tensorHom]
  have hPT : W.jUncutRange ⊗ₘ W.jUncutRange = (K.totalZero ⊗ₘ K.totalZero) ≫
      ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) := by
    unfold jUncutRange
    rw [W.loopPair_comm_totalZero, tensorHom_comp_tensorHom]
  have step1 : (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) =
      (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw := by
    rw [hPT, Category.assoc, Category.assoc, W.loops_pairMul]
  calc (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange
      = ((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫
          K.totalZero := by
        simp only [jUncutRange, Category.assoc]
    _ = ((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw) ≫ K.totalZero := by rw [step1]
    _ = ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫
          (K.totalZero ⊗ₘ K.totalZero) ≫ Cr.pairMulRaw ≫ K.totalZero := by
        rw [hPL]
        simp only [Category.assoc]
    _ = ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ⊗ₘ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) ≫
          (K.totalZero ⊗ₘ K.totalZero) ≫ Cr.pairMulRaw := by rw [Cr.totalZero_pairMul hP]
    _ = (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw := by
        rw [hPL, Category.assoc]

/-- **The product of the comparison code drops the projection on its output**, the product of two elements of the
range lying in the range. -/
theorem jMul_eq (hP : Cr.PairsPass) :
    W.jMul = ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) • ((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw) := by
  unfold jMul
  rw [W.jUncutRange_pairMul hP]

/-- **The product of the comparison code is associative** (Lemma 15.17: J is an algebra), given that the total-zero
pairs of the strands pass in the passing slot (`PairsPass`): the product is associative (`pairMulRaw_assoc`) and keeps
the range. -/
theorem jMul_assoc (hP : Cr.PairsPass) : (W.jMul ▷ (K.hostObj ⊗ K.hostObj)) ≫ W.jMul =
    (α_ (K.hostObj ⊗ K.hostObj) (K.hostObj ⊗ K.hostObj) (K.hostObj ⊗ K.hostObj)).hom ≫
      ((K.hostObj ⊗ K.hostObj) ◁ W.jMul) ≫ W.jMul := by
  have hcl := W.jUncutRange_pairMul hP
  have hL : ((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw) ▷ (K.hostObj ⊗ K.hostObj) ≫
      (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw =
      ((W.jUncutRange ⊗ₘ W.jUncutRange) ⊗ₘ W.jUncutRange) ≫ (Cr.pairMulRaw ▷ (K.hostObj ⊗ K.hostObj)) ≫
        Cr.pairMulRaw := by
    rw [← Category.assoc, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.assoc, hcl,
      Category.id_comp, ← Category.comp_id W.jUncutRange, ← tensorHom_comp_tensorHom, Category.comp_id,
      MonoidalCategory.tensorHom_id, Category.assoc]
  have hR : ((K.hostObj ⊗ K.hostObj) ◁ ((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw)) ≫
      (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw =
      (W.jUncutRange ⊗ₘ (W.jUncutRange ⊗ₘ W.jUncutRange)) ≫ ((K.hostObj ⊗ K.hostObj) ◁ Cr.pairMulRaw) ≫
        Cr.pairMulRaw := by
    rw [← Category.assoc, ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.assoc, hcl,
      Category.id_comp, ← Category.comp_id W.jUncutRange, ← tensorHom_comp_tensorHom, Category.comp_id,
      MonoidalCategory.id_tensorHom, Category.assoc]
  rw [W.jMul_eq hP, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, hL, hR,
    Cr.pairMulRaw_assoc, ← associator_naturality_assoc]

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
