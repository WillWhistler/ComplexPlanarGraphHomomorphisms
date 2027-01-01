module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJClosure
public import SymPlGH.Evaluation.Odd.Fine.CutLoopProducts
public import SymPlGH.Evaluation.Odd.Structure.BlockMoves
public import SymPlGH.Evaluation.Odd.Structure.GramCount
public import SymPlGH.Evaluation.Odd.Structure.LiteralCentre
public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsCentreFacts
public import SymPlGH.Evaluation.Odd.Fine.CutCentreComm

@[expose] public section

attribute [local simp] Function.swap

/-!
# The supports of the loop products and the count of the Gram of the product (Lemma 15.17)

Lemma 15.17 and its proof: put u_h = b mu(Lambda_(-h) (x) Lambda_h) mu^* iota; on L_(g+h) its
product Gram is right multiplication by u_h; the reverse Gram inserts b(Lambda_0 (x) Lambda_0) mu^* iota
between the two inputs, and this cup is the centre control since Lambda_0 = Z; the product maps the
summands of grades g and h unitarily onto that of g + h, so v v^* on J_(ij) is the number of ways of
writing a grade of H_i cap H_j as a sum of two.

At a cut with crossings and a vacuum `W` on the range of its vacuum projection, with the centre facts of the vacuum
(`CentreFacts`, from complete block units `p_i`):

* `CutVacuumCentre.support a`: the support `s_a = μ (Λ_(-a) ⊗ Λ_a) μ^* η` of the loops of grade `a`; it is a loop of
  grade zero (`support_loop`); right multiplication by a loop of grade zero commutes with the loop projections of the
  grades (`loopProjH_rmul_comm`);
* `loopProjH_zero_eq`: **the loop projection of grade zero is the centre projection** `Z` of the vacuum;
* `support_zero`: the support of the loops of grade zero is the unit divided by `d_B k²`;
* `support_mul_self`: **the supports are idempotents after scaling by `d_B k²`**, the product of grades `-a` and `a`
  being a partial isometry (it is isometric on the product balanced over `L_0`, `loopProjH_balanced`);
* `CentreFacts`: the facts of the centre of the vacuum the count uses (the unit in the centre, the centre cup, the
  commutativity of natural loops of grade zero); they hold at every cut (`centre_facts`), and follow from complete
  block units (`centreFacts_of_blockUnits`);
* `jGram_split`: **the Gram of the product on the range splits by the grade `h` of the second pair**: the rerouting
  is an isometry carrying the projections (`pairMulRaw_gram_grade`), and the homogeneous coproducts are right
  multiplications by supports (`loopProjH_coproduct_ite`), so `J′ (2)^* (J′ ⊗ J′) (2) = Σ_h F_h` with
  `F_h = Σ_k (Λ_k ⊗ Λ_(-k)) (R_(s_(k-h)) ⊗ R_(s_(-h)))` (`gramPart`);
* `gramPart_idem`, `gramPart_comm_comp`: the `(d_B k²)² F_h` are commuting idempotents;
* `jGram_count`, `jGram_count_adj`: **the Gram counts**: if the Gram of the product on `J′ ≠ 0` is `ρ J′`, then
  `(d_B k²)² ρ` is a natural number at most the number of grades.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {H : C} {mul : H ⊗ H ⟶ H}

/-- A state multiplied on the right by a state is their product: `x ≫ R_y = m (x ⊗ y)`. -/
theorem state_rmul_eq (x y : 𝟙_ C ⟶ H) : x ≫ stateRMul mul y = (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ mul := by
  unfold stateRMul
  rw [MonoidalCategory.rightUnitor_inv_naturality_assoc, ← MonoidalCategory.tensorHom_def_assoc,
    MonoidalCategory.unitors_inv_equal]

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- **The support of the loops of grade `a`** (Lemma 15.17): `s_a = μ (Λ_(-a) ⊗ Λ_a) μ^* η`. -/
def support (a : K.KR.ι × K.KL.ι) : 𝟙_ C ⟶ K.hostObj :=
  K.hostCup ≫ ((W.piece (-a)).loopProjH ⊗ₘ (W.piece a).loopProjH) ≫ K.hostMul

/-- The support of the loops of grade `a` is a loop of grade zero. -/
theorem support_loop (a : K.KR.ι × K.KL.ι) : W.support a ≫ (W.piece 0).loopProjH = W.support a := by
  have h := W.loopProjH_mul_grade (-a) a
  rw [neg_add_cancel] at h
  unfold support
  simp only [Category.assoc]
  rw [h]

/-- **Right multiplication by a loop of grade zero commutes with the loop projection of every grade.** -/
theorem loopProjH_rmul_comm {s : 𝟙_ C ⟶ K.hostObj} (hs : s ≫ (W.piece 0).loopProjH = s)
    (k : K.KR.ι × K.KL.ι) :
    (W.piece k).loopProjH ≫ stateRMul K.hostMul s = stateRMul K.hostMul s ≫ (W.piece k).loopProjH := by
  have h := W.loopProjH_mul_grade_right 0 k
  rw [sub_zero] at h
  have hs' : ∀ {Z : C} (f : K.hostObj ⊗ K.hostObj ⟶ Z),
      (K.hostObj ◁ s) ≫ f = (K.hostObj ◁ s) ≫ (K.hostObj ◁ (W.piece 0).loopProjH) ≫ f := by
    intro Z f
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hs]
  unfold stateRMul
  symm
  calc ((ρ_ K.hostObj).inv ≫ (K.hostObj ◁ s) ≫ K.hostMul) ≫ (W.piece k).loopProjH
      = (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ s) ≫ (K.hostObj ◁ (W.piece 0).loopProjH) ≫ K.hostMul ≫
          (W.piece k).loopProjH := by rw [Category.assoc, Category.assoc, hs']
    _ = (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ s) ≫ ((W.piece k).loopProjH ▷ K.hostObj) ≫
          (K.hostObj ◁ (W.piece 0).loopProjH) ≫ K.hostMul := by rw [h]
    _ = (W.piece k).loopProjH ≫ (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ s) ≫
          (K.hostObj ◁ (W.piece 0).loopProjH) ≫ K.hostMul := by
        rw [MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
    _ = (W.piece k).loopProjH ≫ (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ s) ≫ K.hostMul := by rw [← hs']

include W in
/-- The unit of the host followed by a right multiplication is the state. -/
theorem unit_rmul (s : 𝟙_ C ⟶ K.hostObj) :
    ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ stateRMul K.hostMul s = s := by
  rw [comp_stateRMul_eq]
  unfold stateLMul
  rw [Cr.hostUnit_mul, Category.comp_id]

/-- **The homogeneous coproducts on a grade** (Lemma 15.17): on `L_k`, `m (Λ_g ⊗ Λ_a) m^*` is the right
multiplication by the support of `L_a` when `g + a = k`, and zero otherwise. -/
theorem loopProjH_coproduct_ite (k g a : K.KR.ι × K.KL.ι) :
    (W.piece k).loopProjH ≫ D.adjoint K.hostMul ≫ ((W.piece g).loopProjH ⊗ₘ (W.piece a).loopProjH) ≫
        K.hostMul =
      if g + a = k then (W.piece k).loopProjH ≫ stateRMul K.hostMul (W.support a) else 0 := by
  split_ifs with hk
  · subst hk
    exact W.loopProjH_coproduct g a
  · have h0 : K.hostProj k ≫ D.adjoint K.hostMul ≫ (K.hostProj g ⊗ₘ K.hostProj a) = 0 := by
      have e : (K.hostProj g ⊗ₘ K.hostProj a) ≫ K.hostMul ≫ K.hostProj k = 0 := by
        have f := K.hostProj_fusion g a
        calc (K.hostProj g ⊗ₘ K.hostProj a) ≫ K.hostMul ≫ K.hostProj k
            = ((K.hostProj g ⊗ₘ K.hostProj a) ≫ K.hostMul ≫ K.hostProj (g + a)) ≫ K.hostProj k := by
              rw [f, Category.assoc]
          _ = 0 := by
              rw [Category.assoc, Category.assoc, K.hostProj_orth hk, Limits.comp_zero, Limits.comp_zero]
      have e' := congrArg D.adjoint e
      rw [D.adjoint_comp, D.adjoint_comp, adjoint_tensorHom', K.hostProj_adjoint, K.hostProj_adjoint,
        K.hostProj_adjoint, map_zero] at e'
      simpa only [Category.assoc] using e'
    have hk' : (W.piece k).loopProjH = (W.piece k).loopProjH ≫ K.hostProj k :=
      (W.piece_loopProjH_proj k).symm
    have pg : ∀ b, K.hostProj b ≫ (W.piece b).loopProjH = (W.piece b).loopProjH := by
      intro b
      rw [W.piece_loopProjH_eq, ← Category.assoc, K.hostProj_idem]
    have hga : (W.piece g).loopProjH ⊗ₘ (W.piece a).loopProjH =
        (K.hostProj g ⊗ₘ K.hostProj a) ≫ ((W.piece g).loopProjH ⊗ₘ (W.piece a).loopProjH) := by
      rw [tensorHom_comp_tensorHom, pg, pg]
    rw [hk', hga]
    simp only [Category.assoc]
    rw [reassoc_of% h0, Limits.zero_comp, Limits.comp_zero]

/-- **The loop projection of grade zero is the centre projection of the vacuum** (Lemma 15.17: Λ_0 = Z). -/
theorem loopProjH_zero_eq : (W.piece 0).loopProjH = sepMorW D W.V.mul W.V.unit W.V.self := by
  show (W.bimodule (W.hostCut_proj 0)).loopProjH = _
  rw [RangeBimodule.loopProjH_eq]
  unfold RangeBimodule.crossH sepMorW
  simp only [bimodule_left, bimodule_right, bimodule_pass, cutLeft, cutRight, cutPass, ← W.e_proj_zero,
    W.vac_mul_eq, W.self_eq_in]

/-- **The centre facts of the vacuum used by the count** (Lemma 15.17): with `Z` the centre projection of the vacuum,
the unit lies in the centre, the cup of the vacuum cut by the centre on both legs multiplies to the unit divided by
`d_B`, and two loops of grade zero commute for the host product when the second is natural for the strand detectors.
They hold at every cut (`centre_facts`). -/
structure CentreFacts : Prop where
  unit : W.V.unit ≫ sepMorW D W.V.mul W.V.unit W.V.self = W.V.unit
  cup : W.V.unit ≫ D.adjoint W.V.mul ≫
      (sepMorW D W.V.mul W.V.unit W.V.self ⊗ₘ sepMorW D W.V.mul W.V.unit W.V.self) ≫ W.V.mul =
    ((W.V.dB : ℂ))⁻¹ • W.V.unit
  comm : ∀ {s t : 𝟙_ C ⟶ K.hostObj}, s ≫ (W.piece 0).loopProjH = s → t ≫ (W.piece 0).loopProjH = t →
    (∀ p, (Cr.Xs p).Natural t) → s ≫ stateRMul K.hostMul t = t ≫ stateRMul K.hostMul s

/-- **The centre facts hold at every cut**: the unit lies in the centre and the centre cup multiplies to the unit
divided by `d_B` (the vacuum centre), and natural loops of grade zero commute. -/
theorem centre_facts : W.CentreFacts where
  unit := W.V.unit_sepMorW
  cup := W.V.cup_sepMorW
  comm hs ht hn := W.loop_rmul_comm_of_natural hs ht hn

section Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : W.V.BlockUnits ι (𝟙 (𝟙_ C))}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem adjoint_leftUnitor_inv' (X : C) : D.adjoint (λ_ X).inv = (λ_ X).hom := by
  rw [← D.adjoint_leftUnitor, D.adjoint_adjoint]

/-- The cup of the vacuum read by an adjoint block unit on its first leg is the block unit:
`(p_j^* ⊗ 1) m^* η = p_j`. -/
theorem vacCup_adjoint_p (j : ι) :
    W.V.unit ≫ D.adjoint W.V.mul ≫ (D.adjoint (U.p j) ▷ K.hostObj) = U.p j ≫ (λ_ K.hostObj).inv := by
  have h := U.adj j
  unfold stateLMul at h
  rw [D.adjoint_comp, D.adjoint_comp, adjoint_leftUnitor_inv', D.adjoint_whiskerRight] at h
  have h2 : W.V.unit ≫ D.adjoint W.V.mul ≫ (D.adjoint (U.p j) ▷ K.hostObj) ≫ (λ_ K.hostObj).hom = U.p j := by
    have h3 : W.V.unit ≫ ((D.adjoint W.V.mul ≫ (D.adjoint (U.p j) ▷ K.hostObj)) ≫ (λ_ K.hostObj).hom) =
        W.V.unit ≫ ((λ_ K.hostObj).inv ≫ (U.p j ▷ K.hostObj) ≫ W.V.mul) := by rw [h]
    simp only [Category.assoc] at h3
    rw [h3]
    exact U.unit_Q j
  calc W.V.unit ≫ D.adjoint W.V.mul ≫ (D.adjoint (U.p j) ▷ K.hostObj)
      = (W.V.unit ≫ D.adjoint W.V.mul ≫ (D.adjoint (U.p j) ▷ K.hostObj) ≫ (λ_ K.hostObj).hom) ≫
          (λ_ K.hostObj).inv := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = U.p j ≫ (λ_ K.hostObj).inv := by rw [h2]

/-- **The centre control** (Lemma 15.17): `(Z ⊗ 1) m^* η = Σ_j d_B⁻¹ p_j ⊗ p_j`. -/
theorem vacCup_centre (hU : U.Complete) :
    W.V.unit ≫ D.adjoint W.V.mul ≫ (sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj) =
      ∑ j, ((W.V.dB : ℂ))⁻¹ • ((λ_ (𝟙_ C)).inv ≫ (U.p j ⊗ₘ U.p j)) := by
  rw [hU.centre_eq, CategoryTheory.sum_whiskerRight, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.comp_smul, MonoidalCategory.comp_whiskerRight,
    ← Category.assoc (D.adjoint W.V.mul), ← Category.assoc W.V.unit, W.vacCup_adjoint_p,
    Category.assoc, MonoidalCategory.leftUnitor_inv_naturality_assoc, ← MonoidalCategory.tensorHom_def']

/-- **The support of the loops of grade zero is the unit divided by `d_B k²`** (Lemma 15.17: this cup is the
centre control since `Λ_0 = Z`). -/
theorem support_zero (hZ : W.CentreFacts) :
    W.support 0 = (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2)⁻¹) • ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) := by
  have hZZ : sepMorW D W.V.mul W.V.unit W.V.self ⊗ₘ sepMorW D W.V.mul W.V.unit W.V.self =
      (W.V.e ⊗ₘ W.V.e) ≫ (sepMorW D W.V.mul W.V.unit W.V.self ⊗ₘ sepMorW D W.V.mul W.V.unit W.V.self) ≫
        (W.V.e ⊗ₘ W.V.e) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, W.V.sepMorW_proj, W.V.proj_sepMorW]
  have hm : (W.V.e ⊗ₘ W.V.e) ≫ K.hostMul = W.k' • W.V.mul := by
    rw [W.vac_mul_eq, smul_smul, W.k_mul', one_smul]
  have hk : W.k' * W.k' = ((W.k : ℂ) ^ 2)⁻¹ := by
    have h1 : W.k' = (W.k : ℂ)⁻¹ := eq_inv_of_mul_eq_one_right W.k_mul
    rw [h1, ← mul_inv, sq]
  calc W.support 0 = K.hostCup ≫ (sepMorW D W.V.mul W.V.unit W.V.self ⊗ₘ sepMorW D W.V.mul W.V.unit W.V.self) ≫
        K.hostMul := by
        unfold support
        rw [neg_zero, W.loopProjH_zero_eq]
    _ = (K.hostCup ≫ (W.V.e ⊗ₘ W.V.e)) ≫
          (sepMorW D W.V.mul W.V.unit W.V.self ⊗ₘ sepMorW D W.V.mul W.V.unit W.V.self) ≫
          ((W.V.e ⊗ₘ W.V.e) ≫ K.hostMul) := by
        conv_lhs => rw [hZZ]
        simp only [Category.assoc]
    _ = W.k' • (W.V.unit ≫ D.adjoint W.V.mul ≫
          (sepMorW D W.V.mul W.V.unit W.V.self ⊗ₘ sepMorW D W.V.mul W.V.unit W.V.self) ≫ W.V.mul) := by
        have hv : K.hostCup ≫ (W.V.e ⊗ₘ W.V.e) = W.V.unit ≫ D.adjoint W.V.mul := by
          rw [W.vac_cup]
          unfold CutStrands.hostCup
          simp only [Category.assoc]
        rw [hm, hv, Linear.comp_smul, Linear.comp_smul]
        simp only [Category.assoc]
    _ = _ := by
        rw [hZ.cup, W.unit_eq, smul_smul, smul_smul]
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
        rw [mul_inv, ← hk]
        ring

/-- The unit of the host is a loop of grade zero. -/
theorem unit_loop (hZ : W.CentreFacts) :
    ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ (W.piece 0).loopProjH =
      (λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit) := by
  have hV := hZ.unit
  have hι : (λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit) = (W.k : ℂ) • W.V.unit := by
    rw [W.unit_eq, smul_smul, W.k_mul, one_smul]
  rw [W.loopProjH_zero_eq, hι, Linear.smul_comp, hV]

end Blocks

include W in
/-- Inserting a cup between two strands and multiplying all four inserts its product: `x (t₁ t₂) y`. -/
theorem cupBetween_mul (t : 𝟙_ C ⟶ K.hostObj ⊗ K.hostObj) :
    cupBetween t ≫ (K.hostMul ⊗ₘ K.hostMul) ≫ K.hostMul =
      (K.hostObj ◁ ((λ_ K.hostObj).inv ≫ ((t ≫ K.hostMul) ▷ K.hostObj) ≫ K.hostMul)) ≫ K.hostMul := by
  unfold cupBetween
  rw [MonoidalCategory.tensorHom_def', MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  rw [Cr.hostMul_assoc]
  monoidal

section Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : W.V.BlockUnits ι (𝟙 (𝟙_ C))}

/-- **The supports are idempotents after scaling by `d_B k²`** (Lemma 15.17: the product of grades `-a` and `a` is a
partial isometry, isometric on the product balanced over `L_0`). -/
theorem support_mul_self (hZ : W.CentreFacts) (a : K.KR.ι × K.KL.ι) :
    W.support a ≫ stateRMul K.hostMul (W.support a) =
      (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2)⁻¹) • W.support a := by
  have X1 : (W.piece 0).loopProjH ≫ stateRMul K.hostMul (W.support a) = (W.piece 0).loopProjH ≫
      D.adjoint K.hostMul ≫ ((W.piece (-a)).loopProjH ⊗ₘ (W.piece a).loopProjH) ≫ K.hostMul := by
    have h := W.loopProjH_coproduct_ite 0 (-a) a
    rw [ite_eq_left (neg_add_cancel a)] at h
    exact h.symm
  have X2 : ((W.piece (-a)).loopProjH ⊗ₘ (W.piece a).loopProjH) ≫ K.hostMul ≫ (W.piece 0).loopProjH =
      ((W.piece (-a)).loopProjH ⊗ₘ (W.piece a).loopProjH) ≫ K.hostMul := by
    have h := W.loopProjH_mul_grade (-a) a
    rwa [neg_add_cancel] at h
  have X3 := W.loopProjH_balanced (-a) a
  have X4 : cupBetween (K.hostCup ≫ ((W.piece 0).loopProjH ⊗ₘ (W.piece 0).loopProjH)) ≫
      (K.hostMul ⊗ₘ K.hostMul) ≫ K.hostMul = (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2)⁻¹) • K.hostMul := by
    have hs : (K.hostCup ≫ ((W.piece 0).loopProjH ⊗ₘ (W.piece 0).loopProjH)) ≫ K.hostMul = W.support 0 := by
      unfold support
      rw [neg_zero, Category.assoc]
    rw [W.cupBetween_mul, hs, W.support_zero hZ, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Cr.hostUnit_mul, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
      Linear.smul_comp, Category.id_comp]
  have key : ((W.piece (-a)).loopProjH ⊗ₘ (W.piece a).loopProjH) ≫ K.hostMul ≫
      stateRMul K.hostMul (W.support a) =
      (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2)⁻¹) • (((W.piece (-a)).loopProjH ⊗ₘ (W.piece a).loopProjH) ≫ K.hostMul) := by
    calc ((W.piece (-a)).loopProjH ⊗ₘ (W.piece a).loopProjH) ≫ K.hostMul ≫ stateRMul K.hostMul (W.support a)
        = ((W.piece (-a)).loopProjH ⊗ₘ (W.piece a).loopProjH) ≫ K.hostMul ≫ (W.piece 0).loopProjH ≫
            stateRMul K.hostMul (W.support a) := by
          rw [reassoc_of% X2]
      _ = ((W.piece (-a)).loopProjH ⊗ₘ (W.piece a).loopProjH) ≫ K.hostMul ≫ (W.piece 0).loopProjH ≫
            D.adjoint K.hostMul ≫ ((W.piece (-a)).loopProjH ⊗ₘ (W.piece a).loopProjH) ≫ K.hostMul := by
          rw [X1]
      _ = ((W.piece (-a)).loopProjH ⊗ₘ (W.piece a).loopProjH) ≫ K.hostMul ≫
            D.adjoint K.hostMul ≫ ((W.piece (-a)).loopProjH ⊗ₘ (W.piece a).loopProjH) ≫ K.hostMul := by
          rw [reassoc_of% X2]
      _ = ((W.piece (-a)).loopProjH ⊗ₘ (W.piece a).loopProjH) ≫
            cupBetween (K.hostCup ≫ ((W.piece 0).loopProjH ⊗ₘ (W.piece 0).loopProjH)) ≫
            (K.hostMul ⊗ₘ K.hostMul) ≫ K.hostMul := by
          rw [reassoc_of% X3]
      _ = _ := by rw [X4, Linear.comp_smul]
  have hs1 : W.support a = ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ (W.piece 0).loopProjH ≫
      stateRMul K.hostMul (W.support a) := by
    rw [← Category.assoc _ (W.piece 0).loopProjH, W.unit_loop hZ, W.unit_rmul]
  calc W.support a ≫ stateRMul K.hostMul (W.support a)
      = (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ (W.piece 0).loopProjH ≫
          stateRMul K.hostMul (W.support a)) ≫ stateRMul K.hostMul (W.support a) :=
        congrArg (· ≫ stateRMul K.hostMul (W.support a)) hs1
    _ = ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ (W.piece 0).loopProjH ≫ D.adjoint K.hostMul ≫
          ((W.piece (-a)).loopProjH ⊗ₘ (W.piece a).loopProjH) ≫ K.hostMul ≫ stateRMul K.hostMul (W.support a) := by
        rw [X1]; simp only [Category.assoc]
    _ = (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2)⁻¹) • (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫
          (W.piece 0).loopProjH ≫ D.adjoint K.hostMul ≫
          ((W.piece (-a)).loopProjH ⊗ₘ (W.piece a).loopProjH) ≫ K.hostMul) := by
        rw [key]; simp only [Linear.comp_smul]
    _ = _ := by rw [← X1, ← hs1]

/-- A loop of grade zero lies in the range of the vacuum. -/
theorem loop_zero_vac {s : 𝟙_ C ⟶ K.hostObj} (hs : s ≫ (W.piece 0).loopProjH = s) : s ≫ W.V.e = s := by
  rw [← hs, Category.assoc, W.e_proj_zero, W.piece_loopProjH_proj]

end Blocks

/-! #### The Gram of the product on the range -/

/-- The range of the comparison code before the end cuts is the sum of the loops of opposite grades on the two
letters: `J′ = Σ_k Λ_k ⊗ Λ_(-k)`. -/
theorem jUncutRange_eq_sum :
    W.jUncutRange = ∑ k, (W.piece k).loopProjH ⊗ₘ (W.piece (-k)).loopProjH := by
  unfold jUncutRange
  rw [show K.totalZero = ∑ g, K.hostProj g ⊗ₘ K.hostProj (-g) from rfl, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tensorHom_comp_tensorHom, W.piece_loopProjH_eq', W.piece_loopProjH_eq']

/-- The loop projections of two grades are orthogonal: `Λ_k Λ_l = δ_kl Λ_k`. -/
theorem piece_loopProjH_orth (k l : K.KR.ι × K.KL.ι) :
    (W.piece k).loopProjH ≫ (W.piece l).loopProjH = if k = l then (W.piece k).loopProjH else 0 := by
  rw [W.piece_loopProjH_eq' k, W.piece_loopProjH_eq' l, Category.assoc,
    ← Category.assoc (K.hostProj k), ← W.whole_loopProjH_comm (W.hostCut_proj k), Category.assoc,
    ← Category.assoc W.whole.loopProjH, W.whole.loopProjH_idem]
  split_ifs with h
  · subst h
    rw [K.hostProj_idem]
  · rw [K.hostProj_orth h, Limits.comp_zero]

/-- **A diagonal family of maps on the grades of the range**: `Σ_k (Λ_k ⊗ Λ_(-k)) (A_k ⊗ B_k)`. -/
def gradeDiag (A B : K.KR.ι × K.KL.ι → (K.hostObj ⟶ K.hostObj)) : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  ∑ k, ((W.piece k).loopProjH ⊗ₘ (W.piece (-k)).loopProjH) ≫ (A k ⊗ₘ B k)

/-- **Diagonal families compose grade by grade** when they commute with the loop projections of their grades. -/
theorem gradeDiag_comp (A B A' B' : K.KR.ι × K.KL.ι → (K.hostObj ⟶ K.hostObj))
    (hA : ∀ k, (W.piece k).loopProjH ≫ A k = A k ≫ (W.piece k).loopProjH)
    (hB : ∀ k, (W.piece (-k)).loopProjH ≫ B k = B k ≫ (W.piece (-k)).loopProjH) :
    W.gradeDiag A B ≫ W.gradeDiag A' B' = W.gradeDiag (fun k => A k ≫ A' k) (fun k => B k ≫ B' k) := by
  unfold gradeDiag
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single k]
  · simp only [Category.assoc]
    simp only [tensorHom_comp_tensorHom]
    rw [reassoc_of% (hA k), reassoc_of% (hB k), reassoc_of% (W.piece k).loopProjH_idem,
      reassoc_of% (W.piece (-k)).loopProjH_idem, ← reassoc_of% (hA k), ← reassoc_of% (hB k)]
  · intro l _ hl
    have ho : (W.piece k).loopProjH ≫ (W.piece l).loopProjH = 0 := by
      rw [W.piece_loopProjH_orth, ite_eq_right (Ne.symm hl)]
    simp only [Category.assoc]
    simp only [tensorHom_comp_tensorHom]
    rw [reassoc_of% (hA k), reassoc_of% ho, Limits.zero_comp, Limits.comp_zero,
      MonoidalPreadditive.zero_tensor]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- The range is the diagonal family of identities. -/
theorem jUncutRange_eq_gradeDiag : W.jUncutRange = W.gradeDiag (fun _ => 𝟙 _) (fun _ => 𝟙 _) := by
  rw [W.jUncutRange_eq_sum]
  unfold gradeDiag
  simp only [MonoidalCategory.id_tensorHom_id, Category.comp_id]

/-- The range passing the third letter: `(J′ ⊗ 1) c₃ = c₃ (1 ⊗ J′)`. -/
theorem jUncutRange_cable3 (hP : Cr.PairsPass) :
    (W.jUncutRange ▷ K.hostObj) ≫ Cr.hostCable3 = Cr.hostCable3 ≫ (K.hostObj ◁ W.jUncutRange) := by
  unfold jUncutRange
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, Cr.totalZero_cable3 hP, ← Category.assoc,
    W.loopPair_cable3, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]

/-- The loops of a grade of the passed letter pass the pair: `(1 ⊗ Λ_h) c₃ = c₃ (Λ_h ⊗ 1)`. -/
theorem piece_passed3 (h : K.KR.ι × K.KL.ι) :
    ((K.hostObj ⊗ K.hostObj) ◁ (W.piece h).loopProjH) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ ((W.piece h).loopProjH ▷ (K.hostObj ⊗ K.hostObj)) := by
  rw [W.piece_loopProjH_eq', MonoidalCategory.whiskerLeft_comp, Category.assoc, Cr.hostProj_passed3,
    ← Category.assoc, W.loopProjH_passed3, Category.assoc, ← MonoidalCategory.comp_whiskerRight]

/-- **The rerouting of the range and a grade of the second pair** (Lemma 15.17): the letters `x₂'`, `x₁'`, `y₁'`, `y₂`
carry `Λ_h`, `Λ_a`, `Λ_(-a)`, `Λ_(-h)`, summed over `a`. -/
theorem jUncutRange_pairRoute (hP : Cr.PairsPass) (h : K.KR.ι × K.KL.ι) :
    (W.jUncutRange ⊗ₘ ((W.piece h).loopProjH ⊗ₘ (W.piece (-h)).loopProjH)) ≫ Cr.pairRoute =
      Cr.pairRoute ≫ ∑ a, (((W.piece h).loopProjH ⊗ₘ (W.piece a).loopProjH) ⊗ₘ
        ((W.piece (-a)).loopProjH ⊗ₘ (W.piece (-h)).loopProjH)) := by
  have hc : (W.jUncutRange ⊗ₘ (W.piece h).loopProjH) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ ((W.piece h).loopProjH ⊗ₘ W.jUncutRange) := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, W.jUncutRange_cable3 hP, ← Category.assoc,
      W.piece_passed3, Category.assoc, ← MonoidalCategory.tensorHom_def]
  rw [Cr.pairRoute_natural _ _ _ _ _ hc, W.jUncutRange_eq_sum, K.routeOut_sum]
  refine congrArg (Cr.pairRoute ≫ ·) (Finset.sum_congr rfl fun a _ => ?_)
  exact K.routeOut_tensor _ _ _ _

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem adjoint_associator_inv' (X Y Z : C) : D.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom :=
  SymPlGH.Decision.Spaces.Fibres.adjoint_associator_inv' ..

include W in
/-- The rerouting is an isometry. -/
theorem pairRoute_iso : D.adjoint Cr.pairRoute ≫ Cr.pairRoute = 𝟙 _ := by
  unfold CutCrossingsCore.pairRoute
  have hu := Cr.hostCable3_unitary
  generalize Cr.hostCable3 = c at hu ⊢
  simp only [D.adjoint_comp, D.adjoint_associator, adjoint_associator_inv', D.adjoint_whiskerLeft,
    D.adjoint_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, hu, MonoidalCategory.id_whiskerRight,
    Category.id_comp]
  monoidal

/-- **The Gram of the product on a grade of the second pair splits into the two letters**: the rerouting is an
isometry carrying the projections, so `(2)^* (J′ ⊗ (Λ_h ⊗ Λ_(-h))) (2)` is the sum over `a` of the tensor products of
the homogeneous host Grams `μ^* (Λ_h ⊗ Λ_a) μ` and `μ^* (Λ_(-a) ⊗ Λ_(-h)) μ`. -/
theorem pairMulRaw_gram_grade (hP : Cr.PairsPass) (h : K.KR.ι × K.KL.ι) :
    D.adjoint Cr.pairMulRaw ≫ (W.jUncutRange ⊗ₘ ((W.piece h).loopProjH ⊗ₘ (W.piece (-h)).loopProjH)) ≫
        Cr.pairMulRaw =
      ∑ a, ((D.adjoint K.hostMul ≫ ((W.piece h).loopProjH ⊗ₘ (W.piece a).loopProjH) ≫ K.hostMul) ⊗ₘ
        (D.adjoint K.hostMul ≫ ((W.piece (-a)).loopProjH ⊗ₘ (W.piece (-h)).loopProjH) ≫ K.hostMul)) := by
  rw [Cr.pairMulRaw_eq, D.adjoint_comp, adjoint_tensorHom', Category.assoc,
    reassoc_of% (W.jUncutRange_pairRoute hP h), reassoc_of% W.pairRoute_iso, Preadditive.sum_comp,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Category.assoc, Category.assoc]

/-- The right multiplications by the supports of the grades `k - h` and `-h`, the split of the Gram of the product at
the grade `h` of the second pair. -/
def gramPart (h : K.KR.ι × K.KL.ι) : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  W.gradeDiag (fun k => stateRMul K.hostMul (W.support (k - h))) (fun _ => stateRMul K.hostMul (W.support (-h)))

/-- **The Gram of the product on the range splits by the grade of the second pair** (Lemma 15.17):
`J′ (2)^* (J′ ⊗ J′) (2) = Σ_h Σ_k (Λ_k ⊗ Λ_(-k)) (R_(s_(k-h)) ⊗ R_(s_(-h)))`. -/
theorem jGram_split (hP : Cr.PairsPass) :
    W.jUncutRange ≫ D.adjoint Cr.pairMulRaw ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw =
      ∑ h, W.gramPart h := by
  rw [show W.jUncutRange ⊗ₘ W.jUncutRange = ∑ h, W.jUncutRange ⊗ₘ
      ((W.piece h).loopProjH ⊗ₘ (W.piece (-h)).loopProjH) by
    rw [← CategoryTheory.tensor_sum, ← W.jUncutRange_eq_sum]]
  rw [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [W.pairMulRaw_gram_grade hP h, W.jUncutRange_eq_sum, Preadditive.sum_comp]
  unfold gramPart gradeDiag
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single (k - h)]
  · rw [tensorHom_comp_tensorHom, W.loopProjH_coproduct_ite, W.loopProjH_coproduct_ite,
      ite_eq_left (by abel), ite_eq_left (by abel), ← tensorHom_comp_tensorHom]
  · intro a _ ha
    rw [tensorHom_comp_tensorHom, W.loopProjH_coproduct_ite,
      ite_eq_right (fun e => ha (by rw [← e]; abel)), MonoidalPreadditive.zero_tensor]
  · intro hn; exact absurd (Finset.mem_univ _) hn

section Count

/-- The supports are loops of grade zero whose right multiplications commute with the loops of every grade. -/
private theorem gramPart_comm (h : K.KR.ι × K.KL.ι) :
    (∀ k, (W.piece k).loopProjH ≫ stateRMul K.hostMul (W.support (k - h)) =
      stateRMul K.hostMul (W.support (k - h)) ≫ (W.piece k).loopProjH) ∧
    (∀ k, (W.piece (-k)).loopProjH ≫ stateRMul K.hostMul (W.support (-h)) =
      stateRMul K.hostMul (W.support (-h)) ≫ (W.piece (-k)).loopProjH) :=
  ⟨fun k => W.loopProjH_rmul_comm (W.support_loop _) k, fun k => W.loopProjH_rmul_comm (W.support_loop _) (-k)⟩

/-- **The parts of the Gram commute.** -/
theorem gramPart_comm_comp (hZ : W.CentreFacts) (h h' : K.KR.ι × K.KL.ι) :
    W.gramPart h ≫ W.gramPart h' = W.gramPart h' ≫ W.gramPart h := by
  unfold gramPart
  rw [W.gradeDiag_comp _ _ _ _ (W.gramPart_comm h).1 (W.gramPart_comm h).2,
    W.gradeDiag_comp _ _ _ _ (W.gramPart_comm h').1 (W.gramPart_comm h').2]
  have hc : ∀ s t, s ≫ (W.piece 0).loopProjH = s → t ≫ (W.piece 0).loopProjH = t → (∀ p, (Cr.Xs p).Natural t) →
      stateRMul K.hostMul s ≫ stateRMul K.hostMul t = stateRMul K.hostMul t ≫ stateRMul K.hostMul s := by
    intro s t hs ht hn
    rw [stateRMul_comp Cr.hostMul_assoc, stateRMul_comp Cr.hostMul_assoc, hZ.comm hs ht hn]
  simp only [hc _ _ (W.support_loop _) (W.support_loop _) (fun p => W.natural_cupLoops p _ _)]

/-- **The parts of the Gram are idempotents after scaling by `(d_B k²)²`.** -/
theorem gramPart_idem (hZ : W.CentreFacts) (h : K.KR.ι × K.KL.ι) :
    ((((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) • W.gramPart h) ≫ ((((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) • W.gramPart h) =
      (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) • W.gramPart h := by
  have hb : ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ≠ 0 := by
    have hk : (W.k : ℂ) ≠ 0 := fun h0 => by
      have h1 := W.k_mul
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    exact mul_ne_zero (RangeCentre.dB_ne_zero (B := W.V)) (pow_ne_zero 2 hk)
  have hs : ∀ a, stateRMul K.hostMul (W.support a) ≫ stateRMul K.hostMul (W.support a) =
      (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2)⁻¹) • stateRMul K.hostMul (W.support a) := by
    intro a
    rw [stateRMul_comp Cr.hostMul_assoc, W.support_mul_self hZ, stateRMul_smul]
  have hd : ∀ c : ℂ, W.gradeDiag (fun k => c • stateRMul K.hostMul (W.support (k - h)))
      (fun _ => c • stateRMul K.hostMul (W.support (-h))) = (c * c) • W.gramPart h := by
    intro c
    unfold gramPart gradeDiag
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [CutStrands.smul_tensor_smul, Linear.comp_smul]
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul]
  unfold gramPart
  rw [W.gradeDiag_comp _ _ _ _ (W.gramPart_comm h).1 (W.gramPart_comm h).2]
  simp only [hs]
  rw [hd, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  field_simp

/-- The parts of the Gram lie in the range on both sides. -/
theorem gramPart_range (h : K.KR.ι × K.KL.ι) :
    W.gramPart h ≫ W.jUncutRange = W.gramPart h ∧ W.jUncutRange ≫ W.gramPart h = W.gramPart h := by
  have hid : ∀ k, (W.piece k).loopProjH ≫ 𝟙 K.hostObj = 𝟙 K.hostObj ≫ (W.piece k).loopProjH := fun k => by
    rw [Category.comp_id, Category.id_comp]
  refine ⟨?_, ?_⟩
  · unfold gramPart
    rw [W.jUncutRange_eq_gradeDiag, W.gradeDiag_comp _ _ _ _ (W.gramPart_comm h).1 (W.gramPart_comm h).2]
    simp only [Category.comp_id]
  · unfold gramPart
    rw [W.jUncutRange_eq_gradeDiag, W.gradeDiag_comp _ _ _ _ hid (fun k => hid (-k))]
    simp only [Category.id_comp]

/-- **The Gram of the product on the range counts** (Lemma 15.17: v v^* on J_(ij) is the number of ways of
writing a grade of H_i cap H_j as a sum of two): when the Gram of the product on the range `J′ ≠ 0` is a scalar
`ρ` times `J′`, the Gram `(d_B k²)² ρ` of the scaled product `ν ⊗ ν` is a natural number at most the number of grades.
The Gram is the sum over the grades `h` of the second pair of the commuting idempotents `(d_B k²)² F_h`
(`jGram_split`, `gramPart_idem`, `gramPart_comm_comp`). -/
theorem jGram_count (hZ : W.CentreFacts) (hP : Cr.PairsPass) (hJ0 : W.jUncutRange ≠ 0) {ρ : ℂ}
    (hgram : W.jUncutRange ≫ D.adjoint Cr.pairMulRaw ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫
      W.jUncutRange = ρ • W.jUncutRange) :
    ∃ n : ℕ, n ≤ Fintype.card (K.KR.ι × K.KL.ι) ∧ (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) * ρ = n := by
  set c : ℂ := ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2
  let e := (Fintype.equivFin (K.KR.ι × K.KL.ι)).symm
  have hsum : W.jUncutRange ≫ D.adjoint Cr.pairMulRaw ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫
      W.jUncutRange = ∑ h, W.gramPart h := by
    calc W.jUncutRange ≫ D.adjoint Cr.pairMulRaw ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫
          W.jUncutRange
        = (W.jUncutRange ≫ D.adjoint Cr.pairMulRaw ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw) ≫
            W.jUncutRange := by simp only [Category.assoc]
      _ = ∑ h, W.gramPart h := by
          rw [W.jGram_split hP, Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun h _ => (W.gramPart_range h).1
  refine comp_count W.jUncutRange W.jUncutRange_idem hJ0 (fun i => c • W.gramPart (e i))
    (fun i => W.gramPart_idem hZ (e i)) (fun i j => ?_) (fun i => ?_) (c * ρ) ?_
  · rw [Linear.smul_comp, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, W.gramPart_comm_comp hZ]
  · rw [Linear.smul_comp, Linear.comp_smul, (W.gramPart_range (e i)).1, (W.gramPart_range (e i)).2]
  · rw [Preadditive.comp_sum]
    simp only [Linear.comp_smul, (W.gramPart_range _).2]
    rw [← Finset.smul_sum, e.sum_comp (fun h => W.gramPart h), ← hsum, hgram, smul_smul]

/-- **The Gram of the product on the range counts**, the Gram written as `v^* v` for the product `v`
between the range projections. -/
theorem jGram_count_adj (hZ : W.CentreFacts) (hP : Cr.PairsPass) (hJ0 : W.jUncutRange ≠ 0) {ρ : ℂ}
    (hgram : D.adjoint ((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange) ≫
      (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange = ρ • W.jUncutRange) :
    ∃ n : ℕ, n ≤ Fintype.card (K.KR.ι × K.KL.ι) ∧ (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) * ρ = n := by
  refine W.jGram_count hZ hP hJ0 ?_
  rw [← hgram, D.adjoint_comp, D.adjoint_comp, adjoint_tensorHom', W.jUncutRange_adjoint]
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, W.jUncutRange_idem]

end Count


end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
