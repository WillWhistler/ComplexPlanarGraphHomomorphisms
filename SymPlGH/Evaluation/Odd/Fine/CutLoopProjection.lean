module

public import SymPlGH.Evaluation.Odd.Fine.CutBlockLoops

/-!
# The loop projection of the host at a cut (Lemma 15.17)

Lemma 15.17 and its proof: the loop projection is taken on the whole host; its range L is
a unital adjoint-closed graded algebra, and the projection onto L is actual before any individual cut;
the projection is the crossed action of the separability cup of B, for the whole vacuum with its Z controls.

At a cut with the vacuum `W : CutVacuumCentre Cr`, `Λ` is the loop projection of the whole host
(`W.whole.loopProjH`), `P` the vacuum projection, `μ` the host product and `c` the host cable.

* The loop projection of a cut `Q` is `Q Λ`, and `Λ` commutes with every cut (`bimodule_loopProjH_eq`,
  `whole_loopProjH_comm`); the loop projections of the grades sum to `Λ` (`sum_piece_loopProjH`).
* The unit of the host lies in the range of `Λ` (`hostUnit_loopProjH`); products of crossed-central
  maps are crossed-central (`crossed_mul`), so the range of `Λ` is closed under the product
  (`loopProjH_mul`).
* `Λ` is a module map for its range on either side: `Λ(x ℓ) = Λ(x) ℓ` and `Λ(ℓ x) = ℓ Λ(x)` for `ℓ` in
  the range (`loopProjH_mul_right`, `loopProjH_mul_left`). The left one uses that the range of `Λ`
  reduces the passage (`RangeBimodule.loopProjH_passage`) and that the vacuum cup passes the host
  literally (`cup_pass_whole_map`, from `CutCrossingsCore.hostCable_passing_cup`: the host cup passes the
  host literally in the passing slot).
* The host cup is symmetric for `Λ` (`cup_loopProjH_symm`): the range of `Λ` is closed under the
  adjoint.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

/-- **The range of the loop projection reduces the passage** (Lemma 15.17: `L(X)` reduces the
passage). -/
theorem _root_.SymPlGH.Evaluation.Odd.Structure.RangeBimodule.loopProjH_passage {H Y : C}
    {B : RangePassage D H} (X : RangeBimodule B Y) :
    (H ◁ X.loopProjH) ≫ X.pass = X.pass ≫ (X.loopProjH ▷ H) := by
  have h : (B.e ⊗ₘ X.loopProjH) ≫ X.pass = X.pass ≫ (X.loopProjH ⊗ₘ B.e) :=
    congrArg (ComplexDagger.DaggerKaroubi.underlying D.toComplexDagger)
      X.toBlockBimodule.loopProj_passage
  rwa [X.e_tensor_pass, MonoidalCategory.tensorHom_def', ← Category.assoc, X.pass_whiskerLeft] at h

namespace CutCrossingsCore

variable {K : CutStrands R} (Cr : CutCrossingsCore K)

/-- The host cable passes the host unit in the passed slot. -/
theorem hostCable_passed_unit :
    (K.hostObj ◁ ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit))) ≫ Cr.hostCable =
      (ρ_ K.hostObj).hom ≫ (λ_ K.hostObj).inv ≫
        (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ▷ K.hostObj) := by
  have h := Cr.hostDetector_natural (fun p => Cr.strand_natural_hostUnit p)
  unfold DetectorPassage.Natural at h
  rw [Cr.hostDetector.unit, Category.assoc] at h
  exact h

/-- The host cable of two passing strands through a third. -/
abbrev hostCable3 : (K.hostObj ⊗ K.hostObj) ⊗ K.hostObj ⟶ K.hostObj ⊗ (K.hostObj ⊗ K.hostObj) :=
  (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable) ≫
    (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (Cr.hostCable ▷ K.hostObj) ≫
    (α_ K.hostObj K.hostObj K.hostObj).hom

/-- The adjoint triple host cable is the composite of the adjoint host cables on the two factors,
    with associators. -/
theorem adjoint_hostCable3 : D.adjoint Cr.hostCable3 =
    (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (D.adjoint Cr.hostCable ▷ K.hostObj) ≫
      (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ D.adjoint Cr.hostCable) ≫
      (α_ K.hostObj K.hostObj K.hostObj).inv := by
  have hai : D.adjoint (α_ K.hostObj K.hostObj K.hostObj).inv =
      (α_ K.hostObj K.hostObj K.hostObj).hom := by
    rw [← D.adjoint_associator, D.adjoint_adjoint]
  simp only [hostCable3, D.adjoint_comp, D.adjoint_associator, hai, D.adjoint_whiskerLeft,
    D.adjoint_whiskerRight, Category.assoc]

/-- The triple host cable is a coisometry. -/
theorem hostCable3_unitary : D.adjoint Cr.hostCable3 ≫ Cr.hostCable3 = 𝟙 _ := by
  rw [Cr.adjoint_hostCable3]
  simp only [hostCable3, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Cr.hostCable_unitary,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, Cr.hostCable_unitary,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- The host cable passes the coproduct of the passing host as the cable of its two legs. -/
theorem hostCable_passing_comul : Cr.hostCable ≫ (K.hostObj ◁ D.adjoint K.hostMul) =
    (D.adjoint K.hostMul ▷ K.hostObj) ≫ Cr.hostCable3 := by
  have hm : (K.hostMul ▷ K.hostObj) ≫ Cr.hostCable = Cr.hostCable3 ≫ (K.hostObj ◁ K.hostMul) := by
    rw [Cr.hostCable_passing_mul]
    simp only [hostCable3, Category.assoc]
  have ha : D.adjoint Cr.hostCable ≫ (D.adjoint K.hostMul ▷ K.hostObj) =
      (K.hostObj ◁ D.adjoint K.hostMul) ≫ D.adjoint Cr.hostCable3 := by
    have h := congrArg D.adjoint hm
    rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft] at h
    exact h
  calc Cr.hostCable ≫ (K.hostObj ◁ D.adjoint K.hostMul)
      = Cr.hostCable ≫ (K.hostObj ◁ D.adjoint K.hostMul) ≫ D.adjoint Cr.hostCable3 ≫
          Cr.hostCable3 := by
        rw [Cr.hostCable3_unitary, Category.comp_id]
    _ = Cr.hostCable ≫ D.adjoint Cr.hostCable ≫ (D.adjoint K.hostMul ▷ K.hostObj) ≫
          Cr.hostCable3 := by
        rw [← Category.assoc (K.hostObj ◁ D.adjoint K.hostMul), ← ha, Category.assoc]
    _ = (D.adjoint K.hostMul ▷ K.hostObj) ≫ Cr.hostCable3 := by
        rw [← Category.assoc, Cr.hostCable_unitary', Category.id_comp]

/-- **The host cup passes the host literally** (the passing slot). -/
theorem hostCable_passing_cup : (λ_ K.hostObj).inv ≫
    ((((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul) ▷ K.hostObj) ≫
      Cr.hostCable3 =
    (ρ_ K.hostObj).inv ≫
      (K.hostObj ◁ (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul)) := by
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, ← Cr.hostCable_passing_comul,
    ← Category.assoc, ← Category.assoc, Category.assoc (λ_ K.hostObj).inv,
    Cr.hostCable_passing_unit, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]

end CutCrossingsCore

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)
  {Q : K.hostObj ⟶ K.hostObj}

/-! #### The cuts of the loop projection -/

/-- The passage of the identity cut after `Q` is the passage of `Q`. -/
theorem whiskerLeft_cutPass_id (Q : K.hostObj ⟶ K.hostObj) :
    (K.hostObj ◁ Q) ≫ W.cutPass (𝟙 K.hostObj) = W.cutPass Q := by
  unfold cutPass
  rw [← Category.assoc, whiskerLeft_comp_tensor, Category.comp_id]

/-- The left action on the identity cut, precomposed with `Q`, is the left action on `Q`. -/
theorem whiskerLeft_cutLeft_id (Q : K.hostObj ⟶ K.hostObj) :
    (K.hostObj ◁ Q) ≫ W.cutLeft (𝟙 K.hostObj) = W.cutLeft Q := by
  unfold cutLeft
  rw [Linear.comp_smul, ← Category.assoc, whiskerLeft_comp_tensor, Category.comp_id]

/-- The right action on the identity cut, precomposed with `Q`, is the right action on `Q`. -/
theorem whiskerRight_cutRight_id (Q : K.hostObj ⟶ K.hostObj) :
    (Q ▷ K.hostObj) ≫ W.cutRight (𝟙 K.hostObj) = W.cutRight Q := by
  unfold cutRight
  rw [Linear.comp_smul, ← Category.assoc, whiskerRight_comp_tensor, Category.comp_id]

/-- For a host cut `Q`, the left action on the identity cut followed by `Q` is the left action on
    `Q`. -/
theorem cutLeft_id_comp (hQ : W.HostCut Q) :
    W.cutLeft (𝟙 K.hostObj) ≫ Q = W.cutLeft Q := by
  unfold cutLeft
  rw [Linear.smul_comp, MonoidalCategory.tensorHom_id, Category.assoc, hQ.vac_left]

/-- For a host cut `Q`, the right action on the identity cut followed by `Q` is the right action on
    `Q`. -/
theorem cutRight_id_comp (hQ : W.HostCut Q) :
    W.cutRight (𝟙 K.hostObj) ≫ Q = W.cutRight Q := by
  unfold cutRight
  rw [Linear.smul_comp, MonoidalCategory.id_tensorHom, Category.assoc, hQ.vac_right]

/-- The passage of the identity cut is natural for a host cut `Q`. -/
theorem cutPass_id_comp (hQ : W.HostCut Q) :
    W.cutPass (𝟙 K.hostObj) ≫ (Q ▷ K.hostObj) = (K.hostObj ◁ Q) ≫ W.cutPass (𝟙 K.hostObj) := by
  rw [W.whiskerLeft_cutPass_id Q]
  unfold cutPass
  rw [Category.assoc, ← hQ.passed, ← Category.assoc, tensor_comp_whiskerLeft, Category.id_comp]

/-- The passage followed by the identity right action is the passage followed by the right action
    on `Q`. -/
theorem cutPass_cutRight_id (hQ : W.HostCut Q) :
    W.cutPass Q ≫ W.cutRight (𝟙 K.hostObj) = W.cutPass Q ≫ W.cutRight Q := by
  rw [W.cutPass_eq hQ]
  unfold cutRight
  rw [Linear.comp_smul, Linear.comp_smul, Category.assoc, Category.assoc,
    ← Category.assoc (Q ⊗ₘ W.V.e), ← Category.assoc (Q ⊗ₘ W.V.e), tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id, W.vac_idem, hQ.idem]

/-- The right action on a host cut lands in the cut. -/
theorem cutRight_comp (hQ : W.HostCut Q) : W.cutRight Q ≫ Q = W.cutRight Q := by
  unfold cutRight
  rw [Linear.smul_comp, Category.assoc, hQ.mul_vac]

/-- **The loop projection of a cut is the loop projection of the whole host cut by `Q`**. -/
theorem bimodule_loopProjH_eq (hQ : W.HostCut Q) :
    (W.bimodule hQ).loopProjH = Q ≫ W.whole.loopProjH := by
  have hL : (K.hostObj ◁ (W.cutPass Q ≫ W.cutRight Q)) ≫ W.cutLeft (𝟙 K.hostObj) =
      (K.hostObj ◁ (W.cutPass Q ≫ W.cutRight Q)) ≫ W.cutLeft Q := by
    calc (K.hostObj ◁ (W.cutPass Q ≫ W.cutRight Q)) ≫ W.cutLeft (𝟙 K.hostObj)
        = (K.hostObj ◁ ((W.cutPass Q ≫ W.cutRight Q) ≫ Q)) ≫ W.cutLeft (𝟙 K.hostObj) := by
          rw [Category.assoc, W.cutRight_comp hQ]
      _ = (K.hostObj ◁ (W.cutPass Q ≫ W.cutRight Q)) ≫ (K.hostObj ◁ Q) ≫
            W.cutLeft (𝟙 K.hostObj) := by
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = (K.hostObj ◁ (W.cutPass Q ≫ W.cutRight Q)) ≫ W.cutLeft Q := by
          rw [W.whiskerLeft_cutLeft_id Q]
  rw [RangeBimodule.loopProjH_eq, RangeBimodule.loopProjH_eq]
  simp only [RangeBimodule.crossH, whole, bimodule_pass, bimodule_right, bimodule_left]
  symm
  calc Q ≫ (λ_ K.hostObj).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫ W.cutLeft (𝟙 K.hostObj)
      = (λ_ K.hostObj).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ (K.hostObj ◁ Q)) ≫
        (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫
        W.cutLeft (𝟙 K.hostObj) := by
        rw [MonoidalCategory.leftUnitor_inv_naturality_assoc,
          MonoidalCategory.whisker_exchange_assoc,
          MonoidalCategory.associator_naturality_right_assoc]
    _ = (λ_ K.hostObj).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ (W.cutPass Q ≫ W.cutRight Q)) ≫ W.cutLeft (𝟙 K.hostObj) := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc (K.hostObj ◁ Q),
          W.whiskerLeft_cutPass_id Q, W.cutPass_cutRight_id hQ]
    _ = _ := by rw [hL]

/-- **The loop projection of the whole host commutes with every cut**. -/
theorem whole_loopProjH_comm (hQ : W.HostCut Q) :
    W.whole.loopProjH ≫ Q = Q ≫ W.whole.loopProjH := by
  have hX : (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)) ≫ Q =
      (K.hostObj ◁ Q) ≫ W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj) := by
    rw [Category.assoc, W.cutRight_id_comp hQ, ← W.whiskerRight_cutRight_id Q,
      ← Category.assoc (W.cutPass _), W.cutPass_id_comp hQ, Category.assoc]
  rw [RangeBimodule.loopProjH_eq]
  simp only [RangeBimodule.crossH, whole, bimodule_pass, bimodule_right, bimodule_left]
  calc ((λ_ K.hostObj).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫
        W.cutLeft (𝟙 K.hostObj)) ≫ Q
      = (λ_ K.hostObj).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ ((W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)) ≫ Q)) ≫
        W.cutLeft (𝟙 K.hostObj) := by
        rw [MonoidalCategory.whiskerLeft_comp K.hostObj
          (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)) Q]
        simp only [Category.assoc]
        rw [W.cutLeft_id_comp hQ, W.whiskerLeft_cutLeft_id Q]
    _ = (λ_ K.hostObj).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ (K.hostObj ◁ Q)) ≫
        (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫
        W.cutLeft (𝟙 K.hostObj) := by
        rw [hX, MonoidalCategory.whiskerLeft_comp_assoc]
    _ = Q ≫ (λ_ K.hostObj).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫
        W.cutLeft (𝟙 K.hostObj) := by
        rw [MonoidalCategory.leftUnitor_inv_naturality_assoc,
          MonoidalCategory.whisker_exchange_assoc,
          MonoidalCategory.associator_naturality_right_assoc]

/-- The loop projection of the piece at grade `g` is the grade projection followed by the whole
    loop projection. -/
theorem piece_loopProjH_eq (g : K.KR.ι × K.KL.ι) :
    (W.piece g).loopProjH = K.hostProj g ≫ W.whole.loopProjH :=
  W.bimodule_loopProjH_eq (W.hostCut_proj g)

/-- **The loop projections of the grades sum to the loop projection of the whole host** (the last
sentence of Lemma 15.17). -/
theorem sum_piece_loopProjH : ∑ g, (W.piece g).loopProjH = W.whole.loopProjH := by
  have hsum : ∑ g, K.hostProj g = 𝟙 K.hostObj := K.host.sum
  simp only [W.piece_loopProjH_eq]
  rw [← Preadditive.sum_comp, hsum, Category.id_comp]

/-! #### The unit and the products -/

/-- The unit of the host is crossed-central: it lies in the range of the loop projection. -/
theorem hostUnit_loopProjH :
    ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ W.whole.loopProjH =
      (λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit) := by
  have hR : (K.hostObj ◁ ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit))) ≫ K.hostMul =
      (ρ_ K.hostObj).hom := by
    rw [← Category.id_comp ((K.hostObj ◁ _) ≫ K.hostMul), ← Iso.hom_inv_id (ρ_ K.hostObj),
      Category.assoc, Cr.hostMul_unit, Category.comp_id]
  have hP : (K.hostObj ◁ ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit))) ≫ Cr.hostCable ≫
      K.hostMul = (ρ_ K.hostObj).hom := by
    rw [← Category.assoc, Cr.hostCable_passed_unit, Category.assoc, Category.assoc, Cr.hostUnit_mul,
      Category.comp_id]
  unfold whole
  rw [W.bimodule_comp_loopProjH_eq_iff W.hostCut_id _ (Category.comp_id _),
    MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, hR, hP]

/-- **Products of crossed-central maps are crossed-central** (in the proof of Lemma 15.17: on a product of
equalizing inputs the vacuum strand moves past the first and then the second, by the product
square). -/
theorem crossed_mul {Z Z' : C} (f : Z ⟶ K.hostObj) (g : Z' ⟶ K.hostObj)
    (hf : (W.V.e ⊗ₘ f) ≫ K.hostMul = (W.V.e ⊗ₘ f) ≫ Cr.hostCable ≫ K.hostMul)
    (hg : (W.V.e ⊗ₘ g) ≫ K.hostMul = (W.V.e ⊗ₘ g) ≫ Cr.hostCable ≫ K.hostMul) :
    (W.V.e ⊗ₘ ((f ⊗ₘ g) ≫ K.hostMul)) ≫ K.hostMul =
      (W.V.e ⊗ₘ ((f ⊗ₘ g) ≫ K.hostMul)) ≫ Cr.hostCable ≫ K.hostMul := by
  have hX : (W.V.e ⊗ₘ f) ≫ Cr.hostCable =
      (W.V.e ⊗ₘ f) ≫ Cr.hostCable ≫ (K.hostObj ◁ W.V.e) := by
    rw [← W.cable_passing_vac, ← Category.assoc, tensor_comp_whiskerRight, W.vac_idem]
  have ha : ((K.hostObj ◁ W.V.e) ⊗ₘ g) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom =
      (α_ K.hostObj K.hostObj Z').hom ≫ (K.hostObj ◁ (W.V.e ⊗ₘ g)) := by
    rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.associator_naturality]
  -- the common form: the first factor passed, then the second, then the two products
  have lhs : (W.V.e ⊗ₘ ((f ⊗ₘ g) ≫ K.hostMul)) ≫ K.hostMul =
      (α_ K.hostObj Z Z').inv ≫ (((W.V.e ⊗ₘ f) ≫ Cr.hostCable) ▷ Z') ≫
        (α_ K.hostObj K.hostObj Z').hom ≫ (K.hostObj ◁ ((W.V.e ⊗ₘ g) ≫ Cr.hostCable)) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (K.hostMul ▷ K.hostObj) ≫ K.hostMul := by
    conv_lhs =>
      rw [← tensor_comp_whiskerLeft, Category.assoc, Cr.hostMul_assoc',
        ← Category.assoc (W.V.e ⊗ₘ (f ⊗ₘ g)), MonoidalCategory.associator_inv_naturality,
        Category.assoc, ← Category.assoc ((W.V.e ⊗ₘ f) ⊗ₘ g), tensor_comp_whiskerRight, hf,
        reassoc_of% hX, ← Category.assoc (W.V.e ⊗ₘ f) Cr.hostCable, ← whiskerRight_comp_tensor,
        Category.assoc, ← tensor_comp_whiskerRight, Category.assoc, Cr.hostMul_assoc,
        reassoc_of% ha, ← MonoidalCategory.whiskerLeft_comp_assoc, hg,
        ← Category.assoc (W.V.e ⊗ₘ g) Cr.hostCable, MonoidalCategory.whiskerLeft_comp_assoc,
        Cr.hostMul_assoc']
  have rhs : (W.V.e ⊗ₘ ((f ⊗ₘ g) ≫ K.hostMul)) ≫ Cr.hostCable ≫ K.hostMul =
      (α_ K.hostObj Z Z').inv ≫ (((W.V.e ⊗ₘ f) ≫ Cr.hostCable) ▷ Z') ≫
        (α_ K.hostObj K.hostObj Z').hom ≫ (K.hostObj ◁ ((W.V.e ⊗ₘ g) ≫ Cr.hostCable)) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (K.hostMul ▷ K.hostObj) ≫ K.hostMul := by
    conv_lhs =>
      rw [← tensor_comp_whiskerLeft, Category.assoc, reassoc_of% Cr.hostCable_passed_mul,
        ← Category.assoc (W.V.e ⊗ₘ (f ⊗ₘ g)), MonoidalCategory.associator_inv_naturality,
        Category.assoc, ← Category.assoc ((W.V.e ⊗ₘ f) ⊗ₘ g), tensor_comp_whiskerRight, hX,
        ← Category.assoc (W.V.e ⊗ₘ f) Cr.hostCable, ← whiskerRight_comp_tensor, Category.assoc,
        reassoc_of% ha, ← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [lhs, rhs]

/-- **The range of the loop projection is closed under the product of the host** (Lemma 15.17). -/
theorem loopProjH_mul :
    (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ≫ K.hostMul ≫ W.whole.loopProjH =
      (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ≫ K.hostMul := by
  have hΛ : (W.V.e ⊗ₘ W.whole.loopProjH) ≫ K.hostMul =
      (W.V.e ⊗ₘ W.whole.loopProjH) ≫ Cr.hostCable ≫ K.hostMul :=
    (W.bimodule_comp_loopProjH_eq_iff W.hostCut_id W.whole.loopProjH (Category.comp_id _)).mp
      W.whole.loopProjH_idem
  have h := (W.bimodule_comp_loopProjH_eq_iff W.hostCut_id
    ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ≫ K.hostMul) (Category.comp_id _)).mpr
    (W.crossed_mul _ _ hΛ hΛ)
  rw [← Category.assoc]
  exact h

/-! #### The loop projection is a module map for the loops -/

/-- Right multiplication by a crossed-central map commutes with the left action of the vacuum. -/
theorem whiskerLeft_mul_cutLeft_id {Z : C} (ℓ : Z ⟶ K.hostObj) :
    (K.hostObj ◁ ((K.hostObj ◁ ℓ) ≫ K.hostMul)) ≫ W.cutLeft (𝟙 K.hostObj) =
      (α_ K.hostObj K.hostObj Z).inv ≫ (W.cutLeft (𝟙 K.hostObj) ▷ Z) ≫ (K.hostObj ◁ ℓ) ≫
        K.hostMul := by
  have core : (K.hostObj ◁ ((K.hostObj ◁ ℓ) ≫ K.hostMul)) ≫ (W.V.e ▷ K.hostObj) ≫ K.hostMul =
      (α_ K.hostObj K.hostObj Z).inv ≫ (((W.V.e ▷ K.hostObj) ≫ K.hostMul) ▷ Z) ≫
        (K.hostObj ◁ ℓ) ≫ K.hostMul := by
    calc (K.hostObj ◁ ((K.hostObj ◁ ℓ) ≫ K.hostMul)) ≫ (W.V.e ▷ K.hostObj) ≫ K.hostMul
        = (W.V.e ▷ (K.hostObj ⊗ Z)) ≫ (K.hostObj ◁ (K.hostObj ◁ ℓ)) ≫
            (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (K.hostMul ▷ K.hostObj) ≫ K.hostMul := by
          rw [MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
            Cr.hostMul_assoc']
      _ = (W.V.e ▷ (K.hostObj ⊗ Z)) ≫ (α_ K.hostObj K.hostObj Z).inv ≫ (K.hostMul ▷ Z) ≫
            (K.hostObj ◁ ℓ) ≫ K.hostMul := by
          rw [MonoidalCategory.associator_inv_naturality_right_assoc,
            MonoidalCategory.whisker_exchange_assoc]
      _ = _ := by monoidal
  unfold cutLeft
  rw [MonoidalCategory.tensorHom_id]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp]
  rw [core]

/-- Right multiplication by a crossed-central map commutes with the right action of the vacuum
converted by the passage. -/
theorem whiskerLeft_mul_cutPass_cutRight_id {Z : C} (ℓ : Z ⟶ K.hostObj)
    (hℓ : (W.V.e ⊗ₘ ℓ) ≫ K.hostMul = (W.V.e ⊗ₘ ℓ) ≫ Cr.hostCable ≫ K.hostMul) :
    (K.hostObj ◁ ((K.hostObj ◁ ℓ) ≫ K.hostMul)) ≫ W.cutPass (𝟙 K.hostObj) ≫
        W.cutRight (𝟙 K.hostObj) =
      ((α_ K.hostObj K.hostObj Z).inv ≫
        ((W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)) ▷ Z)) ≫
        (K.hostObj ◁ ℓ) ≫ K.hostMul := by
  have core : (K.hostObj ◁ ((K.hostObj ◁ ℓ) ≫ K.hostMul)) ≫ (W.V.e ▷ K.hostObj) ≫ Cr.hostCable ≫
      (K.hostObj ◁ W.V.e) ≫ K.hostMul =
      (α_ K.hostObj K.hostObj Z).inv ≫
        (((W.V.e ▷ K.hostObj) ≫ Cr.hostCable ≫ (K.hostObj ◁ W.V.e) ≫ K.hostMul) ▷ Z) ≫
        (K.hostObj ◁ ℓ) ≫ K.hostMul := by
    calc (K.hostObj ◁ ((K.hostObj ◁ ℓ) ≫ K.hostMul)) ≫ (W.V.e ▷ K.hostObj) ≫ Cr.hostCable ≫
          (K.hostObj ◁ W.V.e) ≫ K.hostMul
        = (W.V.e ▷ (K.hostObj ⊗ Z)) ≫ (K.hostObj ◁ (K.hostObj ◁ ℓ)) ≫
            (K.hostObj ◁ K.hostMul) ≫ Cr.hostCable ≫ (K.hostObj ◁ W.V.e) ≫ K.hostMul := by
          rw [MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
      _ = (W.V.e ▷ (K.hostObj ⊗ Z)) ≫ (K.hostObj ◁ (K.hostObj ◁ ℓ)) ≫
            (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (Cr.hostCable ▷ K.hostObj) ≫
            (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable) ≫
            (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (K.hostMul ▷ K.hostObj) ≫
            (K.hostObj ◁ W.V.e) ≫ K.hostMul := by
          rw [reassoc_of% Cr.hostCable_passed_mul]
      _ = (W.V.e ▷ (K.hostObj ⊗ Z)) ≫ (K.hostObj ◁ (K.hostObj ◁ ℓ)) ≫
            (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (Cr.hostCable ▷ K.hostObj) ≫
            (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable) ≫
            (K.hostObj ◁ (K.hostObj ◁ W.V.e)) ≫ (K.hostObj ◁ K.hostMul) ≫ K.hostMul := by
          rw [← MonoidalCategory.whisker_exchange_assoc (f := K.hostMul) (g := W.V.e),
            Cr.hostMul_assoc, ← MonoidalCategory.associator_inv_naturality_right_assoc,
            Iso.inv_hom_id_assoc]
      _ = (W.V.e ▷ (K.hostObj ⊗ Z)) ≫ (K.hostObj ◁ (K.hostObj ◁ ℓ)) ≫
            (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (Cr.hostCable ▷ K.hostObj) ≫
            (α_ K.hostObj K.hostObj K.hostObj).hom ≫
            (K.hostObj ◁ ((W.V.e ▷ K.hostObj) ≫ Cr.hostCable ≫ K.hostMul)) ≫ K.hostMul := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
            Category.assoc, ← reassoc_of% W.cable_passing_vac]
      _ = (W.V.e ▷ (K.hostObj ⊗ Z)) ≫ (α_ K.hostObj K.hostObj Z).inv ≫ (Cr.hostCable ▷ Z) ≫
            (α_ K.hostObj K.hostObj Z).hom ≫ (K.hostObj ◁ (K.hostObj ◁ ℓ)) ≫
            (K.hostObj ◁ ((W.V.e ▷ K.hostObj) ≫ Cr.hostCable ≫ K.hostMul)) ≫ K.hostMul := by
          rw [MonoidalCategory.associator_inv_naturality_right_assoc,
            MonoidalCategory.whisker_exchange_assoc,
            MonoidalCategory.associator_naturality_right_assoc]
      _ = (W.V.e ▷ (K.hostObj ⊗ Z)) ≫ (α_ K.hostObj K.hostObj Z).inv ≫ (Cr.hostCable ▷ Z) ≫
            (α_ K.hostObj K.hostObj Z).hom ≫
            (K.hostObj ◁ ((W.V.e ⊗ₘ ℓ) ≫ Cr.hostCable ≫ K.hostMul)) ≫ K.hostMul := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whisker_exchange_assoc,
            ← MonoidalCategory.tensorHom_def_assoc]
      _ = (W.V.e ▷ (K.hostObj ⊗ Z)) ≫ (α_ K.hostObj K.hostObj Z).inv ≫ (Cr.hostCable ▷ Z) ≫
            (α_ K.hostObj K.hostObj Z).hom ≫ (K.hostObj ◁ (W.V.e ▷ Z)) ≫
            (K.hostObj ◁ (K.hostObj ◁ ℓ)) ≫ (K.hostObj ◁ K.hostMul) ≫ K.hostMul := by
          rw [← hℓ, MonoidalCategory.tensorHom_def, Category.assoc,
            MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
      _ = (W.V.e ▷ (K.hostObj ⊗ Z)) ≫ (α_ K.hostObj K.hostObj Z).inv ≫ (Cr.hostCable ▷ Z) ≫
            (α_ K.hostObj K.hostObj Z).hom ≫ (K.hostObj ◁ (W.V.e ▷ Z)) ≫
            (α_ K.hostObj K.hostObj Z).inv ≫ (K.hostMul ▷ Z) ≫ (K.hostObj ◁ ℓ) ≫ K.hostMul := by
          rw [Cr.hostMul_assoc', MonoidalCategory.associator_inv_naturality_right_assoc,
            MonoidalCategory.whisker_exchange_assoc]
      _ = _ := by monoidal
  unfold cutPass cutRight
  rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp, Category.assoc]
  rw [core]

/-- **The vacuum cup passes the host literally**: its two legs passed through the host by the passage
of the whole host. -/
theorem cup_pass_whole : (λ_ K.hostObj).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj) ≫
    (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.cutPass (𝟙 K.hostObj)) ≫
    (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutPass (𝟙 K.hostObj) ▷ K.hostObj) ≫
    (α_ K.hostObj K.hostObj K.hostObj).hom =
      (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ (W.V.unit ≫ D.adjoint W.V.mul)) := by
  have hc : (W.V.unit ≫ D.adjoint W.V.mul) ≫ (W.V.e ⊗ₘ W.V.e) = W.V.unit ≫ D.adjoint W.V.mul :=
    W.V.toRangePassage.cup_tensor
  have h0 := Cr.hostCable_passing_cup
  simp only [CutCrossingsCore.hostCable3, Category.assoc, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp] at h0
  rw [W.cutPass_pair W.hostCut_id, ← Category.assoc ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj),
    whiskerRight_comp_tensor, MonoidalCategory.tensorHom_id, hc, W.vac_cup]
  simp only [Category.assoc, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  rw [← MonoidalCategory.tensorHom_id (W.V.e ⊗ₘ W.V.e) K.hostObj,
    W.cable_pair_proj (𝟙 K.hostObj) W.hostCut_id.vac_cable, reassoc_of% h0,
    MonoidalCategory.id_tensorHom]

/-- **The loop projection is a right module map for the loops** (Lemma 15.17): for `ℓ` crossed-central,
`Λ(x ℓ) = Λ(x) ℓ`. -/
theorem loopProjH_mul_right {Z : C} (ℓ : Z ⟶ K.hostObj)
    (hℓ : (W.V.e ⊗ₘ ℓ) ≫ K.hostMul = (W.V.e ⊗ₘ ℓ) ≫ Cr.hostCable ≫ K.hostMul) :
    ((K.hostObj ◁ ℓ) ≫ K.hostMul) ≫ W.whole.loopProjH =
      (W.whole.loopProjH ▷ Z) ≫ (K.hostObj ◁ ℓ) ≫ K.hostMul := by
  rw [RangeBimodule.loopProjH_eq]
  simp only [RangeBimodule.crossH, whole, bimodule_pass, bimodule_right, bimodule_left]
  calc ((K.hostObj ◁ ℓ) ≫ K.hostMul) ≫ (λ_ K.hostObj).inv ≫
        ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫
        W.cutLeft (𝟙 K.hostObj)
      = (λ_ (K.hostObj ⊗ Z)).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ (K.hostObj ⊗ Z)) ≫
        (α_ K.hostObj K.hostObj (K.hostObj ⊗ Z)).hom ≫
        (K.hostObj ◁ ((K.hostObj ◁ ((K.hostObj ◁ ℓ) ≫ K.hostMul)) ≫
          W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫ W.cutLeft (𝟙 K.hostObj) := by
        rw [MonoidalCategory.leftUnitor_inv_naturality_assoc,
          MonoidalCategory.whisker_exchange_assoc,
          MonoidalCategory.associator_naturality_right_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = (λ_ (K.hostObj ⊗ Z)).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ (K.hostObj ⊗ Z)) ≫
        (α_ K.hostObj K.hostObj (K.hostObj ⊗ Z)).hom ≫
        (K.hostObj ◁ ((α_ K.hostObj K.hostObj Z).inv ≫
          ((W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)) ▷ Z))) ≫
        (K.hostObj ◁ ((K.hostObj ◁ ℓ) ≫ K.hostMul)) ≫ W.cutLeft (𝟙 K.hostObj) := by
        rw [W.whiskerLeft_mul_cutPass_cutRight_id ℓ hℓ, MonoidalCategory.whiskerLeft_comp_assoc]
    _ = (λ_ (K.hostObj ⊗ Z)).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ (K.hostObj ⊗ Z)) ≫
        (α_ K.hostObj K.hostObj (K.hostObj ⊗ Z)).hom ≫
        (K.hostObj ◁ ((α_ K.hostObj K.hostObj Z).inv ≫
          ((W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)) ▷ Z))) ≫
        (α_ K.hostObj K.hostObj Z).inv ≫ (W.cutLeft (𝟙 K.hostObj) ▷ Z) ≫ (K.hostObj ◁ ℓ) ≫
        K.hostMul := by
        rw [W.whiskerLeft_mul_cutLeft_id ℓ]
    _ = _ := by monoidal

/-- The whole loop projection commutes with the passage of the identity cut. -/
theorem whole_loopProjH_passage :
    (K.hostObj ◁ W.whole.loopProjH) ≫ W.cutPass (𝟙 K.hostObj) =
      W.cutPass (𝟙 K.hostObj) ≫ (W.whole.loopProjH ▷ K.hostObj) :=
  W.whole.loopProjH_passage

/-- On the whole loop projection, the left action equals the passage followed by the right action. -/
theorem whole_loopProjH_crossed :
    (K.hostObj ◁ W.whole.loopProjH) ≫ W.cutLeft (𝟙 K.hostObj) =
      (K.hostObj ◁ W.whole.loopProjH) ≫ W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj) :=
  W.whole.loopProjH_crossed

/-- The left action of the vacuum on the whole host is associative with the host product. -/
theorem whiskerLeft_hostMul_cutLeft_id :
    (K.hostObj ◁ K.hostMul) ≫ W.cutLeft (𝟙 K.hostObj) =
      (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutLeft (𝟙 K.hostObj) ▷ K.hostObj) ≫
        K.hostMul := by
  have core : (K.hostObj ◁ K.hostMul) ≫ (W.V.e ▷ K.hostObj) ≫ K.hostMul =
      (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (((W.V.e ▷ K.hostObj) ≫ K.hostMul) ▷ K.hostObj) ≫
        K.hostMul := by
    rw [MonoidalCategory.whisker_exchange_assoc, Cr.hostMul_assoc',
      MonoidalCategory.associator_inv_naturality_left_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc]
  unfold cutLeft
  rw [MonoidalCategory.tensorHom_id]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp]
  rw [core]

/-- The right action of the vacuum followed by the host product is the left action inside. -/
theorem cutRight_id_whiskerRight_hostMul :
    (W.cutRight (𝟙 K.hostObj) ▷ K.hostObj) ≫ K.hostMul =
      (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.cutLeft (𝟙 K.hostObj)) ≫
        K.hostMul := by
  have core : (((K.hostObj ◁ W.V.e) ≫ K.hostMul) ▷ K.hostObj) ≫ K.hostMul =
      (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ ((W.V.e ▷ K.hostObj) ≫ K.hostMul)) ≫ K.hostMul := by
    rw [MonoidalCategory.comp_whiskerRight_assoc, Cr.hostMul_assoc,
      MonoidalCategory.associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
  unfold cutRight cutLeft
  rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
    Linear.smul_comp]
  rw [core]

/-- Left multiplication by a map `ℓ` and the right action converted by the passage: the vacuum passes
`ℓ` first. -/
theorem whiskerLeft_mulLeft_cutPass_cutRight_id {Z : C} (ℓ : Z ⟶ K.hostObj) :
    (K.hostObj ◁ ((ℓ ▷ K.hostObj) ≫ K.hostMul)) ≫ W.cutPass (𝟙 K.hostObj) ≫
        W.cutRight (𝟙 K.hostObj) =
      ((α_ K.hostObj Z K.hostObj).inv ≫
        (((K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj)) ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)))) ≫ K.hostMul := by
  have hcP : Cr.hostCable ≫ (K.hostObj ◁ W.V.e) ≫ K.hostMul =
      (W.V.e ▷ K.hostObj) ≫ Cr.hostCable ≫ (K.hostObj ◁ W.V.e) ≫ K.hostMul := by
    rw [reassoc_of% W.cable_passing_vac, ← MonoidalCategory.whiskerLeft_comp_assoc, W.vac_idem]
  have core : (K.hostObj ◁ ((ℓ ▷ K.hostObj) ≫ K.hostMul)) ≫ (W.V.e ▷ K.hostObj) ≫
      Cr.hostCable ≫ (K.hostObj ◁ W.V.e) ≫ K.hostMul =
      (α_ K.hostObj Z K.hostObj).inv ≫
        (((K.hostObj ◁ ℓ) ≫ (W.V.e ▷ K.hostObj) ≫ Cr.hostCable) ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ ((W.V.e ▷ K.hostObj) ≫ Cr.hostCable ≫ (K.hostObj ◁ W.V.e) ≫ K.hostMul)) ≫
        K.hostMul := by
    calc (K.hostObj ◁ ((ℓ ▷ K.hostObj) ≫ K.hostMul)) ≫ (W.V.e ▷ K.hostObj) ≫
          Cr.hostCable ≫ (K.hostObj ◁ W.V.e) ≫ K.hostMul
        = (W.V.e ▷ (Z ⊗ K.hostObj)) ≫ (K.hostObj ◁ (ℓ ▷ K.hostObj)) ≫
            (K.hostObj ◁ K.hostMul) ≫ Cr.hostCable ≫ (K.hostObj ◁ W.V.e) ≫ K.hostMul := by
          rw [MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
      _ = (W.V.e ▷ (Z ⊗ K.hostObj)) ≫ (K.hostObj ◁ (ℓ ▷ K.hostObj)) ≫
            (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (Cr.hostCable ▷ K.hostObj) ≫
            (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable) ≫
            (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (K.hostMul ▷ K.hostObj) ≫
            (K.hostObj ◁ W.V.e) ≫ K.hostMul := by
          rw [reassoc_of% Cr.hostCable_passed_mul]
      _ = (W.V.e ▷ (Z ⊗ K.hostObj)) ≫ (K.hostObj ◁ (ℓ ▷ K.hostObj)) ≫
            (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (Cr.hostCable ▷ K.hostObj) ≫
            (α_ K.hostObj K.hostObj K.hostObj).hom ≫
            (K.hostObj ◁ (Cr.hostCable ≫ (K.hostObj ◁ W.V.e) ≫ K.hostMul)) ≫ K.hostMul := by
          rw [← MonoidalCategory.whisker_exchange_assoc (f := K.hostMul) (g := W.V.e),
            Cr.hostMul_assoc, ← MonoidalCategory.associator_inv_naturality_right_assoc,
            Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
            ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc]
      _ = (W.V.e ▷ (Z ⊗ K.hostObj)) ≫ (K.hostObj ◁ (ℓ ▷ K.hostObj)) ≫
            (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (Cr.hostCable ▷ K.hostObj) ≫
            (α_ K.hostObj K.hostObj K.hostObj).hom ≫
            (K.hostObj ◁ ((W.V.e ▷ K.hostObj) ≫ Cr.hostCable ≫ (K.hostObj ◁ W.V.e) ≫
              K.hostMul)) ≫ K.hostMul := by
          conv_lhs => rw [hcP]
      _ = (α_ K.hostObj Z K.hostObj).inv ≫
            (((W.V.e ▷ Z) ≫ (K.hostObj ◁ ℓ) ≫ Cr.hostCable) ▷ K.hostObj) ≫
            (α_ K.hostObj K.hostObj K.hostObj).hom ≫
            (K.hostObj ◁ ((W.V.e ▷ K.hostObj) ≫ Cr.hostCable ≫ (K.hostObj ◁ W.V.e) ≫
              K.hostMul)) ≫ K.hostMul := by
          monoidal
      _ = _ := by
          rw [← MonoidalCategory.whisker_exchange_assoc (f := W.V.e) (g := ℓ)]
  unfold cutPass cutRight
  rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
  simp only [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp, Category.assoc]
  rw [core]

/-- The vacuum cup passes a map into the host literally. -/
theorem cup_pass_whole_map {Z : C} (ℓ : Z ⟶ K.hostObj) :
    (λ_ Z).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ Z) ≫ (α_ K.hostObj K.hostObj Z).hom ≫
      (K.hostObj ◁ ((K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj))) ≫
      (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutPass (𝟙 K.hostObj) ▷ K.hostObj) ≫
      (α_ K.hostObj K.hostObj K.hostObj).hom =
    ℓ ≫ (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ (W.V.unit ≫ D.adjoint W.V.mul)) := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc, ← W.cup_pass_whole,
    MonoidalCategory.leftUnitor_inv_naturality_assoc, MonoidalCategory.whisker_exchange_assoc,
    MonoidalCategory.associator_naturality_right_assoc]

/-- **The loop projection is a left module map for the loops** (Lemma 15.17): for `ℓ` in the range of
the loop projection, `Λ(ℓ x) = ℓ Λ(x)`. -/
theorem loopProjH_mul_left {Z : C} (ℓ : Z ⟶ K.hostObj) (hℓ : ℓ ≫ W.whole.loopProjH = ℓ) :
    ((ℓ ▷ K.hostObj) ≫ K.hostMul) ≫ W.whole.loopProjH =
      (Z ◁ W.whole.loopProjH) ≫ (ℓ ▷ K.hostObj) ≫ K.hostMul := by
  have hR : (K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj) =
      (K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj) ≫ (W.whole.loopProjH ▷ K.hostObj) := by
    rw [← W.whole_loopProjH_passage, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hℓ]
  have hX := W.whole_loopProjH_crossed
  have hT := W.cup_pass_whole_map ℓ
  conv_lhs => rw [RangeBimodule.loopProjH_eq]
  conv_rhs => rw [RangeBimodule.loopProjH_eq]
  simp only [RangeBimodule.crossH, whole, bimodule_pass, bimodule_right, bimodule_left]
  calc ((ℓ ▷ K.hostObj) ≫ K.hostMul) ≫ (λ_ K.hostObj).inv ≫
        ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫
        W.cutLeft (𝟙 K.hostObj)
      = (λ_ (Z ⊗ K.hostObj)).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ (Z ⊗ K.hostObj)) ≫
        (α_ K.hostObj K.hostObj (Z ⊗ K.hostObj)).hom ≫
        (K.hostObj ◁ ((α_ K.hostObj Z K.hostObj).inv ≫
          (((K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj)) ▷ K.hostObj) ≫
          (α_ K.hostObj K.hostObj K.hostObj).hom ≫
          (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))))) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutLeft (𝟙 K.hostObj) ▷ K.hostObj) ≫
        K.hostMul := by
        rw [MonoidalCategory.leftUnitor_inv_naturality_assoc,
          MonoidalCategory.whisker_exchange_assoc,
          MonoidalCategory.associator_naturality_right_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, W.whiskerLeft_mulLeft_cutPass_cutRight_id ℓ,
          MonoidalCategory.whiskerLeft_comp_assoc, W.whiskerLeft_hostMul_cutLeft_id]
    _ = (λ_ (Z ⊗ K.hostObj)).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ (Z ⊗ K.hostObj)) ≫
        (α_ K.hostObj K.hostObj (Z ⊗ K.hostObj)).hom ≫
        (K.hostObj ◁ ((α_ K.hostObj Z K.hostObj).inv ≫
          (((K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj)) ▷ K.hostObj) ≫
          (α_ K.hostObj K.hostObj K.hostObj).hom)) ≫
        (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv ≫
        ((K.hostObj ⊗ K.hostObj) ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫
        (W.cutLeft (𝟙 K.hostObj) ▷ K.hostObj) ≫ K.hostMul := by
        monoidal
    _ = (λ_ (Z ⊗ K.hostObj)).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ (Z ⊗ K.hostObj)) ≫
        (α_ K.hostObj K.hostObj (Z ⊗ K.hostObj)).hom ≫
        (K.hostObj ◁ ((α_ K.hostObj Z K.hostObj).inv ≫
          (((K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj) ≫ (W.whole.loopProjH ▷ K.hostObj)) ▷
            K.hostObj) ≫
          (α_ K.hostObj K.hostObj K.hostObj).hom)) ≫
        (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv ≫
        (W.cutLeft (𝟙 K.hostObj) ▷ (K.hostObj ⊗ K.hostObj)) ≫
        (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫ K.hostMul := by
        rw [MonoidalCategory.whisker_exchange_assoc, ← hR]
    _ = (λ_ (Z ⊗ K.hostObj)).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ (Z ⊗ K.hostObj)) ≫
        (α_ K.hostObj K.hostObj (Z ⊗ K.hostObj)).hom ≫
        (K.hostObj ◁ ((α_ K.hostObj Z K.hostObj).inv ≫
          (((K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj)) ▷ K.hostObj) ≫
          (α_ K.hostObj K.hostObj K.hostObj).hom)) ≫
        (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv ≫
        (((K.hostObj ◁ W.whole.loopProjH) ≫ W.cutLeft (𝟙 K.hostObj)) ▷
          (K.hostObj ⊗ K.hostObj)) ≫
        (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫ K.hostMul := by
        monoidal
    _ = (λ_ (Z ⊗ K.hostObj)).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ (Z ⊗ K.hostObj)) ≫
        (α_ K.hostObj K.hostObj (Z ⊗ K.hostObj)).hom ≫
        (K.hostObj ◁ ((α_ K.hostObj Z K.hostObj).inv ≫
          (((K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj) ≫ (W.whole.loopProjH ▷ K.hostObj)) ▷
            K.hostObj) ≫
          (α_ K.hostObj K.hostObj K.hostObj).hom)) ≫
        (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv ≫
        ((W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)) ▷ (K.hostObj ⊗ K.hostObj)) ≫
        (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫ K.hostMul := by
        rw [hX]
        monoidal
    _ = (λ_ (Z ⊗ K.hostObj)).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ (Z ⊗ K.hostObj)) ≫
        (α_ K.hostObj K.hostObj (Z ⊗ K.hostObj)).hom ≫
        (K.hostObj ◁ ((α_ K.hostObj Z K.hostObj).inv ≫
          (((K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj)) ▷ K.hostObj) ≫
          (α_ K.hostObj K.hostObj K.hostObj).hom)) ≫
        (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv ≫
        (W.cutPass (𝟙 K.hostObj) ▷ (K.hostObj ⊗ K.hostObj)) ≫
        ((K.hostObj ⊗ K.hostObj) ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.cutLeft (𝟙 K.hostObj)) ≫
        K.hostMul := by
        rw [← hR, MonoidalCategory.comp_whiskerRight_assoc (W.cutPass (𝟙 K.hostObj))
            (W.cutRight (𝟙 K.hostObj)),
          ← MonoidalCategory.whisker_exchange_assoc (f := W.cutRight (𝟙 K.hostObj)),
          W.cutRight_id_whiskerRight_hostMul]
    _ = (((λ_ Z).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ Z) ≫ (α_ K.hostObj K.hostObj Z).hom ≫
          (K.hostObj ◁ ((K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj))) ≫
          (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutPass (𝟙 K.hostObj) ▷ K.hostObj) ≫
          (α_ K.hostObj K.hostObj K.hostObj).hom) ▷ K.hostObj) ≫
        (α_ K.hostObj (K.hostObj ⊗ K.hostObj) K.hostObj).hom ≫
        (K.hostObj ◁ (α_ K.hostObj K.hostObj K.hostObj).hom) ≫
        (K.hostObj ◁ (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)))) ≫
        (K.hostObj ◁ W.cutLeft (𝟙 K.hostObj)) ≫ K.hostMul := by
        monoidal
    _ = ((ℓ ≫ (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ (W.V.unit ≫ D.adjoint W.V.mul))) ▷ K.hostObj) ≫
        (α_ K.hostObj (K.hostObj ⊗ K.hostObj) K.hostObj).hom ≫
        (K.hostObj ◁ (α_ K.hostObj K.hostObj K.hostObj).hom) ≫
        (K.hostObj ◁ (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)))) ≫
        (K.hostObj ◁ W.cutLeft (𝟙 K.hostObj)) ≫ K.hostMul := by
        rw [hT]
    _ = _ := by
        rw [MonoidalCategory.whisker_exchange_assoc]
        monoidal

/-- On the whole loop projection, the host multiplication with the vacuum is crossed by the host
    cable. -/
theorem whole_crossed :
    (W.V.e ⊗ₘ W.whole.loopProjH) ≫ K.hostMul =
      (W.V.e ⊗ₘ W.whole.loopProjH) ≫ Cr.hostCable ≫ K.hostMul :=
  (W.bimodule_comp_loopProjH_eq_iff W.hostCut_id W.whole.loopProjH (Category.comp_id _)).mp
    W.whole.loopProjH_idem

/-- **The host cup is symmetric for the loop projection** (Lemma 15.17 and its proof: the range `L` is a unital
adjoint-closed graded algebra, adjoint closure following from the pairing identity and orthogonality): the cup
pairs the range of `Λ` with itself, `η m^* (Λ ⊗ 1) = η m^* (1 ⊗ Λ)`. -/
theorem cup_loopProjH_symm :
    (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul) ≫
        (W.whole.loopProjH ▷ K.hostObj) =
      (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul) ≫
        (K.hostObj ◁ W.whole.loopProjH) := by
  have hΛadj : D.adjoint W.whole.loopProjH = W.whole.loopProjH := W.whole.adjoint_loopProjH
  have hη : (λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit) ≫ W.whole.loopProjH =
      (λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit) := by
    simpa only [Category.assoc] using W.hostUnit_loopProjH
  have hL := congrArg D.adjoint (W.loopProjH_mul_left W.whole.loopProjH W.whole.loopProjH_idem)
  have hR := congrArg D.adjoint (W.loopProjH_mul_right W.whole.loopProjH W.whole_crossed)
  simp only [D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight, hΛadj,
    Category.assoc] at hL hR
  simp only [Category.assoc]
  calc (λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit) ≫ D.adjoint K.hostMul ≫
        (W.whole.loopProjH ▷ K.hostObj)
      = (λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit) ≫ W.whole.loopProjH ≫
        D.adjoint K.hostMul ≫ (W.whole.loopProjH ▷ K.hostObj) := by
        rw [reassoc_of% hη]
    _ = (λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit) ≫ D.adjoint K.hostMul ≫
        (W.whole.loopProjH ▷ K.hostObj) ≫ (K.hostObj ◁ W.whole.loopProjH) := by
        rw [hL]
    _ = (λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit) ≫ D.adjoint K.hostMul ≫
        (K.hostObj ◁ W.whole.loopProjH) ≫ (W.whole.loopProjH ▷ K.hostObj) := by
        rw [← MonoidalCategory.whisker_exchange]
    _ = (λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit) ≫ W.whole.loopProjH ≫
        D.adjoint K.hostMul ≫ (K.hostObj ◁ W.whole.loopProjH) := by
        rw [hR]
    _ = (λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit) ≫ D.adjoint K.hostMul ≫
        (K.hostObj ◁ W.whole.loopProjH) := by
        rw [reassoc_of% hη]

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
