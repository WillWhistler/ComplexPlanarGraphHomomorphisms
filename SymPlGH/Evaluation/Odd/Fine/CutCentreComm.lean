module

public import SymPlGH.Evaluation.Odd.Fine.CutLoopProducts
public import SymPlGH.Evaluation.Odd.Structure.BlockUnits

/-!
# The loops of grade zero commute with the natural ones (Lemma 15.17)

Lemma 15.17 and its proof (the code is even and commutative, and its maps are composites of `Z`, `μ`, `ι` and
their adjoints, so it is actual; the crossed centralizer `L(X)` is the equalizer of `λ` and `κ := ρ c`;
`u_h = b μ(Λ_(-h) ⊗ Λ_h) μ^* ι`, and this cup is the centre control since `Λ_0 = Z`; the passage of a word of
the symmetric family through `C` is the cable of the fine passages).

At a cut with the vacuum `W`, `Λ_g` the loop projection of the grade `g`:

* `CutVacuumCentre.natural_piece_loopProjH`, `CutStrands.natural_hostCup`, `CutVacuumCentre.natural_cupLoops`: the
  loop projections of the grades, the host cup and the products `μ (Λ_a ⊗ Λ_b) μ^* η` of the cup cut by two loop
  projections (the supports of the loop products of Lemma 15.17) are natural for both strands: they are composites of
  the host product, unit and grades, the vacuum projection, the host cable and their adjoints;
* `CutCrossingsCore.cable_state_of_natural`: the host cable passes a state natural for both strands literally,
  `c (s ⊗ t) = t ⊗ s`;
* `CutVacuumCentre.loop_zero_crossed`: a loop of grade zero is crossed-central, `(P ⊗ t) μ = (P ⊗ t) c μ`;
* `CutVacuumCentre.rmul_comm_of_natural`: **a state of the vacuum commutes with a natural loop of grade zero**,
  `s · t = μ c (s ⊗ t) = t · s`; `loop_rmul_comm_of_natural`, the same for two loops of grade zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces.Pair.DetectorPassage (natural_comp natural_associator natural_whiskerLeft
  natural_whiskerRight natural_leftUnitor_inv natural_tensorHom natural_adjoint natural_smul)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutCrossingsCore

variable {K : CutStrands R} (Cr : CutCrossingsCore K)

/-- **The host cable passes a natural state literally**: if `t` is natural for both strands, then
`c (s ⊗ t) = t ⊗ s` for every state `s` of the host. -/
theorem cable_state_of_natural {t : 𝟙_ C ⟶ K.hostObj} (ht : ∀ p, (Cr.Xs p).Natural t) (s : 𝟙_ C ⟶ K.hostObj) :
    (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t) ≫ Cr.hostCable = (λ_ (𝟙_ C)).inv ≫ (t ⊗ₘ s) := by
  have h : (K.hostObj ◁ t) ≫ Cr.hostCable = ((ρ_ K.hostObj).hom ≫ (λ_ K.hostObj).inv) ≫ (t ▷ K.hostObj) := by
    have h0 := Cr.hostDetector_natural ht
    unfold DetectorPassage.Natural at h0
    rw [Cr.hostDetector.unit] at h0
    exact h0
  rw [MonoidalCategory.tensorHom_def, Category.assoc, h]
  simp only [Category.assoc]
  rw [MonoidalCategory.rightUnitor_naturality_assoc, ← MonoidalCategory.unitors_equal, Iso.inv_hom_id_assoc,
    MonoidalCategory.leftUnitor_inv_naturality_assoc, MonoidalCategory.whisker_exchange,
    MonoidalCategory.tensorHom_def]

end CutCrossingsCore

namespace CutStrands

variable {K : CutStrands R} (Cr : CutCrossingsCore K)

/-- **The host cup is natural for both strands.** -/
theorem natural_hostCup (p : Bool) : (Cr.Xs p).Natural K.hostCup :=
  natural_comp (Cr.strand_natural_hostUnit p) (natural_adjoint (Cr.strand_natural_hostMul p))

end CutStrands

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- Both strands are natural for the vacuum projection. -/
theorem natural_e (p : Bool) : (Cr.Xs p).Natural W.V.e := by
  rw [W.e_eq]
  exact Cr.strand_natural_vacProj p

/-- Both strands are natural for the vacuum multiplication. -/
theorem natural_mul (p : Bool) : (Cr.Xs p).Natural W.V.mul := by
  rw [W.mul_eq]
  exact natural_smul _ (natural_comp (natural_tensorHom (W.natural_e p) (W.natural_e p))
    (natural_comp (Cr.strand_natural_hostMul p) (W.natural_e p)))

/-- Both strands are natural for the vacuum unit. -/
theorem natural_unit (p : Bool) : (Cr.Xs p).Natural W.V.unit := by
  rw [W.unit_eq]
  exact natural_smul _ (Cr.strand_natural_hostUnit p)

/-- **The loop projection of a grade is natural for both strands.** -/
theorem natural_piece_loopProjH (p : Bool) (g : K.KR.ι × K.KL.ι) : (Cr.Xs p).Natural (W.piece g).loopProjH := by
  have hP := Cr.strand_natural_hostProj p g
  have hE := W.natural_e p
  have hμ := Cr.strand_natural_hostMul p
  have hc : (Cr.Xs p).Natural Cr.hostCable := Cr.strand_natural_cablePass p K.hostObj
  show (Cr.Xs p).Natural (W.bimodule (W.hostCut_proj g)).loopProjH
  rw [RangeBimodule.loopProjH_eq]
  unfold RangeBimodule.crossH
  simp only [bimodule_left, bimodule_right, bimodule_pass, cutLeft, cutRight, cutPass]
  exact natural_comp (natural_leftUnitor_inv _) (natural_comp
    (natural_whiskerRight (natural_comp (W.natural_unit p) (natural_adjoint (W.natural_mul p))) _)
    (natural_comp (natural_associator _ _ _) (natural_comp
      (natural_whiskerLeft _ (natural_comp (natural_comp (natural_tensorHom hE hP) hc)
        (natural_smul _ (natural_comp (natural_tensorHom hP hE) hμ))))
      (natural_smul _ (natural_comp (natural_tensorHom hE hP) hμ)))))

/-- **The host cup cut by two loop projections, multiplied, is natural for both strands**: the supports
`μ (Λ_(-a) ⊗ Λ_a) μ^* η` of the loop products of Lemma 15.17. -/
theorem natural_cupLoops (p : Bool) (a b : K.KR.ι × K.KL.ι) :
    (Cr.Xs p).Natural (K.hostCup ≫ ((W.piece a).loopProjH ⊗ₘ (W.piece b).loopProjH) ≫ K.hostMul) :=
  natural_comp (CutStrands.natural_hostCup Cr p) (natural_comp
    (natural_tensorHom (W.natural_piece_loopProjH p a) (W.natural_piece_loopProjH p b))
    (Cr.strand_natural_hostMul p))

/-- **A loop of grade zero is crossed-central** (Lemma 15.17): `(P ⊗ t) μ = (P ⊗ t) c μ`. -/
theorem loop_zero_crossed {t : 𝟙_ C ⟶ K.hostObj} (ht : t ≫ (W.piece 0).loopProjH = t) :
    (W.V.e ⊗ₘ t) ≫ K.hostMul = (W.V.e ⊗ₘ t) ≫ Cr.hostCable ≫ K.hostMul := by
  have hv : t ≫ K.hostProj 0 = t := by
    rw [← ht, Category.assoc, W.piece_loopProjH_proj]
  exact (W.bimodule_comp_loopProjH_eq_iff (W.hostCut_proj 0) t hv).mp ht

private theorem state_rmul_tensor (s t : 𝟙_ C ⟶ K.hostObj) :
    s ≫ stateRMul K.hostMul t = (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t) ≫ K.hostMul := by
  unfold stateRMul
  rw [MonoidalCategory.rightUnitor_inv_naturality_assoc, ← MonoidalCategory.tensorHom_def_assoc,
    MonoidalCategory.unitors_inv_equal]

/-- **A state of the vacuum commutes with a natural loop of grade zero** (Lemma 15.17): for `s` in the vacuum and
`t` fixed by `Λ_0` and natural for both strands, `s · t = μ c (s ⊗ t) = t · s`. -/
theorem rmul_comm_of_natural {s t : 𝟙_ C ⟶ K.hostObj} (hs : s ≫ K.hostProj 0 = s)
    (ht : t ≫ (W.piece 0).loopProjH = t) (hnat : ∀ p, (Cr.Xs p).Natural t) :
    s ≫ stateRMul K.hostMul t = t ≫ stateRMul K.hostMul s := by
  have hse : s ≫ W.V.e = s := by rw [W.e_proj_zero]; exact hs
  have hst : s ⊗ₘ t = (s ⊗ₘ 𝟙 (𝟙_ C)) ≫ (W.V.e ⊗ₘ t) := by
    rw [tensorHom_comp_tensorHom, hse, Category.id_comp]
  have hc : (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t) ≫ K.hostMul = (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t) ≫ Cr.hostCable ≫ K.hostMul := by
    rw [hst, Category.assoc, Category.assoc, W.loop_zero_crossed ht]
  rw [state_rmul_tensor, state_rmul_tensor, hc, ← Category.assoc (s ⊗ₘ t), ← Category.assoc,
    Cr.cable_state_of_natural hnat s, Category.assoc]

/-- **Two loops of grade zero commute when one is natural**: the form of `rmul_comm_of_natural` on the loops of
grade zero, such as the supports of Lemma 15.17. -/
theorem loop_rmul_comm_of_natural {s t : 𝟙_ C ⟶ K.hostObj} (hs : s ≫ (W.piece 0).loopProjH = s)
    (ht : t ≫ (W.piece 0).loopProjH = t) (hnat : ∀ p, (Cr.Xs p).Natural t) :
    s ≫ stateRMul K.hostMul t = t ≫ stateRMul K.hostMul s :=
  W.rmul_comm_of_natural (by rw [← hs, Category.assoc, W.piece_loopProjH_proj]) ht hnat

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
