module

public import SymPlGH.Evaluation.Odd.Fine.WordBridge
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAlgebra

/-!
# The structure maps of a carried cut are the realizations of the old ones

Let `B` be a realization of words between two balanced word categories (`WordBridge`), and carry a cut `K` along it
(`WordBridge.cutStrands`), giving the cut `K'`. Take crossings `Cr'` of `K'` whose host cable is the realization of the
host cable of crossings `Cr` of `K`, and a vacuum `W'` of `Cr'` whose projection, product and unit are the
realizations of those of a vacuum `W` of `Cr`, with the same scales (`CarriedVacuumData`). Then:

* `strand_positionGroup`: the positions of a carried strand component carry the same group (the group is fixed by
  the fusion of the positions, `positionGroup_eq_of_fusion`);
* `carried_hostProj`, `carried_totalZero`: the grade projections and the total-zero projection of `K'` are the
  realizations;
* `CarriedVacuumData.loopProjH`, `CarriedVacuumData.jUncutRange`: the loop projection of the whole host and the range
  of the comparison code before the end cuts are the realizations;
* `CarriedVacuumData.pairMulRaw`, `CarriedVacuumData.jMul`: the product (2), before and after scaling, is the
  realization;
* `CarriedVacuumData.j_gram`: **a scalar Gram of the product of the comparison code on its range is kept**: the
  number is the same at `W'` as at `W`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces

section Group

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

/-- **The group of the positions of a strand component is fixed by the fusion**: any abelian group on the positions
whose sums are where the splits land (`Π_(a+b) S_ab = S_ab`) is the position group. -/
theorem positionGroup_eq_of_fusion (K : StrandComponent R) (G : AddCommGroup K.ι)
    (hG : ∀ a b : K.ι, K.proj (letI := G; a + b) ≫ K.split a b = K.split a b) :
    K.positionGroup = G := by
  refine AddCommGroup.ext (funext fun a => funext fun b => ?_)
  obtain ⟨-, h1, h2⟩ := K.positionGroup_spec
  have hs : ((K.s : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast K.s_pos.ne')
  set c₁ : K.ι := (letI := K.positionGroup; a + b) with hc₁
  set c₂ : K.ι := (letI := G; a + b) with hc₂
  change c₁ = c₂
  have hsplit : K.split a b ≠ 0 := by
    intro h0
    have e := h2 a b
    rw [h0, Limits.zero_comp] at e
    exact K.proj_ne_zero c₁ ((smul_eq_zero.mp e.symm).resolve_left hs)
  by_contra hne
  apply hsplit
  have e1 : K.proj c₁ ≫ K.split a b = K.split a b := h1 a b
  have e2 : K.proj c₂ ≫ K.split a b = K.split a b := hG a b
  have ho : K.proj c₂ ≫ K.proj c₁ = 0 := by
    rw [K.mul c₂ c₁, ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hne))]
  rw [← e2, ← e1, ← Category.assoc, ho, Limits.zero_comp]

end Group

variable {𝕂 𝕂' : Type} [Ring 𝕂] [Algebra ℂ 𝕂] [StarRing 𝕂] [Ring 𝕂'] [Algebra ℂ 𝕂'] [StarRing 𝕂']
  {F : RefFrobenius 𝕂} {F' : RefFrobenius 𝕂'} {L : Type} {A : L → BimCat F} {A' : L → BimCat F'}
  {R : PositiveRead (BalObj.monoidalDagger A)} {R' : PositiveRead (BalObj.monoidalDagger A')}
  (B : WordBridge A A' R R')

/-- **A carried strand component has the same position group.** -/
theorem strand_positionGroup (K : StrandComponent R) (hm : B.Nat K.A.mul) (hu : B.Nat K.A.unit)
    (hp : ∀ a, B.Nat (K.proj a)) :
    (B.strand K hm hu hp).positionGroup = K.positionGroup := by
  refine positionGroup_eq_of_fusion (B.strand K hm hu hp) K.positionGroup fun a b => ?_
  obtain ⟨-, h1, -⟩ := K.positionGroup_spec
  have hs : (B.strand K hm hu hp).split a b =
      B.map (K.split a b) (show B.Nat (K.split a b) from
        B.nat_comp (B.nat_adjoint hm) (B.nat_tensorHom (hp a) (hp b))) := by
    change (BalObj.monoidalDagger A').adjoint (B.map K.A.mul hm) ≫ (B.map (K.proj a) (hp a) ⊗ₘ B.map (K.proj b) (hp b)) = _
    rw [B.fold_adjoint, B.fold_tensorHom, B.fold_comp]
    rfl
  rw [hs]
  change B.map (K.proj (letI := K.positionGroup; a + b)) (hp _) ≫ _ = _
  rw [B.fold_comp]
  exact B.map_eq _ _ (h1 a b)

attribute [local instance] StrandComponent.positionGroup

section Cut

variable (K : CutStrands R)
  (hmR : B.Nat K.KR.A.mul) (huR : B.Nat K.KR.A.unit) (hpR : ∀ a, B.Nat (K.KR.proj a))
  (hmL : B.Nat K.KL.A.mul) (huL : B.Nat K.KL.A.unit) (hpL : ∀ a, B.Nat (K.KL.proj a)) (hτ : B.Nat K.τ)

set_option hygiene false in
local notation "K'" => B.cutStrands K hmR huR hpR hmL huL hpL hτ

include hpR hpL in
theorem nat_hostProj (g : K.KR.ι × K.KL.ι) : B.Nat (K.hostProj g) :=
  B.nat_tensorHom (hpR g.1) (hpL g.2)

/-- **The grade projections of the carried cut are the realizations.** -/
theorem carried_hostProj (g : K.KR.ι × K.KL.ι) :
    (K').hostProj g = B.map (K.hostProj g) (nat_hostProj B K hpR hpL g) := by
  change B.map (K.KR.proj g.1) (hpR g.1) ⊗ₘ B.map (K.KL.proj g.2) (hpL g.2) = _
  exact B.fold_tensorHom _ _

include B hmR huR hpR hmL huL hpL hτ in
/-- The negation of the grades of the carried cut is the old one. -/
theorem carried_neg (g : K.KR.ι × K.KL.ι) :
    @Neg.neg ((K').KR.ι × (K').KL.ι) _ g = @Neg.neg (K.KR.ι × K.KL.ι) _ g := by
  have hR := strand_positionGroup B K.KR hmR huR hpR
  have hL := strand_positionGroup B K.KL hmL huL hpL
  refine Prod.ext ?_ ?_
  · have e := congrArg (fun G : AddCommGroup K.KR.ι => @Neg.neg K.KR.ι (@NegZeroClass.toNeg _
      (@SubNegZeroMonoid.toNegZeroClass _ (@SubtractionMonoid.toSubNegZeroMonoid _
        (@SubtractionCommMonoid.toSubtractionMonoid _ (@AddCommGroup.toDivisionAddCommMonoid _ G))))) g.1) hR
    exact e
  · have e := congrArg (fun G : AddCommGroup K.KL.ι => @Neg.neg K.KL.ι (@NegZeroClass.toNeg _
      (@SubNegZeroMonoid.toNegZeroClass _ (@SubtractionMonoid.toSubNegZeroMonoid _
        (@SubtractionCommMonoid.toSubtractionMonoid _ (@AddCommGroup.toDivisionAddCommMonoid _ G))))) g.2) hL
    exact e

include hpR hpL in
theorem nat_totalZero : B.Nat K.totalZero :=
  B.nat_sum _ _ fun g => B.nat_tensorHom (nat_hostProj B K hpR hpL g) (nat_hostProj B K hpR hpL (-g))

include hmR huR hmL huL hτ in
/-- **The total-zero projection of the carried cut is the realization.** -/
theorem carried_totalZero :
    (K').totalZero = B.map K.totalZero (nat_totalZero B K hpR hpL) := by
  unfold CutStrands.totalZero
  refine (Finset.sum_congr rfl fun g _ => ?_).trans (B.map_sum Finset.univ _
    (fun g => B.nat_tensorHom (nat_hostProj B K hpR hpL g) (nat_hostProj B K hpR hpL (-g))) _).symm
  exact (congrArg₂ (· ⊗ₘ ·) (carried_hostProj B K hmR huR hpR hmL huL hpL hτ g)
    ((congrArg (K').hostProj (carried_neg B K hmR huR hpR hmL huL hpL hτ g)).trans
      (carried_hostProj B K hmR huR hpR hmL huL hpL hτ (@Neg.neg (K.KR.ι × K.KL.ι) _ g)))).trans
    (B.fold_tensorHom _ _)

variable {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr) {Cr' : CutCrossingsCore (K')}
  (W' : CutVacuumCentre Cr')

include hpR hpL in
theorem nat_vacE : B.Nat W.V.e := by
  rw [W.e_eq]
  exact B.nat_tensorHom (hpR _) (hpL _)

include huR huL in
theorem nat_vacUnit : B.Nat W.V.unit := by
  rw [W.unit_eq]
  exact B.nat_smul _ (B.nat_comp (B.nat_leftUnitor_inv _) (B.nat_tensorHom huR huL))

theorem nat_vacMul (hM : B.Nat K.hostMul) (he : B.Nat W.V.e) : B.Nat W.V.mul := by
  rw [W.mul_eq]
  exact B.nat_smul _ (B.nat_comp (B.nat_tensorHom he he) (B.nat_comp hM he))

include hmR huR hpR hmL huL hpL hτ in
/-- **A vacuum of the carried cut with the realized structure maps**: the host product and host cable of the carried
cut and the projection, unit and product of `W'` are the realizations of those of `W`, with the same scales `k` and
`d_B`. -/
structure CarriedVacuumData : Prop where
  natMul : B.Nat K.hostMul
  hostMul : (K').hostMul = B.map K.hostMul natMul
  natCable : B.Nat Cr.hostCable
  hostCable : Cr'.hostCable = B.map Cr.hostCable natCable
  e : W'.V.e = B.map W.V.e (nat_vacE B K hpR hpL W)
  unit : W'.V.unit = B.map W.V.unit (nat_vacUnit B K huR huL W)
  mul : W'.V.mul = B.map W.V.mul (nat_vacMul B K W natMul (nat_vacE B K hpR hpL W))
  k : W'.k = W.k
  dB : W'.V.dB = W.V.dB

set_option hygiene false in
/-- Expand a realization of a composite into the composite of the realizations, on the right side of the goal. -/
local macro "unmap" : tactic => `(tactic| repeat (first
  | rw [B.map_comp] | rw [B.map_whiskerLeft] | rw [B.map_whiskerRight] | rw [B.map_smul]
  | rw [B.map_adjoint] | rw [B.map_assoc] | rw [B.map_assoc_inv] | rw [B.map_leftUnitor_inv] | rw [B.map_id]
  | rw [← B.fold_tensorHom]))

set_option hygiene false in
/-- Prove the realizability of a composite of realizable maps. -/
local macro "bnat" "[" hs:term,* "]" : tactic => `(tactic| repeat (with_reducible first
  | exact B.nat_assoc _ _ _ | exact B.nat_assoc_inv _ _ _ | exact B.nat_leftUnitor_inv _ | exact B.nat_id _
  | (first $[| exact $hs]*)
  | refine B.nat_comp ?_ ?_ | refine B.nat_whiskerLeft _ ?_ | refine B.nat_whiskerRight _ ?_
  | refine B.nat_tensorHom ?_ ?_ | refine B.nat_smul _ ?_ | refine B.nat_adjoint ?_))

namespace CarriedVacuumData

variable {B K hmR huR hpR hmL huL hpL hτ W W'}
variable (H : CarriedVacuumData B K hmR huR hpR hmL huL hpL hτ W W')
include H

theorem nat_loopProjH : B.Nat W.whole.loopProjH := by
  have he := nat_vacE B K hpR hpL W
  rw [W.whole.loopProjH_eq]
  unfold RangeBimodule.crossH
  change B.Nat ((λ_ K.hostObj).inv ≫ ((W.V.unit ≫ (BalObj.monoidalDagger A).adjoint W.V.mul) ▷ K.hostObj) ≫
    (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ (W.cutPass (𝟙 _) ≫ W.cutRight (𝟙 _))) ≫
    W.cutLeft (𝟙 _))
  unfold CutVacuumCentre.cutPass CutVacuumCentre.cutRight CutVacuumCentre.cutLeft
  exact B.nat_comp (B.nat_leftUnitor_inv _) (B.nat_comp (B.nat_whiskerRight _
    (B.nat_comp (nat_vacUnit B K huR huL W) (B.nat_adjoint (nat_vacMul B K W H.natMul he))))
    (B.nat_comp (B.nat_assoc _ _ _) (B.nat_comp (B.nat_whiskerLeft _
      (B.nat_comp (B.nat_comp (B.nat_tensorHom he (B.nat_id _)) H.natCable)
        (B.nat_smul _ (B.nat_comp (B.nat_tensorHom (B.nat_id _) he) H.natMul))))
      (B.nat_smul _ (B.nat_comp (B.nat_tensorHom he (B.nat_id _)) H.natMul)))))

/-- **The loop projection of the whole carried host is the realization.** -/
theorem loopProjH : W'.whole.loopProjH = B.map W.whole.loopProjH H.nat_loopProjH := by
  have he := nat_vacE B K hpR hpL W
  have hu := nat_vacUnit B K huR huL W
  have hm := nat_vacMul B K W H.natMul he
  have hc := H.natCable
  have hM := H.natMul
  have hX : B.Nat (W.whole.crossH (W.V.unit ≫ (BalObj.monoidalDagger A).adjoint W.V.mul)) := by
    rw [← W.whole.loopProjH_eq]; exact H.nat_loopProjH
  rw [W'.whole.loopProjH_eq, B.map_eq H.nat_loopProjH hX W.whole.loopProjH_eq]
  unfold RangeBimodule.crossH CutVacuumCentre.whole
  simp only [CutVacuumCentre.bimodule_pass, CutVacuumCentre.bimodule_right, CutVacuumCentre.bimodule_left]
  unfold CutVacuumCentre.cutPass CutVacuumCentre.cutRight CutVacuumCentre.cutLeft
  rw [H.e, H.unit, H.mul, H.k, H.hostCable, H.hostMul]
  unmap
  · rfl
  all_goals bnat [he, hu, hm, hc, hM]

theorem nat_jUncutRange : B.Nat W.jUncutRange :=
  B.nat_comp (B.nat_tensorHom H.nat_loopProjH H.nat_loopProjH) (nat_totalZero B K hpR hpL)

/-- **The range of the comparison code before the end cuts at the carried vacuum is the realization.** -/
theorem jUncutRange : W'.jUncutRange = B.map W.jUncutRange H.nat_jUncutRange := by
  unfold CutVacuumCentre.jUncutRange
  rw [H.loopProjH, carried_totalZero B K hmR huR hpR hmL huL hpL hτ]
  exact (congrArg (· ≫ B.map K.totalZero (nat_totalZero B K hpR hpL))
    (B.fold_tensorHom H.nat_loopProjH H.nat_loopProjH)).trans (B.fold_comp _ _)

theorem nat_hostCable3 : B.Nat Cr.hostCable3 :=
  B.nat_comp (B.nat_assoc _ _ _) (B.nat_comp (B.nat_whiskerLeft _ H.natCable) (B.nat_comp (B.nat_assoc_inv _ _ _)
    (B.nat_comp (B.nat_whiskerRight _ H.natCable) (B.nat_assoc _ _ _))))

theorem hostCable3 : Cr'.hostCable3 = B.map Cr.hostCable3 H.nat_hostCable3 := by
  unfold CutCrossingsCore.hostCable3
  rw [H.hostCable]
  have hc := H.natCable
  unmap
  · rfl
  all_goals bnat [hc]

theorem nat_pairMulRaw : B.Nat Cr.pairMulRaw :=
  B.nat_comp (B.nat_assoc_inv _ _ _) (B.nat_comp (B.nat_whiskerRight _ H.nat_hostCable3)
    (B.nat_comp (B.nat_assoc _ _ _) (B.nat_comp (B.nat_whiskerLeft _ (B.nat_assoc _ _ _))
      (B.nat_comp (B.nat_assoc_inv _ _ _) (B.nat_tensorHom H.natMul H.natMul)))))

/-- **The product (2) before scaling at the carried crossings is the realization.** -/
theorem pairMulRaw : Cr'.pairMulRaw = B.map Cr.pairMulRaw H.nat_pairMulRaw := by
  suffices ∀ h, Cr'.pairMulRaw = B.map Cr.pairMulRaw h from this _
  unfold CutCrossingsCore.pairMulRaw CutCrossingsCore.hostCable3
  intro h
  rw [H.hostCable, H.hostMul]
  have hc := H.natCable
  have hM := H.natMul
  unmap
  · rfl
  all_goals bnat [hc, hM]

theorem nat_jMul : B.Nat W.jMul :=
  B.nat_smul _ (B.nat_comp (B.nat_tensorHom H.nat_jUncutRange H.nat_jUncutRange)
    (B.nat_comp H.nat_pairMulRaw H.nat_jUncutRange))

/-- **The product of the comparison code at the carried vacuum is the realization.** -/
theorem jMul : W'.jMul = B.map W.jMul H.nat_jMul := by
  unfold CutVacuumCentre.jMul
  rw [H.jUncutRange, H.pairMulRaw, H.dB, H.k]
  erw [B.fold_tensorHom, B.fold_comp, B.fold_comp, B.fold_smul]

/-- **A scalar Gram of the product of the comparison code on its range is kept by the carrying**: if
`ν^* ν = n J′` at `W`, then `ν^* ν = n J′` at `W'`. -/
theorem j_gram {n : ℂ}
    (h : (BalObj.monoidalDagger A).adjoint W.jMul ≫ W.jMul = n • W.jUncutRange) :
    (BalObj.monoidalDagger A').adjoint W'.jMul ≫ W'.jMul = n • W'.jUncutRange := by
  rw [H.jMul, H.jUncutRange]
  erw [B.fold_adjoint, B.fold_comp, B.fold_smul]
  exact B.map_eq _ _ h

end CarriedVacuumData

end Cut

end SymPlGH.Paper.Section15
