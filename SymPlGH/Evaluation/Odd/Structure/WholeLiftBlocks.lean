module

public import SymPlGH.Evaluation.Odd.Structure.BlockCutClosure
public import SymPlGH.Evaluation.Odd.Chains.SeedGauge

@[expose] public section

attribute [local simp] Function.swap

/-!
# The blocks of a whole vacuum and their cuts by central projections (Lemma 15.17)

Lemma 15.17 (the block units of squared norm `d_B`, the centre projection `Z`; the lifted vacuum cut by its own
lifted block unit: in a special vacuum the opened block cuts `Q_i` give `z_i = Q_i η` and `E_i = z_i z_i^*/b`
with `b = d_B`. Faithfulness of the positive closures gives
`Q_i Z Q_i = E_i` individually, and the product on the orthonormal points has coefficient `1/√b`, so its unit at each
point has coefficient `√b`) and Lemma 15.17 (the cut of the lifted vacuum by a central support).

On a whole vacuum written on the range of a projection (`RangeCentre`):

* `RangeBlockAt D H z`: a vacuum block on the range of a projection whose unit has squared norm `d_B z` for a central
  projection `z` of the unit; `RangeBlock.toAt` (`z = 1`); `RangeBlockAt.standard`: the product multiplied by `√b` and
  the unit divided by it, for `d_B = b²`, satisfy `m m^* = b`, `u^* u = b z` and `sepMorW m u s = u u^*`;
* `cutBy z f`: a map followed by the action of `z` on its target, with its algebra (composites, whiskerings, tensor
  products, adjoints, scalars); `RangeBlock.cutAt`: the cut of a vacuum block by a central projection acting equally on
  both sides of its host;
* `RangeCentre.BlockCuts B ι`: projections of the host, central for the product on both sides and natural for the
  self-passage, each with a support `s_i`, an endomorphism of the unit, and the two block facts
  `Q Z Q = d_B⁻¹ (η Q)^* (η Q)` and `η Q η^* = d_B s_i`; `BlockCuts.ofClosures` gives the facts from the closures
  (`RangeCentre.blockCut_of_closures`), with the identity of the unit as the supports;
* `BlockCuts.block i`: the block of the whole vacuum at `Q i`, a vacuum block of dimension `d_B` supported on `s_i`
  with the restricted product `m Q`, the unit `η Q` and the restricted self-passage; its separability projection is
  `Z Q` (`BlockCuts.sepMorW_block`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric (sepMorW)
open RangeMaps

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {H : C}

/-! ### Vacuum blocks supported on a central projection of the unit -/

/-- **A vacuum block on the range of a projection, supported on a central projection `z` of the unit**
(Lemma 15.17: the vacuum cut by a central support): a range passage whose unit has squared norm `d_B z` and whose
separability projection is `d_B⁻¹ η^* η`. -/
structure RangeBlockAt (D : MonoidalDagger C) (H : C) (z : 𝟙_ C ⟶ 𝟙_ C) extends RangePassage D H where
  dB : ℝ
  dB_pos : 0 < dB
  unit_norm : unit ≫ D.adjoint unit = (dB : ℂ) • z
  neutral : sepMorW D mul unit self = ((dB : ℂ)⁻¹) • (D.adjoint unit ≫ unit)

namespace RangeBlock

end RangeBlock

namespace RangeBlockAt

variable {z : 𝟙_ C ⟶ 𝟙_ C}

/-- The separability projection of multiples of a product and a unit. -/
theorem sepMorW_smul_smul (a c : ℂ) (m : H ⊗ H ⟶ H) (η : 𝟙_ C ⟶ H) (s : H ⊗ H ⟶ H ⊗ H) :
    sepMorW D (a • m) (c • η) s = (c * (starRingEnd ℂ) a * a * a) • sepMorW D m η s :=
  Chains.sepMorW_smul_smul a c m η s

/-- **The standard normalization of a vacuum block** (Lemma 15.17): for a dimension `d_B = b²`, the product multiplied
by `√b`
and the unit divided by it satisfy `m m^* = b`, `u^* u = b z` and the separability law `sepMorW m u s = u u^*`. -/
theorem standard (B : RangeBlockAt D H z) {b : ℝ} (hb : 0 < b) (hd : B.dB = b ^ 2) :
    D.adjoint (((Real.sqrt b : ℝ) : ℂ) • B.mul) ≫ (((Real.sqrt b : ℝ) : ℂ) • B.mul) = (b : ℂ) • B.e ∧
    ((((Real.sqrt b : ℝ) : ℂ))⁻¹ • B.unit) ≫ D.adjoint ((((Real.sqrt b : ℝ) : ℂ))⁻¹ • B.unit) = (b : ℂ) • z ∧
    sepMorW D (((Real.sqrt b : ℝ) : ℂ) • B.mul) ((((Real.sqrt b : ℝ) : ℂ))⁻¹ • B.unit) B.self =
      D.adjoint ((((Real.sqrt b : ℝ) : ℂ))⁻¹ • B.unit) ≫ ((((Real.sqrt b : ℝ) : ℂ))⁻¹ • B.unit) := by
  set s : ℂ := ((Real.sqrt b : ℝ) : ℂ) with hs
  have hss : s * s = (b : ℂ) := by
    rw [hs, ← Complex.ofReal_mul, Real.mul_self_sqrt hb.le]
  have hs0 : s ≠ 0 := by
    rw [hs, Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.2 hb).ne'
  have hstar : (starRingEnd ℂ) s = s := by rw [hs, Complex.conj_ofReal]
  have hstar' : (starRingEnd ℂ) s⁻¹ = s⁻¹ := by rw [map_inv₀, hstar]
  have hadj : ∀ {X Y : C} (c : ℂ) (f : X ⟶ Y), D.adjoint (c • f) = (starRingEnd ℂ) c • D.adjoint f :=
    fun c f => LinearMap.map_smulₛₗ _ _ _
  have hdB : ((B.dB : ℝ) : ℂ) = s * s * (s * s) := by rw [hd, hss]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hadj, hstar, Linear.smul_comp, Linear.comp_smul, smul_smul, B.special, hss]
  · rw [hadj, hstar', Linear.smul_comp, Linear.comp_smul, smul_smul, B.unit_norm, smul_smul, hdB]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    field_simp
    rw [sq, hss]
  · have h := sepMorW_smul_smul (D := D) s s⁻¹ B.mul B.unit B.self
    rw [h, B.neutral, hadj, hstar', Linear.smul_comp, Linear.comp_smul, smul_smul, smul_smul, hdB, hstar]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    field_simp

end RangeBlockAt

/-! ### The left action of a central projection of the unit -/

section Cut

open Chains

variable {z : 𝟙_ C ⟶ 𝟙_ C}

/-- Left action by an idempotent unit endomorphism is idempotent. -/
theorem cutL_idem (hzz : z ≫ z = z) (X : C) : unitLeft z X ≫ unitLeft z X = unitLeft z X := by
  unfold unitLeft
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, hzz]

/-- For a self-adjoint scalar `z`, the left unit cut by `z` is self-adjoint. -/
theorem cutL_adjoint (hzs : D.adjoint z = z) (X : C) : D.adjoint (unitLeft z X) = unitLeft z X := by
  unfold unitLeft
  rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_leftUnitor, D.adjoint_whiskerRight, hzs,
    ← D.adjoint_leftUnitor, D.adjoint_adjoint, Category.assoc]

/-- Left action on `X ⊗ Y` is left action on `X` whiskered by `Y`. -/
theorem cutL_tensor (X Y : C) : unitLeft z (X ⊗ Y) = unitLeft z X ▷ Y := by
  unfold unitLeft
  monoidal

/-- Whiskering a left action by `X` is the right action on `X` whiskered by `Y`. -/
theorem whiskerLeft_cutL (X Y : C) : X ◁ unitLeft z Y = unitRight z X ▷ Y := by
  unfold unitLeft unitRight
  monoidal

/-- Left action on the unit is the endomorphism. -/
theorem cutL_unit : unitLeft z (𝟙_ C) = z := by
  unfold unitLeft
  rw [unitors_inv_equal, unitors_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-! ### The cut of a map by a central projection of the unit -/

variable (z) in
/-- **The cut of a map by an endomorphism of the unit** acting on the left of its target. -/
def cutBy {X Y : C} (f : X ⟶ Y) : X ⟶ Y := f ≫ unitLeft z Y

/-- Cuts by an idempotent compose. -/
theorem cutBy_comp (hzz : z ≫ z = z) {X Y W : C} (f : X ⟶ Y) (g : Y ⟶ W) :
    cutBy z f ≫ cutBy z g = cutBy z (f ≫ g) := by
  simp only [cutBy, Category.assoc]
  rw [reassoc_of% (unitLeft_natural z g), cutL_idem hzz]

/-- A cut followed by a map is the cut of the composite. -/
theorem cutBy_comp_left {X Y W : C} (f : X ⟶ Y) (g : Y ⟶ W) : cutBy z f ≫ g = cutBy z (f ≫ g) := by
  simp only [cutBy, Category.assoc]
  rw [unitLeft_natural]

/-- A map followed by a cut is the cut of the composite. -/
theorem comp_cutBy {X Y W : C} (f : X ⟶ Y) (g : Y ⟶ W) : f ≫ cutBy z g = cutBy z (f ≫ g) := by
  simp only [cutBy, Category.assoc]

/-- Right whiskering commutes with cuts. -/
theorem cutBy_whiskerRight {X Y : C} (f : X ⟶ Y) (W : C) : cutBy z f ▷ W = cutBy z (f ▷ W) := by
  rw [cutBy, comp_whiskerRight, ← cutL_tensor]
  rfl

/-- Cutting twice by an idempotent is cutting once. -/
theorem cutBy_cutBy (hzz : z ≫ z = z) {X Y : C} (f : X ⟶ Y) : cutBy z (cutBy z f) = cutBy z f := by
  rw [cutBy, cutBy, Category.assoc, cutL_idem hzz]

/-- Left whiskering by an object commuting with `z` commutes with cuts. -/
theorem whiskerLeft_cutBy {W : C} (hz : UnitCommutes z W) {X Y : C} (f : X ⟶ Y) :
    W ◁ cutBy z f = cutBy z (W ◁ f) := by
  rw [cutBy, MonoidalCategory.whiskerLeft_comp, whiskerLeft_cutL, ← (show unitLeft z W = unitRight z W from hz),
    ← cutL_tensor]
  rfl

/-- Tensor products of cuts are cuts of tensor products. -/
theorem cutBy_tensorHom (hzz : z ≫ z = z) {X₁ X₂ Y₁ Y₂ : C} (hz : UnitCommutes z Y₁) (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) : cutBy z f ⊗ₘ cutBy z g = cutBy z (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, cutBy_whiskerRight, whiskerLeft_cutBy hz, cutBy_comp hzz,
    ← MonoidalCategory.tensorHom_def]

/-- For self-adjoint `z`, the adjoint of a cut is the cut of the adjoint. -/
theorem adjoint_cutBy (hzs : D.adjoint z = z) {X Y : C} (f : X ⟶ Y) :
    D.adjoint (cutBy z f) = cutBy z (D.adjoint f) := by
  rw [cutBy, D.adjoint_comp, cutL_adjoint hzs, unitLeft_natural]
  rfl

/-- Cuts commute with scalars. -/
theorem cutBy_smul {X Y : C} (c : ℂ) (f : X ⟶ Y) : cutBy z (c • f) = c • cutBy z f := by
  rw [cutBy, cutBy, Linear.smul_comp]

/-- Cutting the identity of the tensor unit by `z` gives `z`. -/
theorem cutBy_id_unit : cutBy z (𝟙 (𝟙_ C)) = z := by
  rw [cutBy, Category.id_comp, cutL_unit]

end Cut

namespace RangeBlock

open Chains

variable {z : 𝟙_ C ⟶ 𝟙_ C}

/-- **The cut of a vacuum block by a central projection of the unit** (Lemma 15.17: the vacuum cut
by a central support):
for a self-adjoint idempotent `z` acting equally on both sides of the host, the projection, product, unit and
self-passage followed by the action of `z`; a vacuum block supported on `z`. -/
def cutAt (B : RangeBlock D H) (hzz : z ≫ z = z) (hzs : D.adjoint z = z) (hz : UnitCommutes z H) :
    RangeBlockAt D H z where
  e := cutBy z B.e
  e_idem := by rw [cutBy_comp hzz, B.e_idem]
  e_adj := by rw [adjoint_cutBy hzs, B.e_adj]
  mul := cutBy z B.mul
  mul_supp := by
    have h := congrArg (cutBy z) B.mul_supp
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_tensorHom hzz hz] at h ⊢
    exact h
  unit := cutBy z B.unit
  unit_supp := by rw [cutBy_comp hzz, B.unit_supp]
  self := cutBy z B.self
  self_supp := by
    have h := congrArg (cutBy z) B.self_supp
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_tensorHom hzz hz] at h ⊢
    exact h
  mul_assoc := by
    have h := congrArg (cutBy z) B.mul_assoc
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_whiskerRight, whiskerLeft_cutBy hz] at h ⊢
    exact h
  unit_mul := by
    have h := congrArg (cutBy z) B.unit_mul
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_whiskerRight] at h ⊢
    exact h
  mul_unit := by
    have h := congrArg (cutBy z) B.mul_unit
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, whiskerLeft_cutBy hz] at h ⊢
    exact h
  special := by rw [adjoint_cutBy hzs, cutBy_comp hzz, B.special]
  frobenius := by
    have h := congrArg (cutBy z) B.frobenius
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_whiskerRight, whiskerLeft_cutBy hz,
      adjoint_cutBy hzs] at h ⊢
    exact h
  self_unitary := by
    have h := congrArg (cutBy z) B.self_unitary
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_tensorHom hzz hz, adjoint_cutBy hzs] at h ⊢
    exact h
  self_adjoint := by rw [adjoint_cutBy hzs, B.self_adjoint]
  self_mul := by
    have h := congrArg (cutBy z) B.self_mul
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_whiskerRight, whiskerLeft_cutBy hz] at h ⊢
    exact h
  self_unit := by
    have h := congrArg (cutBy z) B.self_unit
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_whiskerRight, whiskerLeft_cutBy hz] at h ⊢
    exact h
  self_braid := by
    have h := congrArg (cutBy z) B.self_braid
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_whiskerRight, whiskerLeft_cutBy hz] at h ⊢
    exact h
  dB := B.dB
  dB_pos := B.dB_pos
  unit_norm := by rw [adjoint_cutBy hzs, cutBy_comp hzz, B.unit_norm, cutBy_smul, cutBy_id_unit]
  neutral := by
    have h := congrArg (cutBy z) B.neutral
    unfold sepMorW at h ⊢
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_whiskerRight, whiskerLeft_cutBy hz,
      adjoint_cutBy hzs, cutBy_smul] at h ⊢
    exact h

end RangeBlock

/-! ### The block cuts of a whole vacuum -/

namespace RangeCentre

variable (B : RangeCentre D H)

/-- **The block cuts of a whole vacuum** (Lemma 15.17): projections of
the host under the projection of the vacuum, central for the product on both sides and natural for the
self-passage on both slots, each with a support `s_i`, an endomorphism of the unit (the identity unless given), and
the two block facts `Q Z Q = d_B⁻¹ (η Q)^* (η Q)` and `η Q η^* = d_B s_i`. -/
structure BlockCuts (ι : Type) where
  Q : ι → (H ⟶ H)
  /-- The support of a block, the identity of the unit unless given. -/
  sB : ι → (𝟙_ C ⟶ 𝟙_ C) := fun _ => 𝟙 (𝟙_ C)
  idem : ∀ i, Q i ≫ Q i = Q i
  adj : ∀ i, D.adjoint (Q i) = Q i
  supp : ∀ i, Q i ≫ B.e = Q i
  mul_left : ∀ i, (Q i ▷ H) ≫ B.mul = B.mul ≫ Q i
  mul_right : ∀ i, (H ◁ Q i) ≫ B.mul = B.mul ≫ Q i
  self_left : ∀ i, (Q i ▷ H) ≫ B.self = B.self ≫ (H ◁ Q i)
  self_right : ∀ i, (H ◁ Q i) ≫ B.self = B.self ≫ (Q i ▷ H)
  centre : ∀ i, Q i ≫ sepMorW D B.mul B.unit B.self ≫ Q i =
    ((B.dB : ℂ))⁻¹ • (D.adjoint (B.unit ≫ Q i) ≫ B.unit ≫ Q i)
  norm : ∀ i, B.unit ≫ Q i ≫ D.adjoint B.unit = (B.dB : ℂ) • sB i

namespace BlockCuts

variable {B} {ι : Type} (P : B.BlockCuts ι) (i : ι)

/-- The vacuum projection fixes each block cut. -/
theorem e_Q : B.e ≫ P.Q i = P.Q i := by
  have h := congrArg D.adjoint (P.supp i)
  rwa [D.adjoint_comp, P.adj, B.e_adj] at h

/-- Block cuts on both factors commute with the multiplication. -/
theorem tensor_mul : (P.Q i ⊗ₘ P.Q i) ≫ B.mul = B.mul ≫ P.Q i := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, P.mul_right, ← Category.assoc, P.mul_left, Category.assoc,
    P.idem]

/-- Block cuts on both factors commute with the self-crossing. -/
theorem tensor_self : (P.Q i ⊗ₘ P.Q i) ≫ B.self = B.self ≫ (P.Q i ⊗ₘ P.Q i) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, P.self_right, ← Category.assoc, P.self_left, Category.assoc,
    whisker_exchange]

/-- The block cut `Q i` intertwines the coproduct, acting on the first output factor. -/
theorem Q_adjoint_mul : P.Q i ≫ D.adjoint B.mul = D.adjoint B.mul ≫ (P.Q i ▷ H) := by
  have h := congrArg D.adjoint (P.mul_left i)
  rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerRight, P.adj] at h
  exact h.symm

/-- The block cut `Q i` commutes with the separability map of the vacuum block. -/
theorem Q_sepMorW : P.Q i ≫ sepMorW D B.mul B.unit B.self = sepMorW D B.mul B.unit B.self ≫ P.Q i :=
  comp_sepMorW_comm (P.mul_left i) (P.mul_right i) (P.self_right i)

/-- The tensor square of the block cut is idempotent. -/
theorem tensor_tensor_idem : (P.Q i ⊗ₘ P.Q i) ≫ (P.Q i ⊗ₘ P.Q i) = P.Q i ⊗ₘ P.Q i := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom, P.idem]

/-- The tensor square of the block cut is fixed by the tensor square of the block unit `e`. -/
theorem tensor_e : (P.Q i ⊗ₘ P.Q i) ≫ (B.e ⊗ₘ B.e) = P.Q i ⊗ₘ P.Q i := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom, P.supp]

/-- The tensor square of a block cut is self-adjoint. -/
theorem adjoint_tensor : D.adjoint (P.Q i ⊗ₘ P.Q i) = P.Q i ⊗ₘ P.Q i := by
  rw [MonoidalCategory.tensorHom_def, D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft, P.adj,
    whisker_exchange, ← MonoidalCategory.tensorHom_def]

/-- The tensor square of a block cut absorbs the cut on the first factor. -/
theorem whiskerRight_tensor : (P.Q i ▷ H) ≫ (P.Q i ⊗ₘ P.Q i) = P.Q i ⊗ₘ P.Q i :=
  whiskerRight_tensor_absorb (P.idem i)

/-- The projections on the three strands pass the associator. -/
theorem whiskerLeft_tensor_assoc_inv :
    (H ◁ (P.Q i ⊗ₘ P.Q i)) ≫ (α_ H H H).inv ≫ ((P.Q i ⊗ₘ P.Q i) ▷ H) =
      (α_ H H H).inv ≫ ((P.Q i ⊗ₘ P.Q i) ⊗ₘ P.Q i) := by
  rw [← MonoidalCategory.id_tensorHom, associator_inv_naturality_assoc, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, P.idem,
    Category.id_comp, Category.comp_id]

/-- The threefold tensor power of the block cut commutes with the associator. -/
theorem tensor3_assoc :
    ((P.Q i ⊗ₘ P.Q i) ⊗ₘ P.Q i) ≫ (α_ H H H).hom = (α_ H H H).hom ≫ (P.Q i ⊗ₘ (P.Q i ⊗ₘ P.Q i)) :=
  associator_naturality _ _ _

/-- **The separability projection of a block is the cut of the separability projection of the vacuum.** -/
theorem sepMorW_block :
    sepMorW D (B.mul ≫ P.Q i) (B.unit ≫ P.Q i) ((P.Q i ⊗ₘ P.Q i) ≫ B.self) =
      sepMorW D B.mul B.unit B.self ≫ P.Q i := by
  have hcup : (B.unit ≫ P.Q i) ≫ D.adjoint (B.mul ≫ P.Q i) = (B.unit ≫ D.adjoint B.mul) ≫ (P.Q i ▷ H) := by
    rw [D.adjoint_comp, P.adj, Category.assoc, reassoc_of% (P.idem i), P.Q_adjoint_mul, Category.assoc]
  have hsm : ((P.Q i ⊗ₘ P.Q i) ≫ B.self) ≫ B.mul ≫ P.Q i = (B.self ≫ B.mul) ≫ P.Q i := by
    rw [Category.assoc, reassoc_of% (P.tensor_self i), reassoc_of% (P.tensor_mul i), P.idem, Category.assoc]
  unfold sepMorW
  rw [hcup, hsm]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% (P.mul_right i), P.idem, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, reassoc_of% (P.mul_left i), P.idem]

/-- The threefold tensor power of the block cut commutes with the self-duality map on the first two
    factors. -/
theorem tensor3_whiskerRight_self :
    ((P.Q i ⊗ₘ P.Q i) ⊗ₘ P.Q i) ≫ (B.self ▷ H) = (B.self ▷ H) ≫ ((P.Q i ⊗ₘ P.Q i) ⊗ₘ P.Q i) := by
  rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, P.tensor_self, Category.id_comp, Category.comp_id]

/-- The threefold tensor power of the block cut absorbs the tensor square on the first two factors. -/
theorem tensor3_whiskerRight_tensor :
    ((P.Q i ⊗ₘ P.Q i) ⊗ₘ P.Q i) ≫ ((P.Q i ⊗ₘ P.Q i) ▷ H) = (P.Q i ⊗ₘ P.Q i) ⊗ₘ P.Q i := by
  rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, P.tensor_tensor_idem,
    Category.comp_id]

/-- The right-bracketed threefold power of the block cut commutes with the self-duality map on the
    last two factors. -/
theorem tensor3'_whiskerLeft_self :
    (P.Q i ⊗ₘ (P.Q i ⊗ₘ P.Q i)) ≫ (H ◁ B.self) = (H ◁ B.self) ≫ (P.Q i ⊗ₘ (P.Q i ⊗ₘ P.Q i)) := by
  rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, P.tensor_self, Category.id_comp, Category.comp_id]

/-- The right-bracketed threefold power of the block cut absorbs the tensor square on the last two
    factors. -/
theorem tensor3'_whiskerLeft_tensor :
    (P.Q i ⊗ₘ (P.Q i ⊗ₘ P.Q i)) ≫ (H ◁ (P.Q i ⊗ₘ P.Q i)) = P.Q i ⊗ₘ (P.Q i ⊗ₘ P.Q i) := by
  rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, P.tensor_tensor_idem,
    Category.comp_id]

/-- Composing the threefold power of the block cut with the cut product on the last two factors
    gives the product followed by the tensor square of the cut. -/
theorem tensor3_whiskerLeft_mul :
    (P.Q i ⊗ₘ (P.Q i ⊗ₘ P.Q i)) ≫ (H ◁ (B.mul ≫ P.Q i)) = (H ◁ B.mul) ≫ (P.Q i ⊗ₘ P.Q i) := by
  rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, reassoc_of% (P.tensor_mul i), P.idem, Category.id_comp,
    Category.comp_id]

/-- The block cuts pass through the associator and the self-duality map on the last two factors. -/
theorem tensor_whiskerRight_assoc_self :
    ((P.Q i ⊗ₘ P.Q i) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ ((P.Q i ⊗ₘ P.Q i) ≫ B.self)) =
      (α_ H H H).hom ≫ (H ◁ B.self) ≫ (P.Q i ⊗ₘ (P.Q i ⊗ₘ P.Q i)) := by
  have h : (P.Q i ⊗ₘ 𝟙 H) ≫ (P.Q i ⊗ₘ P.Q i) ≫ B.self = B.self ≫ (P.Q i ⊗ₘ P.Q i) := by
    rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, P.idem, Category.id_comp, P.tensor_self]
  rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
    associator_naturality_assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, h,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]

/-- **The block of a whole vacuum at a block cut** (Lemma 15.17: the lifted vacuum cut by its own
lifted block unit): the
range of the cut, the product followed by the cut, the unit followed by the cut and the self-passage restricted to the
cut; a vacuum block of dimension `d_B` supported on the support of the block. -/
def block : RangeBlockAt D H (P.sB i) where
  e := P.Q i
  e_idem := P.idem i
  e_adj := P.adj i
  mul := B.mul ≫ P.Q i
  mul_supp := by
    simp only [Category.assoc, P.idem]
    rw [reassoc_of% (P.tensor_mul i), P.idem]
  unit := B.unit ≫ P.Q i
  unit_supp := by rw [Category.assoc, P.idem]
  self := (P.Q i ⊗ₘ P.Q i) ≫ B.self
  self_supp := by
    simp only [Category.assoc]
    rw [← P.tensor_self i, reassoc_of% (P.tensor_tensor_idem i), reassoc_of% (P.tensor_tensor_idem i)]
  mul_assoc := by
    rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      reassoc_of% (P.mul_left i), reassoc_of% (P.mul_right i), P.idem, reassoc_of% B.mul_assoc]
  unit_mul := by
    rw [comp_whiskerRight, Category.assoc, reassoc_of% (P.mul_left i), P.idem, reassoc_of% B.unit_mul, P.e_Q]
  mul_unit := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% (P.mul_right i), P.idem,
      reassoc_of% B.mul_unit, P.e_Q]
  special := by
    rw [D.adjoint_comp, P.adj, Category.assoc, reassoc_of% B.special, reassoc_of% (P.supp i), P.idem]
  frobenius := by
    rw [D.adjoint_comp, P.adj, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    simp only [Category.assoc]
    rw [reassoc_of% B.frobenius, reassoc_of% (P.mul_right i), ← P.Q_adjoint_mul i, reassoc_of% (P.idem i)]
  self_unitary := by
    rw [D.adjoint_comp, B.self_adjoint, P.adjoint_tensor, Category.assoc, reassoc_of% B.self_self,
      reassoc_of% (P.tensor_e i), P.tensor_tensor_idem]
  self_adjoint := by
    rw [D.adjoint_comp, B.self_adjoint, P.adjoint_tensor, P.tensor_self]
  self_mul := by
    have hl : ((B.mul ≫ P.Q i) ▷ H) ≫ (P.Q i ⊗ₘ P.Q i) ≫ B.self =
        (B.mul ▷ H) ≫ B.self ≫ (P.Q i ⊗ₘ P.Q i) := by
      rw [comp_whiskerRight, Category.assoc, reassoc_of% (P.whiskerRight_tensor i), P.tensor_self]
    have h1 : H ◁ ((P.Q i ⊗ₘ P.Q i) ≫ B.self) = (H ◁ B.self) ≫ (H ◁ (P.Q i ⊗ₘ P.Q i)) := by
      rw [P.tensor_self, MonoidalCategory.whiskerLeft_comp]
    rw [hl, h1, comp_whiskerRight]
    simp only [Category.assoc]
    rw [reassoc_of% (P.whiskerLeft_tensor_assoc_inv i), reassoc_of% (P.tensor3_whiskerRight_self i),
      reassoc_of% (P.tensor3_assoc i), P.tensor3_whiskerLeft_mul, reassoc_of% B.self_mul]
  self_unit := by
    rw [comp_whiskerRight, Category.assoc, reassoc_of% (P.whiskerRight_tensor i), P.tensor_self,
      reassoc_of% B.self_unit, MonoidalCategory.tensorHom_def, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc, reassoc_of% (P.e_Q i), MonoidalCategory.whiskerLeft_comp]
  self_braid := by
    have h1 : H ◁ ((P.Q i ⊗ₘ P.Q i) ≫ B.self) = (H ◁ B.self) ≫ (H ◁ (P.Q i ⊗ₘ P.Q i)) := by
      rw [P.tensor_self, MonoidalCategory.whiskerLeft_comp]
    have hw : ((P.Q i ⊗ₘ P.Q i) ≫ B.self) ▷ H = (B.self ▷ H) ≫ ((P.Q i ⊗ₘ P.Q i) ▷ H) := by
      rw [P.tensor_self, comp_whiskerRight]
    have hL : (((P.Q i ⊗ₘ P.Q i) ≫ B.self) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ ((P.Q i ⊗ₘ P.Q i) ≫ B.self)) ≫
        (α_ H H H).inv ≫ (((P.Q i ⊗ₘ P.Q i) ≫ B.self) ▷ H) ≫ (α_ H H H).hom =
        (B.self ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ B.self) ≫ (α_ H H H).inv ≫ (B.self ▷ H) ≫ (α_ H H H).hom ≫
          (P.Q i ⊗ₘ (P.Q i ⊗ₘ P.Q i)) := by
      rw [hw]
      simp only [Category.assoc]
      rw [reassoc_of% (P.tensor_whiskerRight_assoc_self i), associator_inv_naturality_assoc,
        reassoc_of% (P.tensor3_whiskerRight_self i), reassoc_of% (P.tensor3_whiskerRight_tensor i),
        P.tensor3_assoc i]
    have hR : (α_ H H H).hom ≫ (H ◁ ((P.Q i ⊗ₘ P.Q i) ≫ B.self)) ≫ (α_ H H H).inv ≫
        (((P.Q i ⊗ₘ P.Q i) ≫ B.self) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ ((P.Q i ⊗ₘ P.Q i) ≫ B.self)) =
        (α_ H H H).hom ≫ (H ◁ B.self) ≫ (α_ H H H).inv ≫ (B.self ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ B.self) ≫
          (P.Q i ⊗ₘ (P.Q i ⊗ₘ P.Q i)) := by
      rw [h1, comp_whiskerRight]
      simp only [Category.assoc]
      rw [reassoc_of% (P.whiskerLeft_tensor_assoc_inv i), reassoc_of% (P.tensor3_whiskerRight_self i),
        reassoc_of% (P.tensor3_assoc i), reassoc_of% (P.tensor3'_whiskerLeft_self i),
        P.tensor3'_whiskerLeft_tensor]
    rw [hL, hR, reassoc_of% B.self_braid]
  dB := B.dB
  dB_pos := B.dB_pos
  unit_norm := by
    rw [D.adjoint_comp, P.adj, Category.assoc, reassoc_of% (P.idem i)]
    exact P.norm i
  neutral := by
    have h : sepMorW D B.mul B.unit B.self ≫ P.Q i = P.Q i ≫ sepMorW D B.mul B.unit B.self ≫ P.Q i := by
      rw [reassoc_of% (P.Q_sepMorW i), P.idem]
    rw [P.sepMorW_block i, h, P.centre i]

end BlockCuts

end RangeCentre


end SymPlGH.Evaluation.Odd.Structure
