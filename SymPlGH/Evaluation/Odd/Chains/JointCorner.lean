module

public import SymPlGH.Evaluation.Odd.Chains.RangeLetters
public import SymPlGH.Evaluation.Odd.Chains.SeedGauge
public import SymPlGH.Evaluation.Odd.Detectors.DensityCarriers
public import SymPlGH.Decision.Spaces.Pair.UnitAction

/-!
# The corner of the joint crossing (in the proof of Lemma 15.16)

See the proof of Lemma 15.16: the crossing `C_0 := e F(τ)` is an actual unitary with both unit
flips, and `τ (x) I (x) τ^*` carries the nested cups of `D_L` and `D_R` around a transparent state to the reversed
nested cups. The opening keeps the cups (Lemma 13.19) and `e` is central, so the same holds for `C_0` on `P_e` and
`Q_e`.

At a central projection `e` of the unit, the corners `eP` and `eQ` of two objects commuting with `e` are identified
with special dagger Frobenius algebras `A` and `B` (the corners `e·calA` and `e·calD`) through isometries `i_A`,
`i_B` whose range projections are the actions of `e`, carrying products and units, and a unitary `τ : A ⊗ B → B ⊗ A`
flips both units and carries the nested cups. Its conjugate `cross = (i_A ⊗ i_B)^* τ (i_B ⊗ i_A) : P ⊗ Q → Q ⊗ P`:

* is a partial isometry with initial projection `e (P ⊗ Q)` and final projection `e (Q ⊗ P)` (`cross_iso`,
  `cross_coiso`, `lact_cross`, `cross_lact`);
* flips the units of `P` and `Q` up to the action of `e` (`cross_unitP`, `cross_unitQ`);
* carries the nested cups of `P` and `Q` to the reversed nested cups cut by `e` (`cross_nest`).

`ChainData.JointCorner` records these inputs at a chain datum over the words read in the bimodules over the
reference, together with the faithfulness of `eW` and `Wᵛe` on the reference side (Lemma 15.16), and
`JointCorner.cross` is the corner crossing as an actual map of words, with the laws above.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

namespace CornerCross

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-! ### Actions of a central projection of the unit -/

section Scalars

variable (e : 𝟙_ C ⟶ 𝟙_ C)

/-- Left action by a self-adjoint unit endomorphism is self-adjoint. -/
theorem adjoint_lact (he : d.adjoint e = e) (X : C) : d.adjoint (lact e X) = lact e X := by
  simp only [lact, adjoint_comp', adjoint_whiskerRight', adjoint_leftUnitor_hom, adjoint_leftUnitor_inv, he,
    Category.assoc]

/-- Right action by a self-adjoint unit endomorphism is self-adjoint. -/
theorem adjoint_ract (he : d.adjoint e = e) (X : C) : d.adjoint (ract e X) = ract e X := by
  simp only [ract, adjoint_comp', adjoint_whiskerLeft', adjoint_rightUnitor_hom, adjoint_rightUnitor_inv, he,
    Category.assoc]

/-- Left action by an idempotent unit endomorphism is idempotent. -/
theorem lact_idem (he : e ≫ e = e) (X : C) : lact e X ≫ lact e X = lact e X := by
  rw [lact_comp, he]

/-- Right action by an idempotent unit endomorphism is idempotent. -/
theorem ract_idem (he : e ≫ e = e) (X : C) : ract e X ≫ ract e X = ract e X := by
  rw [ract_comp, he]

/-- For an object commuting with `e`, the action of `e` on both factors is its action on the tensor product. -/
theorem lact_tensorHom (he : e ≫ e = e) {X : C} (hX : lact e X = ract e X) (Y : C) :
    lact e X ⊗ₘ lact e Y = lact e (X ⊗ Y) := by
  rw [tensorHom_def, whiskerLeft_lact, ← hX, ← comp_whiskerRight, lact_idem e he, lact_tensor]

/-- For a left factor commuting with `e`, the action of `e` between the factors is its action on the left. -/
theorem whiskerLeft_lact_of_comm {X : C} (hX : lact e X = ract e X) (Y : C) :
    X ◁ lact e Y = lact e (X ⊗ Y) := by
  rw [whiskerLeft_lact, ← hX, lact_tensor]

/-- For a right factor commuting with `e`, the action of `e` on the right of the left factor is its action on the
right. -/
theorem whiskerRight_ract_of_comm (X : C) {Y : C} (hY : lact e Y = ract e Y) :
    ract e X ▷ Y = ract e (X ⊗ Y) := by
  rw [← whiskerLeft_lact, hY, ract_tensor]

/-- A state followed by a left action by `e` is `e` followed by the state. -/
theorem state_lact {X : C} (f : 𝟙_ C ⟶ X) : f ≫ lact e X = e ≫ f := by
  rw [← lact_natural, lact_unit]

/-- A state followed by a right action by `e` is `e` followed by the state. -/
theorem state_ract {X : C} (f : 𝟙_ C ⟶ X) : f ≫ ract e X = e ≫ f := by
  rw [← ract_natural, ract_unit]

end Scalars

/-! ### Nested cups -/

section Nest

variable {X₁ Y₁ X₂ Y₂ X₁' Y₁' X₂' Y₂' : C}

/-- The nested cup is natural for maps on the inner legs. -/
theorem nestCup_inner (η₁ : 𝟙_ C ⟶ X₁ ⊗ Y₁) (η₂ : 𝟙_ C ⟶ X₂ ⊗ Y₂) (f₂ : X₂ ⟶ X₂') (g₂ : Y₂ ⟶ Y₂') :
    nestCup η₁ η₂ ≫ ((X₁ ◁ f₂) ⊗ₘ (g₂ ▷ Y₁)) = nestCup η₁ (η₂ ≫ (f₂ ⊗ₘ g₂)) := by
  unfold nestCup
  simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
    Category.assoc]
  monoidal

/-- The insertion of a cup between two legs is natural in the legs. -/
theorem insert_natural (η₂ : 𝟙_ C ⟶ X₂ ⊗ Y₂) (f₁ : X₁ ⟶ X₁') (g₁ : Y₁ ⟶ Y₁') :
    (f₁ ⊗ₘ g₁) ≫ X₁' ◁ ((λ_ Y₁').inv ≫ η₂ ▷ Y₁') =
      X₁ ◁ ((λ_ Y₁).inv ≫ η₂ ▷ Y₁) ≫ (f₁ ⊗ₘ ((X₂ ⊗ Y₂) ◁ g₁)) := by
  have inner : g₁ ≫ (λ_ Y₁').inv ≫ η₂ ▷ Y₁' = (λ_ Y₁).inv ≫ η₂ ▷ Y₁ ≫ (X₂ ⊗ Y₂) ◁ g₁ := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange]
  calc (f₁ ⊗ₘ g₁) ≫ X₁' ◁ ((λ_ Y₁').inv ≫ η₂ ▷ Y₁')
      = X₁ ◁ g₁ ≫ (f₁ ▷ Y₁' ≫ X₁' ◁ ((λ_ Y₁').inv ≫ η₂ ▷ Y₁')) := by rw [tensorHom_def', Category.assoc]
    _ = X₁ ◁ (g₁ ≫ (λ_ Y₁').inv ≫ η₂ ▷ Y₁') ≫ f₁ ▷ _ := by
        rw [← whisker_exchange, ← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = X₁ ◁ ((λ_ Y₁).inv ≫ η₂ ▷ Y₁) ≫ (f₁ ⊗ₘ ((X₂ ⊗ Y₂) ◁ g₁)) := by
        rw [inner, tensorHom_def', ← Category.assoc ((λ_ Y₁).inv), MonoidalCategory.whiskerLeft_comp,
          Category.assoc]

/-- The nested cup is natural for maps on the outer legs. -/
theorem nestCup_outer (η₁ : 𝟙_ C ⟶ X₁ ⊗ Y₁) (η₂ : 𝟙_ C ⟶ X₂ ⊗ Y₂) (f₁ : X₁ ⟶ X₁') (g₁ : Y₁ ⟶ Y₁') :
    nestCup η₁ η₂ ≫ ((f₁ ▷ X₂) ⊗ₘ (Y₂ ◁ g₁)) = nestCup (η₁ ≫ (f₁ ⊗ₘ g₁)) η₂ := by
  unfold nestCup
  simp only [Category.assoc]
  rw [reassoc_of% (insert_natural η₂ f₁ g₁)]
  simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- The nested cup is natural for maps on the four legs. -/
theorem nestCup_comp (η₁ : 𝟙_ C ⟶ X₁ ⊗ Y₁) (η₂ : 𝟙_ C ⟶ X₂ ⊗ Y₂) (f₁ : X₁ ⟶ X₁') (g₁ : Y₁ ⟶ Y₁')
    (f₂ : X₂ ⟶ X₂') (g₂ : Y₂ ⟶ Y₂') :
    nestCup η₁ η₂ ≫ ((f₁ ⊗ₘ f₂) ⊗ₘ (g₂ ⊗ₘ g₁)) = nestCup (η₁ ≫ (f₁ ⊗ₘ g₁)) (η₂ ≫ (f₂ ⊗ₘ g₂)) := by
  have split : (f₁ ⊗ₘ f₂) ⊗ₘ (g₂ ⊗ₘ g₁) = ((X₁ ◁ f₂) ⊗ₘ (g₂ ▷ Y₁)) ≫ ((f₁ ▷ X₂') ⊗ₘ (Y₂' ◁ g₁)) := by
    rw [tensorHom_comp_tensorHom, ← tensorHom_def', ← tensorHom_def]
  rw [split, ← Category.assoc, nestCup_inner, nestCup_outer]

/-- A scalar before the outer cup comes out of the nested cup. -/
theorem nestCup_scalar_left (e : 𝟙_ C ⟶ 𝟙_ C) (η₁ : 𝟙_ C ⟶ X₁ ⊗ Y₁) (η₂ : 𝟙_ C ⟶ X₂ ⊗ Y₂) :
    nestCup (e ≫ η₁) η₂ = e ≫ nestCup η₁ η₂ := by
  unfold nestCup; simp only [Category.assoc]

/-- A scalar before the inner cup comes out of the nested cup when the outer cup is cut by it in the middle. -/
theorem nestCup_scalar_right (e : 𝟙_ C ⟶ 𝟙_ C) (η₁ : 𝟙_ C ⟶ X₁ ⊗ Y₁) (η₂ : 𝟙_ C ⟶ X₂ ⊗ Y₂)
    (h : η₁ ≫ (ract e X₁ ▷ Y₁) = e ≫ η₁) :
    nestCup η₁ (e ≫ η₂) = e ≫ nestCup η₁ η₂ := by
  have mid : X₁ ◁ ((λ_ Y₁).inv ≫ (e ≫ η₂) ▷ Y₁) = (ract e X₁ ▷ Y₁) ≫ X₁ ◁ ((λ_ Y₁).inv ≫ η₂ ▷ Y₁) := by
    rw [← whiskerLeft_lact, ← MonoidalCategory.whiskerLeft_comp]
    congr 1
    simp only [lact, MonoidalCategory.comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
  unfold nestCup
  rw [mid]
  simp only [Category.assoc]
  rw [reassoc_of% h]

end Nest

/-! ### The corner crossing -/

section Corner

variable {P Q : C} {A B : FrobeniusAlgebra d}

/-- **The corner crossing** `(i_A ⊗ i_B)^* τ (i_B ⊗ i_A) : P ⊗ Q → Q ⊗ P`. -/
def cross (iA : A.obj ⟶ P) (iB : B.obj ⟶ Q) (τ : A.obj ⊗ B.obj ⟶ B.obj ⊗ A.obj) : P ⊗ Q ⟶ Q ⊗ P :=
  d.adjoint (iA ⊗ₘ iB) ≫ τ ≫ (iB ⊗ₘ iA)

variable {e : 𝟙_ C ⟶ 𝟙_ C} {iA : A.obj ⟶ P} {iB : B.obj ⟶ Q} {τ : A.obj ⊗ B.obj ⟶ B.obj ⊗ A.obj}

/-- The tensor product of two isometries is an isometry. -/
theorem tensor_iso (iA_iso : iA ≫ d.adjoint iA = 𝟙 _) (iB_iso : iB ≫ d.adjoint iB = 𝟙 _) :
    (iA ⊗ₘ iB) ≫ d.adjoint (iA ⊗ₘ iB) = 𝟙 _ := by
  rw [ReadWords.adjoint_tensorHom', tensorHom_comp_tensorHom, iA_iso, iB_iso, id_tensorHom_id]

/-- The range projection of the tensor product of the corner isometries is the left action of `e`
    on `P ⊗ Q`. -/
theorem tensor_range (he : e ≫ e = e) (hP : lact e P = ract e P) (iA_range : d.adjoint iA ≫ iA = lact e P)
    (iB_range : d.adjoint iB ≫ iB = lact e Q) :
    d.adjoint (iA ⊗ₘ iB) ≫ (iA ⊗ₘ iB) = lact e (P ⊗ Q) := by
  rw [ReadWords.adjoint_tensorHom', tensorHom_comp_tensorHom, iA_range, iB_range, lact_tensorHom e he hP]

variable (he : e ≫ e = e) (hP : lact e P = ract e P) (hQ : lact e Q = ract e Q)
  (iA_iso : iA ≫ d.adjoint iA = 𝟙 _) (iA_range : d.adjoint iA ≫ iA = lact e P)
  (iB_iso : iB ≫ d.adjoint iB = 𝟙 _) (iB_range : d.adjoint iB ≫ iB = lact e Q)
  (τ_left : τ ≫ d.adjoint τ = 𝟙 _) (τ_right : d.adjoint τ ≫ τ = 𝟙 _)

include he hP iA_iso iA_range iB_iso iB_range τ_left in
/-- The initial projection of the corner crossing is the action of `e`. -/
theorem cross_iso : cross iA iB τ ≫ d.adjoint (cross iA iB τ) = lact e (P ⊗ Q) := by
  unfold cross
  simp only [adjoint_comp', adjoint_adjoint', Category.assoc]
  rw [reassoc_of% (tensor_iso iB_iso iA_iso), reassoc_of% τ_left, tensor_range he hP iA_range iB_range]

include he hQ iA_iso iA_range iB_iso iB_range τ_right in
/-- The final projection of the corner crossing is the action of `e`. -/
theorem cross_coiso : d.adjoint (cross iA iB τ) ≫ cross iA iB τ = lact e (Q ⊗ P) := by
  unfold cross
  simp only [adjoint_comp', adjoint_adjoint', Category.assoc]
  rw [reassoc_of% (tensor_iso iA_iso iB_iso), reassoc_of% τ_right, tensor_range he hQ iB_range iA_range]

include he hP iA_iso iA_range iB_iso iB_range in
/-- The corner crossing is fixed by the left action of `e` on its source. -/
theorem lact_cross : lact e (P ⊗ Q) ≫ cross iA iB τ = cross iA iB τ := by
  unfold cross
  rw [← tensor_range he hP iA_range iB_range, Category.assoc, reassoc_of% (tensor_iso iA_iso iB_iso)]

include he hQ iA_iso iA_range iB_iso iB_range in
/-- The corner crossing is fixed by the left action of `e` on its target. -/
theorem cross_lact : cross iA iB τ ≫ lact e (Q ⊗ P) = cross iA iB τ := by
  unfold cross
  rw [← tensor_range he hQ iB_range iA_range, Category.assoc, Category.assoc,
    reassoc_of% (tensor_iso iB_iso iA_iso)]

section Units

variable {unitP : 𝟙_ C ⟶ P} {unitQ : 𝟙_ C ⟶ Q}

include iA_iso iA_range in
/-- The cut unit of `P`, read in `A`, is the unit of `A`. -/
theorem unit_adjoint (iA_unit : A.unit ≫ iA = unitP ≫ lact e P) : unitP ≫ d.adjoint iA = A.unit := by
  calc unitP ≫ d.adjoint iA = unitP ≫ (d.adjoint iA ≫ iA) ≫ d.adjoint iA := by
        rw [Category.assoc, iA_iso, Category.comp_id]
    _ = A.unit := by
        rw [iA_range, ← Category.assoc, ← iA_unit, Category.assoc, iA_iso, Category.comp_id]

include he hQ iA_iso iA_range iB_range in
/-- **The unit flip of `P`** through the corner crossing, cut by `e`. -/
theorem cross_unitP (iA_unit : A.unit ≫ iA = unitP ≫ lact e P)
    (τ_unit_A : (λ_ B.obj).inv ≫ (A.unit ▷ B.obj) ≫ τ = (ρ_ B.obj).inv ≫ (B.obj ◁ A.unit)) :
    (λ_ Q).inv ≫ (unitP ▷ Q) ≫ cross iA iB τ = lact e Q ≫ (ρ_ Q).inv ≫ (Q ◁ unitP) := by
  have nat : ((ρ_ Q).inv ≫ Q ◁ unitP) ≫ lact e (Q ⊗ P) = lact e Q ≫ (ρ_ Q).inv ≫ Q ◁ unitP :=
    (lact_natural e _).symm
  unfold cross
  calc (λ_ Q).inv ≫ (unitP ▷ Q) ≫ d.adjoint (iA ⊗ₘ iB) ≫ τ ≫ (iB ⊗ₘ iA)
      = (λ_ Q).inv ≫ ((unitP ≫ d.adjoint iA) ⊗ₘ d.adjoint iB) ≫ τ ≫ (iB ⊗ₘ iA) := by
        rw [ReadWords.adjoint_tensorHom', whiskerRight_comp_tensorHom_assoc]
    _ = d.adjoint iB ≫ (λ_ B.obj).inv ≫ (A.unit ▷ B.obj) ≫ τ ≫ (iB ⊗ₘ iA) := by
        rw [unit_adjoint iA_iso iA_range iA_unit, leftUnitor_inv_comp_tensorHom_assoc]
    _ = d.adjoint iB ≫ (ρ_ B.obj).inv ≫ (B.obj ◁ A.unit) ≫ (iB ⊗ₘ iA) := by
        rw [reassoc_of% τ_unit_A]
    _ = (d.adjoint iB ≫ iB) ≫ (ρ_ Q).inv ≫ Q ◁ (A.unit ≫ iA) := by
        rw [whiskerLeft_comp_tensorHom, rightUnitor_inv_comp_tensorHom, Category.assoc]
    _ = lact e Q ≫ ((ρ_ Q).inv ≫ Q ◁ unitP) ≫ lact e (Q ⊗ P) := by
        rw [iB_range, iA_unit, MonoidalCategory.whiskerLeft_comp, whiskerLeft_lact_of_comm e hQ,
          Category.assoc]
    _ = lact e Q ≫ (ρ_ Q).inv ≫ (Q ◁ unitP) := by
        rw [nat, ← Category.assoc, lact_idem e he]

include he hP iB_iso iB_range iA_range in
/-- **The unit flip of `Q`** through the corner crossing, cut by `e`. -/
theorem cross_unitQ (iB_unit : B.unit ≫ iB = unitQ ≫ lact e Q)
    (τ_unit_B : (ρ_ A.obj).inv ≫ (A.obj ◁ B.unit) ≫ τ = (λ_ A.obj).inv ≫ (B.unit ▷ A.obj)) :
    (ρ_ P).inv ≫ (P ◁ unitQ) ≫ cross iA iB τ = lact e P ≫ (λ_ P).inv ≫ (unitQ ▷ P) := by
  have nat : ((λ_ P).inv ≫ unitQ ▷ P) ≫ lact e (Q ⊗ P) = lact e P ≫ (λ_ P).inv ≫ unitQ ▷ P :=
    (lact_natural e _).symm
  unfold cross
  calc (ρ_ P).inv ≫ (P ◁ unitQ) ≫ d.adjoint (iA ⊗ₘ iB) ≫ τ ≫ (iB ⊗ₘ iA)
      = (ρ_ P).inv ≫ (d.adjoint iA ⊗ₘ (unitQ ≫ d.adjoint iB)) ≫ τ ≫ (iB ⊗ₘ iA) := by
        rw [ReadWords.adjoint_tensorHom', whiskerLeft_comp_tensorHom_assoc]
    _ = d.adjoint iA ≫ (ρ_ A.obj).inv ≫ (A.obj ◁ B.unit) ≫ τ ≫ (iB ⊗ₘ iA) := by
        rw [unit_adjoint iB_iso iB_range iB_unit, rightUnitor_inv_comp_tensorHom_assoc]
    _ = d.adjoint iA ≫ (λ_ A.obj).inv ≫ (B.unit ▷ A.obj) ≫ (iB ⊗ₘ iA) := by
        rw [reassoc_of% τ_unit_B]
    _ = (d.adjoint iA ≫ iA) ≫ (λ_ P).inv ≫ (B.unit ≫ iB) ▷ P := by
        rw [whiskerRight_comp_tensorHom, leftUnitor_inv_comp_tensorHom, Category.assoc]
    _ = lact e P ≫ ((λ_ P).inv ≫ unitQ ▷ P) ≫ lact e (Q ⊗ P) := by
        rw [iA_range, iB_unit, MonoidalCategory.comp_whiskerRight, ← lact_tensor, Category.assoc]
    _ = lact e P ≫ (λ_ P).inv ≫ (unitQ ▷ P) := by
        rw [nat, ← Category.assoc, lact_idem e he]

end Units

section Cups

variable {mulP : P ⊗ P ⟶ P} {unitP : 𝟙_ C ⟶ P} {mulQ : Q ⊗ Q ⟶ Q} {unitQ : 𝟙_ C ⟶ Q}

include iA_iso iA_range in
/-- The cup of `P` read in `A` is the cup of `A`. -/
theorem cup_adjoint (iA_mul : (iA ⊗ₘ iA) ≫ mulP = A.mul ≫ iA) (iA_unit : A.unit ≫ iA = unitP ≫ lact e P) :
    (unitP ≫ d.adjoint mulP) ≫ (d.adjoint iA ⊗ₘ d.adjoint iA) = A.unit ≫ d.adjoint A.mul := by
  have h := congrArg d.adjoint iA_mul
  simp only [adjoint_comp', ReadWords.adjoint_tensorHom'] at h
  rw [← unit_adjoint iA_iso iA_range iA_unit, Category.assoc, Category.assoc, ← h]

include he hP iA_iso iA_range in
/-- The cup of `A` carried back to `P` is the cup of `P` cut by `e`. -/
theorem cup_back (iA_mul : (iA ⊗ₘ iA) ≫ mulP = A.mul ≫ iA) (iA_unit : A.unit ≫ iA = unitP ≫ lact e P) :
    (A.unit ≫ d.adjoint A.mul) ≫ (iA ⊗ₘ iA) = e ≫ unitP ≫ d.adjoint mulP := by
  rw [← cup_adjoint iA_iso iA_range iA_mul iA_unit, Category.assoc, Category.assoc, tensorHom_comp_tensorHom,
    iA_range, lact_tensorHom e he hP, ← Category.assoc, state_lact]

include he hP hQ iA_iso iA_range iB_iso iB_range in
/-- **The nested cups** of `P` and `Q` carried by the corner crossing are the reversed nested cups cut by `e`. -/
theorem cross_nest (iA_mul : (iA ⊗ₘ iA) ≫ mulP = A.mul ≫ iA) (iA_unit : A.unit ≫ iA = unitP ≫ lact e P)
    (iB_mul : (iB ⊗ₘ iB) ≫ mulQ = B.mul ≫ iB) (iB_unit : B.unit ≫ iB = unitQ ≫ lact e Q)
    (τ_nest : nestCup (A.unit ≫ d.adjoint A.mul) (B.unit ≫ d.adjoint B.mul) ≫ (τ ⊗ₘ d.adjoint τ) =
      nestCup (B.unit ≫ d.adjoint B.mul) (A.unit ≫ d.adjoint A.mul)) :
    nestCup (unitP ≫ d.adjoint mulP) (unitQ ≫ d.adjoint mulQ) ≫ (cross iA iB τ ⊗ₘ d.adjoint (cross iA iB τ)) =
      e ≫ nestCup (unitQ ≫ d.adjoint mulQ) (unitP ≫ d.adjoint mulP) := by
  have split : cross iA iB τ ⊗ₘ d.adjoint (cross iA iB τ) =
      ((d.adjoint iA ⊗ₘ d.adjoint iB) ⊗ₘ (d.adjoint iB ⊗ₘ d.adjoint iA)) ≫ (τ ⊗ₘ d.adjoint τ) ≫
        ((iB ⊗ₘ iA) ⊗ₘ (iA ⊗ₘ iB)) := by
    unfold cross
    simp only [adjoint_comp', adjoint_adjoint', ReadWords.adjoint_tensorHom', tensorHom_comp_tensorHom,
      Category.assoc]
  have hmid : (unitQ ≫ d.adjoint mulQ) ≫ (ract e Q ▷ Q) = e ≫ unitQ ≫ d.adjoint mulQ := by
    rw [← hQ, ← lact_tensor, state_lact]
  rw [split, ← Category.assoc, nestCup_comp, cup_adjoint iA_iso iA_range iA_mul iA_unit,
    cup_adjoint iB_iso iB_range iB_mul iB_unit, reassoc_of% τ_nest, nestCup_comp,
    cup_back he hQ iB_iso iB_range iB_mul iB_unit, cup_back he hP iA_iso iA_range iA_mul iA_unit,
    nestCup_scalar_left, nestCup_scalar_right e _ _ hmid, ← Category.assoc, he]

end Cups

end Corner

end CornerCross

/-! ### The corner data at a chain datum over the words -/

section Words

open SymPlGH.Decision.Spaces

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type} {read : L → BimCat F}
  {act : ActualClass (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F)))}

/-- **The corner data of the joint crossing** (Lemma 15.16, Steps 3–4) at a chain datum over the words read in the
bimodules over the reference:

* a central projection `e` of the unit, actual, commuting with both probes, such that `eW` is faithful on the
  right and `Wᵛe` on the left (Lemma 15.16: `e` has positive rank in every block, (Lemma 15.16));
* the corners `eP` and `eQ` of the probes as special dagger Frobenius algebras `A` (`e·calA`) and `B` (`e·calD`)
  through isometries `i_A`, `i_B` with range projections the action of `e`, carrying products and units (the seed
  gauge and the corner isometry, Lemma 15.16);
* the crossing `τ : A ⊗ B → B ⊗ A` (`e F(τ)` in the proof of Lemma 15.16): unitary, flipping both
  units, carrying the nested
  cups of `A` and `B` to the reversed nested cups (Lemma 15.16 and Theorem 15.11), with actual conjugate on the
  probes (Lemma 13.19). -/
structure ChainData.JointCorner (D : ChainData (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) act) where
  /-- The central projection of the corner. -/
  e : 𝟙_ (ReadWords.Words read) ⟶ 𝟙_ (ReadWords.Words read)
  e_idem : e ≫ e = e
  e_adjoint : (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint e = e
  e_actual : e ∈ act.actual
  e_P : UnitCommutes e D.P.obj
  e_Q : UnitCommutes e D.Q.obj
  /-- `eW` is faithful on the right (for Lemma 14.20). -/
  faith_W : ∀ k : 𝟙_ (ReadWords.Words read) ⟶ 𝟙_ (ReadWords.Words read), k ≫ k = k →
    (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint k = k → k ≠ 0 →
    lact e D.W ≫ ract k D.W ≠ 0
  /-- `Wᵛe` is faithful on the left (for Lemma 14.20). -/
  faith_Wd : ∀ k : 𝟙_ (ReadWords.Words read) ⟶ 𝟙_ (ReadWords.Words read), k ≫ k = k →
    (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint k = k → k ≠ 0 →
    lact k D.Wd ≫ ract e D.Wd ≠ 0
  /-- The corner `e·calA` of the left probe. -/
  A : FrobeniusAlgebra (BimCat.bimMonoidalDagger (F := F))
  /-- The corner `e·calD` of the right probe. -/
  B : FrobeniusAlgebra (BimCat.bimMonoidalDagger (F := F))
  iA : A.obj ⟶ Words.real read D.P.obj
  iB : B.obj ⟶ Words.real read D.Q.obj
  iA_iso : iA ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint iA = 𝟙 A.obj
  iA_range : (BimCat.bimMonoidalDagger (F := F)).adjoint iA ≫ iA = unitLeft e.hom (Words.real read D.P.obj)
  iA_mul : (iA ⊗ₘ iA) ≫ D.P.mul.hom = A.mul ≫ iA
  iA_unit : A.unit ≫ iA = D.P.unit.hom ≫ unitLeft e.hom (Words.real read D.P.obj)
  iB_iso : iB ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint iB = 𝟙 B.obj
  iB_range : (BimCat.bimMonoidalDagger (F := F)).adjoint iB ≫ iB = unitLeft e.hom (Words.real read D.Q.obj)
  iB_mul : (iB ⊗ₘ iB) ≫ D.Q.mul.hom = B.mul ≫ iB
  iB_unit : B.unit ≫ iB = D.Q.unit.hom ≫ unitLeft e.hom (Words.real read D.Q.obj)
  /-- The crossing of the corners. -/
  τ : A.obj ⊗ B.obj ⟶ B.obj ⊗ A.obj
  τ_unitary_left : τ ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint τ = 𝟙 _
  τ_unitary_right : (BimCat.bimMonoidalDagger (F := F)).adjoint τ ≫ τ = 𝟙 _
  /-- The conjugate of the crossing on the probes is actual (for Lemma 14.20). -/
  cross_actual : (InducedCategory.homMk (CornerCross.cross iA iB τ) : D.P.obj ⊗ D.Q.obj ⟶ D.Q.obj ⊗ D.P.obj) ∈
    act.actual
  τ_unit_A : (λ_ B.obj).inv ≫ (A.unit ▷ B.obj) ≫ τ = (ρ_ B.obj).inv ≫ (B.obj ◁ A.unit)
  τ_unit_B : (ρ_ A.obj).inv ≫ (A.obj ◁ B.unit) ≫ τ = (λ_ A.obj).inv ≫ (B.unit ▷ A.obj)
  τ_nest : nestCup (A.unit ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint A.mul)
      (B.unit ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint B.mul) ≫
      (τ ⊗ₘ (BimCat.bimMonoidalDagger (F := F)).adjoint τ) =
    nestCup (B.unit ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint B.mul)
      (A.unit ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint A.mul)

namespace ChainData.JointCorner

variable {D : ChainData (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) act} (J : D.JointCorner)

/-- **The corner crossing** `(i_A ⊗ i_B)^* τ (i_B ⊗ i_A) : P ⊗ Q → Q ⊗ P` as a map of words. -/
def cross : D.P.obj ⊗ D.Q.obj ⟶ D.Q.obj ⊗ D.P.obj :=
  InducedCategory.homMk (CornerCross.cross J.iA J.iB J.τ)

/-- The joint crossing is the corner crossing of its isometries and twist. -/
theorem cross_hom : J.cross.hom = CornerCross.cross J.iA J.iB J.τ := rfl

/-- The corner projection of the joint corner is idempotent. -/
theorem e_idem_hom : J.e.hom ≫ J.e.hom = J.e.hom := congrArg InducedCategory.Hom.hom J.e_idem

/-- The corner projection acts equally on the left and the right of the realized `P`. -/
theorem e_P_hom : lact J.e.hom (Words.real read D.P.obj) = ract J.e.hom (Words.real read D.P.obj) :=
  congrArg InducedCategory.Hom.hom J.e_P

/-- The corner projection acts equally on the left and the right of the realized `Q`. -/
theorem e_Q_hom : lact J.e.hom (Words.real read D.Q.obj) = ract J.e.hom (Words.real read D.Q.obj) :=
  congrArg InducedCategory.Hom.hom J.e_Q

/-- The initial projection of the corner crossing is the action of `e` on `P ⊗ Q`. -/
theorem cross_iso :
    J.cross ≫ (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint J.cross =
      lact J.e (D.P.obj ⊗ D.Q.obj) := by
  ext
  exact CornerCross.cross_iso J.e_idem_hom J.e_P_hom J.iA_iso J.iA_range J.iB_iso J.iB_range J.τ_unitary_left

/-- The final projection of the corner crossing is the action of `e` on `Q ⊗ P`. -/
theorem cross_coiso :
    (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint J.cross ≫ J.cross =
      lact J.e (D.Q.obj ⊗ D.P.obj) := by
  ext
  exact CornerCross.cross_coiso J.e_idem_hom J.e_Q_hom J.iA_iso J.iA_range J.iB_iso J.iB_range
    J.τ_unitary_right

/-- The joint crossing is fixed by the left action of the corner projection on its source. -/
theorem lact_cross : lact J.e (D.P.obj ⊗ D.Q.obj) ≫ J.cross = J.cross := by
  ext
  exact CornerCross.lact_cross J.e_idem_hom J.e_P_hom J.iA_iso J.iA_range J.iB_iso J.iB_range

/-- The joint crossing is fixed by the left action of the corner projection on its target. -/
theorem cross_lact : J.cross ≫ lact J.e (D.Q.obj ⊗ D.P.obj) = J.cross := by
  ext
  exact CornerCross.cross_lact J.e_idem_hom J.e_Q_hom J.iA_iso J.iA_range J.iB_iso J.iB_range

/-- **The unit flip of `P`** through the corner crossing, cut by `e`. -/
theorem cross_unitP :
    (λ_ D.Q.obj).inv ≫ (D.P.unit ▷ D.Q.obj) ≫ J.cross = lact J.e D.Q.obj ≫ (ρ_ D.Q.obj).inv ≫ (D.Q.obj ◁ D.P.unit) := by
  ext
  exact CornerCross.cross_unitP J.e_idem_hom J.e_Q_hom J.iA_iso J.iA_range J.iB_range J.iA_unit J.τ_unit_A

/-- **The unit flip of `Q`** through the corner crossing, cut by `e`. -/
theorem cross_unitQ :
    (ρ_ D.P.obj).inv ≫ (D.P.obj ◁ D.Q.unit) ≫ J.cross = lact J.e D.P.obj ≫ (λ_ D.P.obj).inv ≫ (D.Q.unit ▷ D.P.obj) := by
  ext
  exact CornerCross.cross_unitQ J.e_idem_hom J.e_P_hom J.iA_range J.iB_iso J.iB_range J.iB_unit J.τ_unit_B

/-- **The nested cups** of the probes carried by the corner crossing are the reversed nested cups cut by `e`. -/
theorem cross_nest :
    nestCup (D.P.unit ≫ (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint D.P.mul)
        (D.Q.unit ≫ (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint D.Q.mul) ≫
        (J.cross ⊗ₘ (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint J.cross) =
      J.e ≫ nestCup (D.Q.unit ≫ (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint D.Q.mul)
        (D.P.unit ≫ (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint D.P.mul) := by
  ext
  exact CornerCross.cross_nest J.e_idem_hom J.e_P_hom J.e_Q_hom J.iA_iso J.iA_range J.iB_iso J.iB_range
    J.iA_mul J.iA_unit J.iB_mul J.iB_unit J.τ_nest

end ChainData.JointCorner

end Words

end SymPlGH.Evaluation.Odd.Chains
