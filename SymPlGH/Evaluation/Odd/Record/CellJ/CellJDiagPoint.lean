module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAlgebra
public import SymPlGH.Evaluation.Odd.Record.Cut.CutLoopCentre
public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsCentreFacts
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutPassMaps

/-!
# The diagonal of the centre of the vacuum in the comparison range (Lemma 15.17)

Lemma 15.17 (`b (Z ⊗ 1) w = Σ_i p_i ⊗ p_i`, `Z^* = Z`,
`m (1 ⊗ Z) m^* = b⁻¹ 1_B`).

On a vacuum on the range of a projection (`RangeCentre`), with `w = η m^*` and `Z` its centre projection:
`m^* (Z ⊗ Z) m = d_B⁻¹ Z` (`RangeCentre.comul_centre_mul`), and the diagonal `x = w (Z ⊗ 1)`, inserted between two
letters and multiplied into both, gives `d_B⁻¹ x` (`RangeCentre.diag_insertMul`).

For detectors, the monodromy of a cable is trivial on a projection when it is trivial for each strand
(`DetectorPassage.monodromy_cable_left`, `_right`).

At a cut with crossings and a vacuum on the range of its vacuum projection (`CutVacuumCentre`), with `Λ` the loop
projection of the whole host (equal to `Z` on the vacuum):

* `jDiag`: **the diagonal of the centre**, `w (Λ ⊗ 1) = (Z ⊗ 1) w = d_B⁻¹ Σ_i p_i ⊗ p_i`; symmetric (`jDiag_symm`),
  in the range `J′` (`jDiag_range`);
* `jDiag_unit`: `jUnit = jDiag (d_B⁻¹ (1 ⊗ η^* η))`, the counit contraction of the second letter and the unit;
* `jDiag_mul_self`: **the diagonal is idempotent** for the product of the comparison code;
* `vac_monodromy`: the vacuum of the host has trivial monodromy with the host (Section 15);
  `loop_vac_crossed`: the loops equalize the two right actions of the vacuum;
* `jDiag_central`: **the diagonal is central**: the products with it on the left and on the right agree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents SymPlGH SymPlGH.Evaluation.Symmetric
open SymPlGH.ComplexDagger SymPlGH.CompactOpening

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u' v'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace RangeCentre

variable {D : MonoidalDagger C} {H : C} (B : RangeCentre D H)

/-- **The centre is a module map over itself**, on the range: `(e ⊗ Z) m Z = (Z ⊗ Z) m`. -/
theorem centre_mul_centre : (B.e ⊗ₘ sepMorW D B.mul B.unit B.self) ≫ B.mul ≫ sepMorW D B.mul B.unit B.self =
    (sepMorW D B.mul B.unit B.self ⊗ₘ sepMorW D B.mul B.unit B.self) ≫ B.mul := by
  have hm := B.toVacuumCentre.regular.left_loopProj_of_crossed B.toVacuumCentre.regular.loopProj
    B.toVacuumCentre.regular.loopProj_crossed
  change (B.rObj ◁ sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) ≫ B.rMul ≫
      sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map =
    (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map ▷ B.rObj) ≫
      (B.rObj ◁ sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) ≫ B.rMul at hm
  rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id, ← Category.assoc (_ ⊗ₘ 𝟙 B.rObj),
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id] at hm
  have h := congrArg (DaggerKaroubi.underlying D.toComplexDagger) hm
  change (B.e ⊗ₘ DaggerKaroubi.underlying D.toComplexDagger
      (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map)) ≫ B.mul ≫
      DaggerKaroubi.underlying D.toComplexDagger
        (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) =
    (DaggerKaroubi.underlying D.toComplexDagger
      (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) ⊗ₘ
      DaggerKaroubi.underlying D.toComplexDagger
        (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map)) ≫ B.mul at h
  rwa [B.und_sepMorW] at h

/-- **The centre diagram**: `m^* (Z ⊗ Z) m = d_B⁻¹ Z` (Lemma 15.17: the diagram has the eigenvalue
`1 / d_B` on the centre). -/
theorem comul_centre_mul : D.adjoint B.mul ≫ (sepMorW D B.mul B.unit B.self ⊗ₘ sepMorW D B.mul B.unit B.self) ≫
    B.mul = ((B.dB : ℂ))⁻¹ • sepMorW D B.mul B.unit B.self := by
  rw [← B.centre_mul_centre, ← Category.assoc (B.e ⊗ₘ _) B.mul, B.e_tensor_mul]
  simp only [Category.assoc]
  rw [reassoc_of% B.centre_column, Linear.smul_comp, B.proj_sepMorW]

/-- The adjoint product absorbs the range on its input: `e m^* = m^*`. -/
theorem proj_comul : B.e ≫ D.adjoint B.mul = D.adjoint B.mul := by
  have h := congrArg D.adjoint B.mul_proj
  rwa [D.adjoint_comp, B.e_adj] at h

/-- The cup with a point inserted on the right of the product: `ρ⁻¹ (1 ⊗ η m^*) α⁻¹ (m ⊗ 1) = m^*`. -/
theorem insert_cup : (ρ_ H).inv ≫ (H ◁ (B.unit ≫ D.adjoint B.mul)) ≫ (α_ H H H).inv ≫ (B.mul ▷ H) =
    D.adjoint B.mul := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, B.frobenius, ← Category.assoc, ← Category.assoc,
    Category.assoc (ρ_ H).inv, B.mul_unit, B.proj_comul]

/-- The coassociativity of the cup: `η m^* (m^* ⊗ 1) α = η m^* (1 ⊗ m^*)`. -/
theorem comul_coassoc : D.adjoint B.mul ≫ (D.adjoint B.mul ▷ H) ≫ (α_ H H H).hom =
    D.adjoint B.mul ≫ (H ◁ D.adjoint B.mul) := by
  have h := congrArg D.adjoint B.mul_assoc
  simp only [D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight, D.adjoint_associator,
    Category.assoc] at h
  rw [← Category.assoc, h]
  simp

/-- The insertion of a two-leg point between two letters followed by the two products. -/
def insertMul (m : H ⊗ H ⟶ H) (x : 𝟙_ C ⟶ H ⊗ H) : H ⊗ H ⟶ H ⊗ H :=
  (((ρ_ H).inv ≫ (H ◁ x)) ▷ H) ≫ (α_ H (H ⊗ H) H).hom ≫ (H ◁ (α_ H H H).hom) ≫ (α_ H H (H ⊗ H)).inv ≫ (m ⊗ₘ m)

/-- Inserting a multiplication into a vector of the square. -/
theorem insertMul_eq (m : H ⊗ H ⟶ H) (x : 𝟙_ C ⟶ H ⊗ H) : insertMul m x =
    (((ρ_ H).inv ≫ (H ◁ x) ≫ (α_ H H H).inv ≫ (m ▷ H)) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ m) := by
  unfold insertMul
  rw [MonoidalCategory.tensorHom_def]
  monoidal

/-- **The insertion is natural** for a map on all four letters. -/
theorem insertMul_proj (m : H ⊗ H ⟶ H) (x : 𝟙_ C ⟶ H ⊗ H) (e : H ⟶ H) :
    (e ⊗ₘ e) ≫ insertMul m (x ≫ (e ⊗ₘ e)) = insertMul ((e ⊗ₘ e) ≫ m) x := by
  have k : e ≫ (ρ_ H).inv ≫ (H ◁ (x ≫ (e ⊗ₘ e))) = (ρ_ H).inv ≫ (H ◁ x) ≫ (e ⊗ₘ (e ⊗ₘ e)) := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← MonoidalCategory.tensorHom_def']
  have h1 : (e ⊗ₘ e) ≫ (((ρ_ H).inv ≫ (H ◁ (x ≫ (e ⊗ₘ e)))) ▷ H) =
      (((ρ_ H).inv ≫ (H ◁ x)) ▷ H) ≫ ((e ⊗ₘ (e ⊗ₘ e)) ⊗ₘ e) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp, Category.assoc, k]
  have h2 : ((e ⊗ₘ (e ⊗ₘ e)) ⊗ₘ e) ≫ (α_ H (H ⊗ H) H).hom ≫ (H ◁ (α_ H H H).hom) ≫ (α_ H H (H ⊗ H)).inv =
      (α_ H (H ⊗ H) H).hom ≫ (H ◁ (α_ H H H).hom) ≫ (α_ H H (H ⊗ H)).inv ≫ ((e ⊗ₘ e) ⊗ₘ (e ⊗ₘ e)) := by
    simp only [MonoidalCategory.tensorHom_def]
    monoidal
  unfold insertMul
  rw [← tensorHom_comp_tensorHom, reassoc_of% h1, reassoc_of% h2]

/-- **The diagonal of the centre is idempotent for the insertion**, on the range: with `x = w (Z ⊗ 1) = w (1 ⊗ Z)`,
`x ((x inserted), m ⊗ m) = d_B⁻¹ x` (Lemma 15.17: the inclusion of their units uses the diagonal of Z and is a
central idempotent by the product computation). -/
theorem diag_insertMul
    (hsym : (B.unit ≫ D.adjoint B.mul) ≫ (sepMorW D B.mul B.unit B.self ▷ H) =
      (B.unit ≫ D.adjoint B.mul) ≫ (H ◁ sepMorW D B.mul B.unit B.self)) :
    ((B.unit ≫ D.adjoint B.mul) ≫ (sepMorW D B.mul B.unit B.self ▷ H)) ≫
        insertMul B.mul ((B.unit ≫ D.adjoint B.mul) ≫ (sepMorW D B.mul B.unit B.self ▷ H)) =
      ((B.dB : ℂ))⁻¹ • ((B.unit ≫ D.adjoint B.mul) ≫ (sepMorW D B.mul B.unit B.self ▷ H)) := by
  set Z := sepMorW D B.mul B.unit B.self with hZ
  have hA : (ρ_ H).inv ≫ (H ◁ ((B.unit ≫ D.adjoint B.mul) ≫ (Z ▷ H))) ≫ (α_ H H H).inv ≫ (B.mul ▷ H) =
      D.adjoint B.mul ≫ (H ◁ Z) := by
    rw [hsym, MonoidalCategory.whiskerLeft_comp H (B.unit ≫ D.adjoint B.mul) (H ◁ Z), Category.assoc,
      associator_inv_naturality_right_assoc, whisker_exchange, reassoc_of% B.insert_cup]
  have key : (H ◁ Z) ≫ ((D.adjoint B.mul ≫ (H ◁ Z)) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ B.mul) =
      (D.adjoint B.mul ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ ((Z ⊗ₘ Z) ≫ B.mul)) := by
    rw [comp_whiskerRight, Category.assoc, whisker_exchange_assoc, MonoidalCategory.tensorHom_def']
    monoidal
  rw [insertMul_eq, hA, hsym]
  simp only [Category.assoc]
  rw [key, reassoc_of% B.comul_coassoc, ← MonoidalCategory.whiskerLeft_comp, B.comul_centre_mul,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul]

end RangeCentre

/-! ### The laws on a smaller range -/

section CutRange

variable {X : C} (J P : X ⟶ X) (raw : X ⊗ X ⟶ X) (q : 𝟙_ C ⟶ X)

/-- On a range `P` inside `J` (`P J = J P = P`), the product `(P ⊗ P) raw P` is the product `(J ⊗ J) raw J` between
the projections onto `P`. -/
theorem rangeCut_mul_eq (hPJ : P ≫ J = P) (hJP : J ≫ P = P) :
    (P ⊗ₘ P) ≫ raw ≫ P = (P ⊗ₘ P) ≫ ((J ⊗ₘ J) ≫ raw ≫ J) ≫ P := by
  simp only [Category.assoc]
  rw [hJP, ← Category.assoc (P ⊗ₘ P) (J ⊗ₘ J), tensorHom_comp_tensorHom, hPJ]

/-- **A central point of `J` in the range `P` is central for the product on `P`.** -/
theorem rangeCut_central (hPJ : P ≫ J = P) (hJP : J ≫ P = P) (hq : q ≫ P = q)
    (hc : (λ_ X).inv ≫ (q ▷ X) ≫ ((J ⊗ₘ J) ≫ raw ≫ J) = (ρ_ X).inv ≫ (X ◁ q) ≫ ((J ⊗ₘ J) ≫ raw ≫ J)) :
    (λ_ X).inv ≫ (q ▷ X) ≫ ((P ⊗ₘ P) ≫ raw ≫ P) = (ρ_ X).inv ≫ (X ◁ q) ≫ ((P ⊗ₘ P) ≫ raw ≫ P) := by
  have hL : (λ_ X).inv ≫ (q ▷ X) ≫ (P ⊗ₘ P) = P ≫ (λ_ X).inv ≫ (q ▷ X) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, hq, MonoidalCategory.tensorHom_def',
      ← Category.assoc (λ_ X).inv, ← leftUnitor_inv_naturality, Category.assoc, tensorHom_id]
  have hR : (ρ_ X).inv ≫ (X ◁ q) ≫ (P ⊗ₘ P) = P ≫ (ρ_ X).inv ≫ (X ◁ q) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, hq, MonoidalCategory.tensorHom_def,
      ← Category.assoc (ρ_ X).inv, ← rightUnitor_inv_naturality, Category.assoc, id_tensorHom]
  rw [rangeCut_mul_eq J P raw hPJ hJP, reassoc_of% hL, reassoc_of% hR]
  simp only [Category.assoc] at hc ⊢
  rw [reassoc_of% hc]

end CutRange

end SymPlGH.Evaluation.Odd.Structure


namespace SymPlGH.Decision.Spaces.Pair.DetectorPassage

open CategoryTheory MonoidalCategory

universe u'' v''

variable {C : Type u''} [Category.{v''} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The monodromy of a cable of passing detectors** is trivial on a projection `p` of the passed detector when it
is trivial for each of the two (the second keeping `p`). -/
theorem monodromy_cable_left (X₁ X₂ Y : DetectorPassage d) (p : Y.obj ⟶ Y.obj)
    (h₁ : (X₁.obj ◁ p) ≫ X₁.pass Y.obj ≫ Y.pass X₁.obj = X₁.obj ◁ p)
    (h₂ : (X₂.obj ◁ p) ≫ X₂.pass Y.obj ≫ Y.pass X₂.obj = X₂.obj ◁ p) (hn : X₂.Natural p) :
    ((X₁.obj ⊗ X₂.obj) ◁ p) ≫ (cable X₁ X₂).pass Y.obj ≫ Y.pass (X₁.obj ⊗ X₂.obj) =
      (X₁.obj ⊗ X₂.obj) ◁ p := by
  change ((X₁.obj ⊗ X₂.obj) ◁ p) ≫ cablePass X₁ X₂ Y.obj ≫ Y.pass (X₁.obj ⊗ X₂.obj) = _
  unfold Natural at hn
  rw [Y.tensor]
  unfold cablePass
  calc _ = (α_ _ _ _).hom ≫ (X₁.obj ◁ ((X₂.obj ◁ p) ≫ X₂.pass Y.obj)) ≫ (α_ _ _ _).inv ≫
        ((X₁.pass Y.obj ≫ Y.pass X₁.obj) ▷ X₂.obj) ≫ (α_ _ _ _).hom ≫ (X₁.obj ◁ Y.pass X₂.obj) ≫
        (α_ _ _ _).inv := by monoidal
    _ = (α_ _ _ _).hom ≫ (X₁.obj ◁ X₂.pass Y.obj) ≫ (α_ _ _ _).inv ≫
        (((X₁.obj ◁ p) ≫ X₁.pass Y.obj ≫ Y.pass X₁.obj) ▷ X₂.obj) ≫ (α_ _ _ _).hom ≫
        (X₁.obj ◁ Y.pass X₂.obj) ≫ (α_ _ _ _).inv := by rw [hn]; monoidal
    _ = (α_ _ _ _).hom ≫ (X₁.obj ◁ ((X₂.obj ◁ p) ≫ X₂.pass Y.obj ≫ Y.pass X₂.obj)) ≫ (α_ _ _ _).inv := by
        rw [h₁, ← Category.assoc (X₂.obj ◁ p), hn]; monoidal
    _ = _ := by rw [h₂]; monoidal

/-- **The monodromy through a cable of passed detectors** is trivial on `p₁ ⊗ p₂` when it is trivial through each of
the two. -/
theorem monodromy_cable_right (X Y₁ Y₂ : DetectorPassage d) (p₁ : Y₁.obj ⟶ Y₁.obj) (p₂ : Y₂.obj ⟶ Y₂.obj)
    (h₁ : (X.obj ◁ p₁) ≫ X.pass Y₁.obj ≫ Y₁.pass X.obj = X.obj ◁ p₁)
    (h₂ : (X.obj ◁ p₂) ≫ X.pass Y₂.obj ≫ Y₂.pass X.obj = X.obj ◁ p₂) :
    (X.obj ◁ (p₁ ⊗ₘ p₂)) ≫ X.pass (Y₁.obj ⊗ Y₂.obj) ≫ (cable Y₁ Y₂).pass X.obj = X.obj ◁ (p₁ ⊗ₘ p₂) := by
  change (X.obj ◁ (p₁ ⊗ₘ p₂)) ≫ X.pass (Y₁.obj ⊗ Y₂.obj) ≫ cablePass Y₁ Y₂ X.obj = _
  rw [X.tensor]
  unfold cablePass
  have ex : ((X.obj ⊗ Y₁.obj) ◁ p₂) ≫ (X.pass Y₁.obj ▷ Y₂.obj) =
      (X.pass Y₁.obj ▷ Y₂.obj) ≫ ((Y₁.obj ⊗ X.obj) ◁ p₂) := whisker_exchange _ _
  have ex2 : ((Y₁.obj ⊗ X.obj) ◁ p₂) ≫ (Y₁.pass X.obj ▷ Y₂.obj) =
      (Y₁.pass X.obj ▷ Y₂.obj) ≫ ((X.obj ⊗ Y₁.obj) ◁ p₂) := whisker_exchange _ _
  calc _ = (α_ _ _ _).inv ≫ ((X.obj ◁ p₁) ▷ Y₂.obj) ≫ ((X.obj ⊗ Y₁.obj) ◁ p₂) ≫ (X.pass Y₁.obj ▷ Y₂.obj) ≫
        (α_ _ _ _).hom ≫ (Y₁.obj ◁ (X.pass Y₂.obj ≫ Y₂.pass X.obj)) ≫ (α_ _ _ _).inv ≫
        (Y₁.pass X.obj ▷ Y₂.obj) ≫ (α_ _ _ _).hom := by
        rw [MonoidalCategory.tensorHom_def]; monoidal
    _ = (α_ _ _ _).inv ≫ (((X.obj ◁ p₁) ≫ X.pass Y₁.obj) ▷ Y₂.obj) ≫ (α_ _ _ _).hom ≫
        (Y₁.obj ◁ ((X.obj ◁ p₂) ≫ X.pass Y₂.obj ≫ Y₂.pass X.obj)) ≫ (α_ _ _ _).inv ≫
        (Y₁.pass X.obj ▷ Y₂.obj) ≫ (α_ _ _ _).hom := by
        rw [reassoc_of% ex]; monoidal
    _ = (α_ _ _ _).inv ≫ (((X.obj ◁ p₁) ≫ X.pass Y₁.obj) ▷ Y₂.obj) ≫ ((Y₁.obj ⊗ X.obj) ◁ p₂) ≫
        (Y₁.pass X.obj ▷ Y₂.obj) ≫ (α_ _ _ _).hom := by rw [h₂]; monoidal
    _ = (α_ _ _ _).inv ≫ (((X.obj ◁ p₁) ≫ X.pass Y₁.obj ≫ Y₁.pass X.obj) ▷ Y₂.obj) ≫
        ((X.obj ⊗ Y₁.obj) ◁ p₂) ≫ (α_ _ _ _).hom := by rw [reassoc_of% ex2]; monoidal
    _ = _ := by rw [h₁, MonoidalCategory.tensorHom_def]; monoidal

end SymPlGH.Decision.Spaces.Pair.DetectorPassage

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- **The diagonal of the centre of the vacuum** on two host letters (Lemma 15.17): the cup of the vacuum
with the loop projection of the whole host on its first leg, `(Z ⊗ 1) w`. -/
def jDiag : 𝟙_ C ⟶ K.hostObj ⊗ K.hostObj :=
  (W.V.unit ≫ D.adjoint W.V.mul) ≫ (W.whole.loopProjH ▷ K.hostObj)

/-- The vacuum projection commutes with the loop projection of the whole host. -/
theorem vac_comm_loopProjH : W.V.e ≫ W.whole.loopProjH = W.whole.loopProjH ≫ W.V.e := by
  rw [W.e_proj_zero]
  exact (W.whole_loopProjH_comm (W.hostCut_proj 0)).symm

/-- The vacuum on both legs commutes with the loop projection on the first leg. -/
theorem vacPair_comm_loopProjH :
    (W.V.e ⊗ₘ W.V.e) ≫ (W.whole.loopProjH ▷ K.hostObj) = (W.whole.loopProjH ▷ K.hostObj) ≫ (W.V.e ⊗ₘ W.V.e) := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, W.vac_comm_loopProjH, Category.comp_id,
    Category.id_comp]

/-- The vacuum on both legs commutes with the loop projection on the second leg. -/
theorem vacPair_comm_loopProjH' :
    (W.V.e ⊗ₘ W.V.e) ≫ (K.hostObj ◁ W.whole.loopProjH) = (K.hostObj ◁ W.whole.loopProjH) ≫ (W.V.e ⊗ₘ W.V.e) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, W.vac_comm_loopProjH, Category.comp_id,
    Category.id_comp]

/-- **The cup of the vacuum is symmetric for the loop projection**: `w (Λ ⊗ 1) = w (1 ⊗ Λ)`. -/
theorem jDiag_symm : W.jDiag = (W.V.unit ≫ D.adjoint W.V.mul) ≫ (K.hostObj ◁ W.whole.loopProjH) := by
  unfold jDiag
  rw [W.vac_cup]
  simp only [Category.assoc]
  rw [W.vacPair_comm_loopProjH, W.vacPair_comm_loopProjH']
  have h := W.cup_loopProjH_symm
  simp only [Category.assoc] at h
  rw [reassoc_of% h]

/-- The diagonal has the vacuum on both legs. -/
theorem jDiag_vac : W.jDiag ≫ (W.V.e ⊗ₘ W.V.e) = W.jDiag := by
  unfold jDiag
  rw [W.vac_cup]
  simp only [Category.assoc]
  rw [← W.vacPair_comm_loopProjH, ← Category.assoc (W.V.e ⊗ₘ W.V.e), tensorHom_comp_tensorHom, W.V.e_idem]

/-- The vacuum pair has total grade zero. -/
theorem vacPair_totalZero : (W.V.e ⊗ₘ W.V.e) ≫ K.totalZero = W.V.e ⊗ₘ W.V.e := by
  rw [W.e_proj_zero]
  unfold CutStrands.totalZero
  rw [Preadditive.comp_sum, Finset.sum_eq_single 0]
  · have h := K.tensor_hostProj_comp 0 0
    rw [neg_zero, ite_eq_left rfl] at h
    rw [neg_zero, h]
  · intro g _ hg
    have h := K.tensor_hostProj_comp 0 g
    rw [neg_zero, ite_eq_right (Ne.symm hg)] at h
    exact h
  · intro h
    exact absurd (Finset.mem_univ 0) h

/-- **The diagonal lies in the range `J′`.** -/
theorem jDiag_range : W.jDiag ≫ W.jUncutRange = W.jDiag := by
  have hΛ : W.jDiag ≫ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) = W.jDiag := by
    rw [MonoidalCategory.tensorHom_def]
    conv_lhs => rw [jDiag]
    rw [Category.assoc, ← Category.assoc (W.whole.loopProjH ▷ K.hostObj), ← comp_whiskerRight,
      W.whole.loopProjH_idem, ← whisker_exchange, ← Category.assoc, ← W.jDiag_symm, jDiag, Category.assoc,
      ← comp_whiskerRight, W.whole.loopProjH_idem]
  unfold jUncutRange
  rw [← Category.assoc, hΛ]
  conv_lhs => rw [← W.jDiag_vac]
  rw [Category.assoc, W.vacPair_totalZero, W.jDiag_vac]

/-- The dagger of the inverse right unitor is the right unitor. -/
theorem adjoint_rightUnitor_inv_gen (X : C) : D.adjoint (ρ_ X).inv = (ρ_ X).hom := by
  rw [← D.adjoint_rightUnitor X, D.adjoint_adjoint]

/-- The counit contraction of the cup of the vacuum: `m^* (1 ⊗ η^*) = e`. -/
theorem vacCup_counit : D.adjoint W.V.mul ≫ (K.hostObj ◁ D.adjoint W.V.unit) = W.V.e ≫ (ρ_ K.hostObj).inv := by
  have h := congrArg D.adjoint W.V.mul_unit
  simp only [D.adjoint_comp, D.adjoint_whiskerLeft, adjoint_rightUnitor_inv_gen, W.V.e_adj, Category.assoc] at h
  rw [← h]
  simp

/-- **The counit contraction of the second letter of the diagonal is the unit**: `jDiag (1 ⊗ η^*) = η`. -/
theorem jDiag_counit : W.jDiag ≫ (K.hostObj ◁ D.adjoint W.V.unit) = W.V.unit ≫ (ρ_ K.hostObj).inv := by
  have hu : W.V.unit ≫ W.V.e ≫ W.whole.loopProjH = W.V.unit := by
    rw [W.vac_loopProjH, ← Category.assoc, W.V.unit_supp, W.V.unit_sepMorW]
  unfold jDiag
  rw [Category.assoc, ← whisker_exchange, Category.assoc, ← Category.assoc (D.adjoint W.V.mul), W.vacCup_counit,
    Category.assoc, ← rightUnitor_inv_naturality, reassoc_of% hu]

/-- **The unit of the comparison code from the diagonal** (Lemma 15.17): the counit contraction of the second letter
followed by the unit, scaled by `d_B⁻¹`, takes the diagonal to the unit, `jUnit = jDiag (d_B⁻¹ (1 ⊗ η^* η))`. -/
theorem jDiag_unit :
    W.jUnit = W.jDiag ≫ (((W.V.dB : ℂ))⁻¹ • (K.hostObj ◁ (D.adjoint W.V.unit ≫ W.V.unit))) := by
  have hp : ∀ p p' : 𝟙_ C ⟶ K.hostObj, (ρ_ (𝟙_ C)).inv ≫ (p ▷ 𝟙_ C) ≫ (K.hostObj ◁ p') = ptensor p p' := by
    intro p p'
    unfold ptensor
    rw [unitors_inv_equal, MonoidalCategory.tensorHom_def]
  rw [Linear.comp_smul, MonoidalCategory.whiskerLeft_comp, ← Category.assoc, W.jDiag_counit, Category.assoc,
    rightUnitor_inv_naturality_assoc, hp]
  unfold jUnit CutStrands.unitPair CutStrands.hostUnitPt
  rw [W.unit_eq]
  unfold ptensor
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  ring

/-- **The diagonal passes the host literally** in the passing slot of `hostCable3`. -/
theorem jDiag_unitFlip : (λ_ K.hostObj).inv ≫ (W.jDiag ▷ K.hostObj) ≫ Cr.hostCable3 =
    (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ W.jDiag) := by
  have hcup : (λ_ K.hostObj).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj) ≫ Cr.hostCable3 =
      (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ (W.V.unit ≫ D.adjoint W.V.mul)) := W.cup_unitFlip
  have h0 : ((W.whole.loopProjH ⊗ₘ 𝟙 K.hostObj) ▷ K.hostObj) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (K.hostObj ◁ (W.whole.loopProjH ⊗ₘ 𝟙 K.hostObj)) :=
    DetectorPassage.Flips.cable W.loopProjH_flips (DetectorPassage.Flips.id Cr.hostDetector K.hostObj)
  rw [tensorHom_id] at h0
  unfold jDiag
  rw [comp_whiskerRight, Category.assoc, h0]
  have e : (λ_ K.hostObj).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj) ≫ Cr.hostCable3 ≫
      (K.hostObj ◁ (W.whole.loopProjH ▷ K.hostObj)) = ((λ_ K.hostObj).inv ≫
        ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj) ≫ Cr.hostCable3) ≫
          (K.hostObj ◁ (W.whole.loopProjH ▷ K.hostObj)) := by simp only [Category.assoc]
  rw [e, hcup, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]

/-- **The product with the diagonal on the left is the insertion of the diagonal** between the two letters. -/
theorem jDiag_pairMulRaw : (λ_ (K.hostObj ⊗ K.hostObj)).inv ≫ (W.jDiag ▷ (K.hostObj ⊗ K.hostObj)) ≫
    Cr.pairMulRaw = RangeCentre.insertMul K.hostMul W.jDiag := by
  have hc : (λ_ (K.hostObj ⊗ K.hostObj)).inv ≫ (W.jDiag ▷ (K.hostObj ⊗ K.hostObj)) ≫
      (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).inv =
      ((λ_ K.hostObj).inv ▷ K.hostObj) ≫ ((W.jDiag ▷ K.hostObj) ▷ K.hostObj) := by
    monoidal
  unfold CutCrossingsCore.pairMulRaw RangeCentre.insertMul
  rw [reassoc_of% hc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, W.jDiag_unitFlip]

/-- The host product on the vacuum is a multiple of the product of the vacuum. -/
theorem vac_hostMul : (W.V.e ⊗ₘ W.V.e) ≫ K.hostMul = ((W.k : ℂ))⁻¹ • W.V.mul := by
  have hk : (W.k : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one W.k_mul
  rw [W.vac_mul_eq, smul_smul, inv_mul_cancel₀ hk, one_smul]

/-- Inserting the multiplication `c • m` gives `c * c` times inserting `m`. -/
theorem insertMul_smul (m : K.hostObj ⊗ K.hostObj ⟶ K.hostObj) (x : 𝟙_ C ⟶ K.hostObj ⊗ K.hostObj) (c : ℂ) :
    RangeCentre.insertMul (c • m) x = (c * c) • RangeCentre.insertMul m x := by
  unfold RangeCentre.insertMul
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul]

/-- The diagonal written with the centre projection of the vacuum. -/
theorem jDiag_eq_centre : W.jDiag =
    (W.V.unit ≫ D.adjoint W.V.mul) ≫ (sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj) := by
  unfold jDiag
  rw [← W.V.cup_whiskerRight, Category.assoc, ← comp_whiskerRight, W.vac_loopProjH, comp_whiskerRight,
    ← Category.assoc, W.V.cup_whiskerRight]

/-- The cup of the vacuum is symmetric for its centre projection. -/
alias cup_centre_symm := SymPlGH.Evaluation.Odd.Fine.CutVacuumCentre.vacCup_sepMorW_symm

/-- **The diagonal is idempotent for the product of the comparison code** (Lemma 15.17): `jDiag · jDiag = jDiag`; the
scales cancel, `d_B k² · k⁻² d_B⁻¹ = 1`. -/
theorem jDiag_mul_self : W.jDiag ≫ (λ_ (K.hostObj ⊗ K.hostObj)).inv ≫ (W.jDiag ▷ (K.hostObj ⊗ K.hostObj)) ≫
    W.jMul = W.jDiag := by
  have hk : (W.k : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one W.k_mul
  have hd : (W.V.dB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr W.V.dB_pos.ne'
  have hJ : W.jDiag ≫ (λ_ (K.hostObj ⊗ K.hostObj)).inv ≫ (W.jDiag ▷ (K.hostObj ⊗ K.hostObj)) ≫
      (W.jUncutRange ⊗ₘ W.jUncutRange) = W.jDiag ≫ (λ_ (K.hostObj ⊗ K.hostObj)).inv ≫
        (W.jDiag ▷ (K.hostObj ⊗ K.hostObj)) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, W.jDiag_range,
      MonoidalCategory.tensorHom_def', ← Category.assoc (λ_ _).inv, ← leftUnitor_inv_naturality,
      ← Category.assoc W.jDiag, ← Category.assoc W.jDiag, W.jDiag_range]
    simp only [Category.assoc, tensorHom_id]
  have hI : W.jDiag ≫ RangeCentre.insertMul K.hostMul W.jDiag =
      (((W.k : ℂ))⁻¹ * ((W.k : ℂ))⁻¹ * ((W.V.dB : ℂ))⁻¹) • W.jDiag := by
    have e1 : W.jDiag ≫ RangeCentre.insertMul K.hostMul W.jDiag =
        W.jDiag ≫ (W.V.e ⊗ₘ W.V.e) ≫ RangeCentre.insertMul K.hostMul (W.jDiag ≫ (W.V.e ⊗ₘ W.V.e)) := by
      rw [W.jDiag_vac, ← Category.assoc, W.jDiag_vac]
    rw [e1, RangeCentre.insertMul_proj, W.vac_hostMul, insertMul_smul, Linear.comp_smul, W.jDiag_eq_centre,
      W.V.diag_insertMul W.cup_centre_symm, smul_smul]
  unfold jMul
  rw [Linear.comp_smul, Linear.comp_smul, Linear.comp_smul, reassoc_of% hJ, reassoc_of% W.jDiag_pairMulRaw,
    ← Category.assoc, hI, Linear.smul_comp, W.jDiag_range, smul_smul]
  have hs : (W.V.dB : ℂ) * (W.k : ℂ) ^ 2 * (((W.k : ℂ))⁻¹ * ((W.k : ℂ))⁻¹ * ((W.V.dB : ℂ))⁻¹) = 1 := by
    field_simp
  rw [hs, one_smul]

/-- **The vacuum of the host has trivial monodromy with the host** (Lemma 15.16): the host passing the
vacuum and the vacuum passing back is the identity, `(1 ⊗ e) c c = 1 ⊗ e`. The vacuum of each strand has trivial
monodromy with its own strand, and the mixed monodromy is `τ τ^* = 1`. -/
theorem vac_monodromy : (K.hostObj ◁ W.V.e) ≫ Cr.hostCable ≫ Cr.hostCable = K.hostObj ◁ W.V.e := by
  have hs : ∀ p q : Bool, ((Cr.Xs p).obj ◁ (K.strand q).proj (K.strand q).vac) ≫ (Cr.Xs p).pass (Cr.Xs q).obj ≫
      (Cr.Xs q).pass (Cr.Xs p).obj = (Cr.Xs p).obj ◁ (K.strand q).proj (K.strand q).vac := by
    intro p q
    cases p <;> cases q
    · exact Cr.vacuumRight false
    · change _ ≫ Cr.pass false (K.strand true).A.obj ≫ Cr.pass true (K.strand false).A.obj = _
      have h : Cr.pass false (K.strand true).A.obj ≫ Cr.pass true (K.strand false).A.obj = 𝟙 _ := by
        rw [Cr.twistBack, ← Cr.twist]
        exact Cr.unitary' false (K.strand true).A.obj
      erw [h, Category.comp_id]
    · change _ ≫ Cr.pass true (K.strand false).A.obj ≫ Cr.pass false (K.strand true).A.obj = _
      have h : Cr.pass true (K.strand false).A.obj ≫ Cr.pass false (K.strand true).A.obj = 𝟙 _ := by
        rw [Cr.twistBack, Cr.twist]
        exact K.τ_unitary
      erw [h, Category.comp_id]
    · exact Cr.vacuumRight true
  have hp : ∀ p : Bool, ((Cr.Xs p).obj ◁ W.V.e) ≫ (Cr.Xs p).pass Cr.hostDetector.obj ≫
      Cr.hostDetector.pass (Cr.Xs p).obj = (Cr.Xs p).obj ◁ W.V.e := by
    intro p
    rw [W.e_eq]
    exact DetectorPassage.monodromy_cable_right (Cr.Xs p) (Cr.Xs true) (Cr.Xs false) _ _ (hs p true) (hs p false)
  exact DetectorPassage.monodromy_cable_left (Cr.Xs true) (Cr.Xs false) Cr.hostDetector W.V.e (hp true) (hp false)
    (W.vac_natural false)

/-- The host cable is natural for the vacuum projection. -/
theorem cable_natural_vac : (K.hostObj ◁ W.V.e) ≫ Cr.hostCable = Cr.hostCable ≫ (W.V.e ▷ K.hostObj) :=
  Cr.hostDetector_natural fun p => W.vac_natural p

/-- The host cable moves the loop projection across. -/
theorem cable_flips_loop :
    (W.whole.loopProjH ▷ K.hostObj) ≫ Cr.hostCable = Cr.hostCable ≫ (K.hostObj ◁ W.whole.loopProjH) :=
  W.loopProjH_flips

/-- **The loops equalize the two right actions of the vacuum** (Lemma 15.17, with the trivial monodromy of the
vacuum): a loop passing a vacuum element and then multiplied is the plain product, `(Λ ⊗ e) c m = (Λ ⊗ e) m`. -/
theorem loop_vac_crossed : (W.whole.loopProjH ⊗ₘ W.V.e) ≫ Cr.hostCable ≫ K.hostMul =
    (W.whole.loopProjH ⊗ₘ W.V.e) ≫ K.hostMul := by
  have h1 : (W.whole.loopProjH ⊗ₘ W.V.e) ≫ Cr.hostCable = Cr.hostCable ≫ (W.V.e ⊗ₘ W.whole.loopProjH) := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, W.cable_natural_vac, ← Category.assoc, W.cable_flips_loop,
      Category.assoc, ← MonoidalCategory.tensorHom_def']
  have h2 : (W.whole.loopProjH ⊗ₘ W.V.e) ≫ Cr.hostCable ≫ Cr.hostCable =
      (W.whole.loopProjH ⊗ₘ W.V.e) := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, W.vac_monodromy]
  rw [reassoc_of% h1, W.whole_crossed, ← reassoc_of% h1, reassoc_of% h2]

/-- Beside the vacuum projection, the adjoint host cable equals the host cable. -/
theorem cable_vac_adjoint : (W.V.e ▷ K.hostObj) ≫ D.adjoint Cr.hostCable =
    (W.V.e ▷ K.hostObj) ≫ Cr.hostCable := by
  have hu : Cr.hostCable ≫ D.adjoint Cr.hostCable = 𝟙 _ := Cr.hostCable_unitary'
  have hu' : D.adjoint Cr.hostCable ≫ Cr.hostCable = 𝟙 _ := Cr.hostCable_unitary
  -- adjoint of naturality: `c^* (H ◁ e) = (e ▷ H) c^*`
  have hna : D.adjoint Cr.hostCable ≫ (K.hostObj ◁ W.V.e) = (W.V.e ▷ K.hostObj) ≫ D.adjoint Cr.hostCable := by
    have h := congrArg D.adjoint W.cable_natural_vac
    simpa only [D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight, W.V.e_adj] using h
  -- monodromy: `c c (H ◁ e)`-form
  have hm : Cr.hostCable ≫ (W.V.e ▷ K.hostObj) ≫ Cr.hostCable = K.hostObj ◁ W.V.e := by
    rw [← reassoc_of% W.cable_natural_vac, W.vac_monodromy]
  calc (W.V.e ▷ K.hostObj) ≫ D.adjoint Cr.hostCable
      = (Cr.hostCable ≫ D.adjoint Cr.hostCable) ≫ (W.V.e ▷ K.hostObj) ≫ D.adjoint Cr.hostCable := by
        rw [hu, Category.id_comp]
    _ = Cr.hostCable ≫ D.adjoint Cr.hostCable ≫ D.adjoint Cr.hostCable ≫ (K.hostObj ◁ W.V.e) := by
        rw [Category.assoc, hna]
    _ = (W.V.e ▷ K.hostObj) ≫ Cr.hostCable := by
        conv_lhs => rw [← hm]
        rw [reassoc_of% hu', reassoc_of% hu]

/-- **The vacuum equalizes the loops through the inverse passage**: `(e ⊗ Λ) c^* m = (e ⊗ Λ) m`. -/
theorem vac_loop_crossed_adjoint : (W.V.e ⊗ₘ W.whole.loopProjH) ≫ D.adjoint Cr.hostCable ≫ K.hostMul =
    (W.V.e ⊗ₘ W.whole.loopProjH) ≫ K.hostMul := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, reassoc_of% W.cable_vac_adjoint, ← Category.assoc,
    ← MonoidalCategory.tensorHom_def', ← W.whole_crossed]

/-- **The diagonal is natural for both strands** (in the passed slot). -/
theorem jDiag_natural (p : Bool) : (Cr.Xs p).Natural W.jDiag := by
  have hmul : (Cr.Xs p).Natural W.V.mul := by
    rw [W.mul_eq]
    exact DetectorPassage.natural_smul _ (DetectorPassage.natural_comp
      (DetectorPassage.natural_tensorHom (W.vac_natural p) (W.vac_natural p))
      (DetectorPassage.natural_comp (Cr.strand_natural_hostMul p) (W.vac_natural p)))
  have hunit : (Cr.Xs p).Natural W.V.unit := by
    rw [W.unit_eq]
    exact DetectorPassage.natural_smul _ (Cr.strand_natural_hostUnit p)
  unfold jDiag
  exact DetectorPassage.natural_comp (DetectorPassage.natural_comp hunit (DetectorPassage.natural_adjoint hmul))
    (DetectorPassage.natural_whiskerRight (W.loopProjH_natural p) _)

/-- **The host passes the diagonal literally**: the passage of a host letter through the two legs of the diagonal. -/
theorem cable_jDiag : (K.hostObj ◁ W.jDiag) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
    (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable) ≫
      (α_ K.hostObj K.hostObj K.hostObj).inv = (ρ_ K.hostObj).hom ≫ (λ_ K.hostObj).inv ≫ (W.jDiag ▷ K.hostObj) := by
  have h : Cr.hostDetector.Natural W.jDiag := Cr.hostDetector_natural fun p => W.jDiag_natural p
  unfold DetectorPassage.Natural at h
  first | rw [Cr.hostDetector.tensor, Cr.hostDetector.unit] at h | (rw [Cr.hostDetector.tensor] at h; dsimp only at h; rw [Cr.hostDetector.unit] at h)
  simp only [Category.assoc] at h
  exact h

/-- The insertion of the diagonal after the second letter, followed by the product on the right. -/
abbrev jDiagRight : K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  (λ_ K.hostObj).inv ≫ (W.jDiag ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ K.hostMul)

/-- The diagonal is fixed by the vacuum projection on the left. -/
theorem jDiag_vacL : W.jDiag ≫ (W.V.e ▷ K.hostObj) = W.jDiag := by
  conv_rhs => rw [← W.jDiag_vac]
  conv_lhs => rw [← W.jDiag_vac]
  rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, W.V.e_idem, Category.comp_id]

/-- The diagonal is fixed by the vacuum projection on the right. -/
theorem jDiag_vacR : W.jDiag ≫ (K.hostObj ◁ W.V.e) = W.jDiag := by
  conv_rhs => rw [← W.jDiag_vac]
  conv_lhs => rw [← W.jDiag_vac]
  rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, W.V.e_idem, Category.comp_id]

/-- The right diagonal is fixed by the vacuum projection. -/
theorem jDiagRight_vac : W.jDiagRight ≫ (W.V.e ▷ K.hostObj) = W.jDiagRight := by
  unfold jDiagRight
  simp only [Category.assoc]
  rw [whisker_exchange, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, W.jDiag_vacL]

/-- A loop on the passing letter moves onto the second leg of the inserted diagonal, with the vacuum on the first
leg of the product. -/
theorem loop_jDiag_move (f : K.hostObj ⊗ K.hostObj ⟶ K.hostObj) :
    W.whole.loopProjH ≫ (λ_ K.hostObj).inv ≫ (W.jDiag ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ f) =
      (λ_ K.hostObj).inv ≫ (W.jDiag ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ ((W.V.e ⊗ₘ W.whole.loopProjH) ≫ f)) := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  conv_lhs => rw [← W.jDiag_vacR]
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.tensorHom_def, Category.assoc]

/-- **A loop passing the first leg of the diagonal** (the passage in the product with the diagonal on the right),
after the product with its second leg, is the insertion of the diagonal on its left. -/
theorem loop_jDiag_pass : W.whole.loopProjH ≫ (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ W.jDiag) ≫
      (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ K.hostMul) = W.whole.loopProjH ≫ W.jDiagRight := by
  have hu : Cr.hostCable ≫ D.adjoint Cr.hostCable = 𝟙 _ := Cr.hostCable_unitary'
  have hF : (K.hostObj ◁ W.jDiag) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (Cr.hostCable ▷ K.hostObj) ≫
      (α_ K.hostObj K.hostObj K.hostObj).hom = (ρ_ K.hostObj).hom ≫ (λ_ K.hostObj).inv ≫ (W.jDiag ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ D.adjoint Cr.hostCable) := by
    rw [← reassoc_of% W.cable_jDiag]
    simp only [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, hu,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [reassoc_of% hF, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, W.loop_jDiag_move,
    W.vac_loop_crossed_adjoint, ← W.loop_jDiag_move]

/-- The product with the diagonal on the right: the second letter passes the first leg and multiplies the second,
then the first letter passes the first leg and multiplies it. -/
theorem pairMulRaw_jDiag : (ρ_ (K.hostObj ⊗ K.hostObj)).inv ≫ ((K.hostObj ⊗ K.hostObj) ◁ W.jDiag) ≫ Cr.pairMulRaw =
    (K.hostObj ◁ ((ρ_ K.hostObj).inv ≫ (K.hostObj ◁ W.jDiag) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
      (Cr.hostCable ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ K.hostMul))) ≫
      (α_ K.hostObj K.hostObj K.hostObj).inv ≫ ((Cr.hostCable ≫ K.hostMul) ▷ K.hostObj) := by
  have E2 : ((Cr.hostCable ▷ K.hostObj) ▷ K.hostObj) ≫ (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).hom ≫
      ((K.hostObj ⊗ K.hostObj) ◁ K.hostMul) = (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).hom ≫
        ((K.hostObj ⊗ K.hostObj) ◁ K.hostMul) ≫ (Cr.hostCable ▷ K.hostObj) := by
    rw [associator_naturality_left_assoc, ← whisker_exchange]
  unfold CutCrossingsCore.pairMulRaw CutCrossingsCore.hostCable3
  rw [MonoidalCategory.tensorHom_def']
  calc _ = (K.hostObj ◁ ((ρ_ K.hostObj).inv ≫ (K.hostObj ◁ W.jDiag) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (Cr.hostCable ▷ K.hostObj))) ≫ (α_ K.hostObj (K.hostObj ⊗ K.hostObj) K.hostObj).inv ≫
        ((α_ K.hostObj K.hostObj K.hostObj).inv ▷ K.hostObj) ≫ ((Cr.hostCable ▷ K.hostObj) ▷ K.hostObj) ≫
        (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).hom ≫ ((K.hostObj ⊗ K.hostObj) ◁ K.hostMul) ≫
        (K.hostMul ▷ K.hostObj) := by monoidal
    _ = (K.hostObj ◁ ((ρ_ K.hostObj).inv ≫ (K.hostObj ◁ W.jDiag) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        (Cr.hostCable ▷ K.hostObj))) ≫ (α_ K.hostObj (K.hostObj ⊗ K.hostObj) K.hostObj).inv ≫
        ((α_ K.hostObj K.hostObj K.hostObj).inv ▷ K.hostObj) ≫
        (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).hom ≫ ((K.hostObj ⊗ K.hostObj) ◁ K.hostMul) ≫
        (Cr.hostCable ▷ K.hostObj) ≫ (K.hostMul ▷ K.hostObj) := by rw [reassoc_of% E2]
    _ = _ := by monoidal

/-- The loops on the two letters move the vacuum of the inserted diagonal into the left product. -/
theorem loops_jDiagRight_move (f : K.hostObj ⊗ K.hostObj ⟶ K.hostObj) :
    (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ≫ (K.hostObj ◁ W.jDiagRight) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (f ▷ K.hostObj) =
      (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ≫ (K.hostObj ◁ W.jDiagRight) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (((W.whole.loopProjH ⊗ₘ W.V.e) ≫ f) ▷ K.hostObj) := by
  have hΛ : (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) =
      (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ≫ (W.whole.loopProjH ▷ K.hostObj) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, W.whole.loopProjH_idem, Category.comp_id]
  conv_lhs => rw [← W.jDiagRight_vac, hΛ]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, associator_inv_naturality_middle_assoc,
    ← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight, ← MonoidalCategory.tensorHom_def]

/-- **On the loops, the product with the diagonal on the right is the insertion of the diagonal.** -/
theorem loops_pairMulRaw_jDiag : (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ≫ (ρ_ (K.hostObj ⊗ K.hostObj)).inv ≫
    ((K.hostObj ⊗ K.hostObj) ◁ W.jDiag) ≫ Cr.pairMulRaw =
      (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ≫ RangeCentre.insertMul K.hostMul W.jDiag := by
  have hG : (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ≫ (K.hostObj ◁ ((ρ_ K.hostObj).inv ≫
      (K.hostObj ◁ W.jDiag) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (Cr.hostCable ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ K.hostMul))) =
      (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ≫ (K.hostObj ◁ W.jDiagRight) := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, W.loop_jDiag_pass]
  have hI : (K.hostObj ◁ W.jDiagRight) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (K.hostMul ▷ K.hostObj) =
      RangeCentre.insertMul K.hostMul W.jDiag := by
    unfold RangeCentre.insertMul
    rw [MonoidalCategory.tensorHom_def']
    monoidal
  rw [W.pairMulRaw_jDiag, reassoc_of% hG, W.loops_jDiagRight_move, W.loop_vac_crossed,
    ← W.loops_jDiagRight_move, hI]

/-- **The diagonal is central in the comparison code** (Lemma 15.17): the products with the diagonal on either side
agree, `L_q = R_q`. -/
theorem jDiag_central : (λ_ (K.hostObj ⊗ K.hostObj)).inv ≫ (W.jDiag ▷ (K.hostObj ⊗ K.hostObj)) ≫ W.jMul =
    (ρ_ (K.hostObj ⊗ K.hostObj)).inv ≫ ((K.hostObj ⊗ K.hostObj) ◁ W.jDiag) ≫ W.jMul := by
  have hL : (λ_ (K.hostObj ⊗ K.hostObj)).inv ≫ (W.jDiag ▷ (K.hostObj ⊗ K.hostObj)) ≫
      (W.jUncutRange ⊗ₘ W.jUncutRange) = W.jUncutRange ≫ (λ_ (K.hostObj ⊗ K.hostObj)).inv ≫
        (W.jDiag ▷ (K.hostObj ⊗ K.hostObj)) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, W.jDiag_range,
      MonoidalCategory.tensorHom_def', ← Category.assoc (λ_ _).inv, ← leftUnitor_inv_naturality, Category.assoc,
      tensorHom_id]
  have hR : (ρ_ (K.hostObj ⊗ K.hostObj)).inv ≫ ((K.hostObj ⊗ K.hostObj) ◁ W.jDiag) ≫
      (W.jUncutRange ⊗ₘ W.jUncutRange) = W.jUncutRange ≫ (ρ_ (K.hostObj ⊗ K.hostObj)).inv ≫
        ((K.hostObj ⊗ K.hostObj) ◁ W.jDiag) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, W.jDiag_range,
      MonoidalCategory.tensorHom_def, ← Category.assoc (ρ_ _).inv, ← rightUnitor_inv_naturality, Category.assoc,
      id_tensorHom]
  have hJ : W.jUncutRange = K.totalZero ≫ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) := by
    unfold jUncutRange
    exact W.loopPair_comm_totalZero
  unfold jMul
  rw [Linear.comp_smul, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul, reassoc_of% hL, reassoc_of% hR,
    reassoc_of% W.jDiag_pairMulRaw, hJ, Category.assoc, Category.assoc, reassoc_of% W.loops_pairMulRaw_jDiag]

end CutVacuumCentre


end SymPlGH.Evaluation.Odd.Fine
