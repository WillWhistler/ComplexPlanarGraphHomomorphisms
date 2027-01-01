module

public import SymPlGH.Decision.Compile.Bal.TowerChart
public import SymPlGH.Evaluation.Odd.Fine.BalFrobeniusFlat

@[expose] public section

attribute [local simp] Function.swap

/-!
# The charts of the realized words are monoidal

Lemma 43.3 (the merge first passes the inner reference and multiplies the two reference
factors, and is unitary on the balanced range), Theorem 43.9 (free images `J_W = η' ⊗ 1_W` in
merged coordinates).

The balanced class of a Kronecker product of two vectors is natural for maps of bimodules
(`mat_tensorHom_mul_Eadj`). In the charts of the realized ranges, one layer at a time, the tensorator on
balanced classes is carried to the tensorator of the layer below: for the realization of the ranges
(`rμ_chart`), of the envelope (`envelope_μ_chart`) and of a corner (`cornerFunctor_μ_Eadj`). Together the
charts of the realized ranges of a corner of the component of a detector ambient are monoidal
(`towerChart_μ`). The chart of a product word after the tensorator is the product of the balancing
projections at the joins after the Kronecker product of the charts of the two words (`bimChart_tensor`),
from the decomposition of the unitary part of the chart (`bimU_tensor`); the chart of the empty word is the
inverse comparison of the units (`bimChart_empty`).

The comparison of the units of the corner is the projection onto the realized unit range after the comparison
of the units of the realization, in the coordinates of the corner of the reference (`cornerFunctor_ε_mat`); on
these coordinates the projection of the link is absorbed by the chart of the unit range (`towerChart_ε_coordT`).
The realized actions of the unit projection on a range are left and right multiplication by the projection of
the link (`map_lact_f`, `map_ract_f`), so the chart of the compression of a whole object of the component has
for Gram the product of the two multiplications (`towerChart_cmp_gram`).

On the words `L^n` in one range `L` of the corner, with the realized identification `w^{⊗n}` (`towerWordInner`),
any encoders of the base realization that are monoidal on balanced classes and read the unit of the reference
at the unit give encoders of the words in `L` that are monoidal in the charts of the words
(`towerWordEnc_succ_succ`, `towerWordChartEnc_succ_succ`) and read the unit of the corner at the empty word
(`towerWordEnc_zero`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Matrix Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.MatrixEnvelope
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open scoped Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

section Balanced

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The balanced class is natural**: the balanced product of two maps carries the balanced class of a
Kronecker product to the balanced class of the Kronecker product of the maps. -/
theorem mat_tensorHom_mul_Eadj {M M' N N' : BimCat F} (f : M ⟶ M') (g : N ⟶ N') :
    mat (f ⊗ₘ g) ⬝ (bc M N).Eᴴ = (bc M' N').Eᴴ ⬝ (mat f ⊗ₖ mat g) := by
  change (bc M' N').Eᴴ * (mat f ⊗ₖ mat g) * (bc M N).E * (bc M N).Eᴴ = _
  rw [Matrix.mul_assoc _ (bc M N).E, (bc M N).range, Matrix.mul_assoc,
    ← RefBimodule.balancing_tensor_comm F.toSeparability f g, ← Matrix.mul_assoc,
    (bc M' N').adj_balancing]

end Balanced

section Steps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- The projections of two ranges followed by the compressed tensorator are the tensorator followed by
the projection of the product range. -/
theorem adj_rι_tensor_rμ (P Q : TargetRanges d) :
    (adj (G.rι P) ⊗ₘ adj (G.rι Q)) ≫ (G.rμ P Q).hom = (G.μ _ _).hom ≫ adj (G.rι (P ⊗ Q)) := by
  change (adj (G.rι P) ⊗ₘ adj (G.rι Q)) ≫ (G.rι P ⊗ₘ G.rι Q) ≫ (G.μ _ _).hom ≫ adj (G.rι (P ⊗ Q)) = _
  rw [tensorHom_comp_tensorHom_assoc, G.rι_range, G.rι_range]
  have h : (G.rq P ⊗ₘ G.rq Q) ≫ (G.μ _ _).hom = (G.μ _ _).hom ≫ G.rq (P ⊗ Q) := by
    rw [G.rq_tensor, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, h, Category.assoc, G.rq_rιadj]

/-- Four matrices regrouped around two rewrites. -/
theorem mul_chain_four {a b c e f g t : Type*} [Fintype b] [Fintype c] [Fintype e] [Fintype f] [Fintype g]
    {X1 : Matrix a b ℂ} {X2 : Matrix b c ℂ} {X3 : Matrix c g ℂ} {T : Matrix g t ℂ} {Z : Matrix b e ℂ}
    {Y1 : Matrix a f ℂ} {Y2 : Matrix f e ℂ} {Y3 : Matrix e g ℂ}
    (h1 : X2 ⬝ X3 = Z ⬝ Y3) (h2 : X1 ⬝ Z = Y1 ⬝ Y2) : X1 ⬝ X2 ⬝ (X3 ⬝ T) = Y1 ⬝ (Y2 ⬝ Y3 ⬝ T) := by
  calc X1 ⬝ X2 ⬝ (X3 ⬝ T) = X1 ⬝ (X2 ⬝ X3) ⬝ T := by simp only [Matrix.mul_assoc]
    _ = X1 ⬝ Z ⬝ Y3 ⬝ T := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h2]; simp only [Matrix.mul_assoc]

/-- **The tensor step of the ranges**: in charts through the projections onto two realized ranges, the
compressed tensorator on balanced classes is the tensorator followed by the projection onto the product
range. -/
theorem rμ_chart {α β : Type*} [Fintype α] [Fintype β] (P Q : TargetRanges d)
    (κP : Matrix (G.obj P.obj.X).bim.ι α ℂ) (κQ : Matrix (G.obj Q.obj.X).bim.ι β ℂ) :
    mat (G.rμ P Q).hom ⬝ (bc (G.robj P) (G.robj Q)).Eᴴ ⬝
        ((mat (adj (G.rι P)) ⬝ κP) ⊗ₖ (mat (adj (G.rι Q)) ⬝ κQ)) =
      mat (adj (G.rι (P ⊗ Q))) ⬝ (mat (G.μ P.obj.X Q.obj.X).hom ⬝
        (bc (G.obj P.obj.X) (G.obj Q.obj.X)).Eᴴ ⬝ (κP ⊗ₖ κQ)) := by
  have h := congrArg mat (adj_rι_tensor_rμ G P Q)
  rw [mat_comp, mat_comp] at h
  rw [mul_kronecker_mul]
  exact mul_chain_four (mat_tensorHom_mul_Eadj (adj (G.rι P)) (adj (G.rι Q))).symm h

/-- Three matrices regrouped around two rewrites. -/
theorem mul_chain_three {a b c e f g : Type*} [Fintype b] [Fintype c] [Fintype e] [Fintype f]
    {X1 : Matrix a b ℂ} {X2 : Matrix b c ℂ} {X3 : Matrix c g ℂ} {Z : Matrix b e ℂ}
    {Y1 : Matrix a f ℂ} {Y2 : Matrix f e ℂ} {Y3 : Matrix e g ℂ}
    (h1 : X2 ⬝ X3 = Z ⬝ Y3) (h2 : X1 ⬝ Z = Y1 ⬝ Y2) : X1 ⬝ X2 ⬝ X3 = Y1 ⬝ (Y2 ⬝ Y3) := by
  calc X1 ⬝ X2 ⬝ X3 = X1 ⬝ (X2 ⬝ X3) := Matrix.mul_assoc _ _ _
    _ = X1 ⬝ Z ⬝ Y3 := by rw [h1, Matrix.mul_assoc]
    _ = _ := by rw [h2, Matrix.mul_assoc]

/-- **The tensor step of the envelope**: on the summands, the tensorator of the realization of the envelope
on balanced classes is the inclusion of the product summand after the tensorator of the realization. -/
theorem envelope_μ_chart (X Y : Mat_ C) (i : X.ι) (j : Y.ι) :
    mat (G.envelope.μ X Y).hom ⬝ (bc (G.envelope.obj X) (G.envelope.obj Y)).Eᴴ ⬝
        (mat (inclOf (G.summ X) i) ⊗ₖ mat (inclOf (G.summ Y) j)) =
      mat (inclOf (G.summ (X ⊗ Y)) (i, j)) ⬝ (mat (G.μ (X.X i) (Y.X j)).hom ⬝
        (bc (G.obj (X.X i)) (G.obj (Y.X j))).Eᴴ) := by
  have h := congrArg mat (G.tensor_incl_envμ_hom X Y i j)
  rw [mat_comp, mat_comp] at h
  exact mul_chain_three (mat_tensorHom_mul_Eadj (inclOf (G.summ X) i) (inclOf (G.summ Y) j)).symm h

/-- The realization of a product of maps after the tensorator is the tensorator after the product of the
realizations. -/
theorem map_tensor_mul_μ {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    mat (G.map (f ⊗ₘ g)) ⬝ mat (G.μ X X').hom = mat (G.μ Y Y').hom ⬝ mat (G.map f ⊗ₘ G.map g) := by
  rw [G.map_tensor, ← mat_comp, ← mat_comp, Iso.hom_inv_id_assoc]

end Steps

/-- A change of chosen coordinates of one range absorbed by the coordinates of the other. -/
theorem mul_recast_step {a b p c : Type*} [Fintype b] [Fintype p] [Fintype c] (R : Matrix a b ℂ)
    (Eh : Matrix b p ℂ) (E' : Matrix p c ℂ) (Pi : Matrix p p ℂ) (h1 : E' ⬝ E'ᴴ = Pi) (h2 : Eh ⬝ Pi = Eh) :
    R ⬝ (Eh ⬝ E') ⬝ E'ᴴ = R ⬝ Eh := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, h2]

section CornerStep

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData A V} {hp : V * Vᴴ ∈ A} {F : RefFrobenius A}
  (G : BimFunctor d F) {o : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d o)]
  (Fo : RefFrobenius (cornerAlg hV)) (hl : CornerLink G o hp)

/-- **The tensor step of the corner**: on balanced classes the tensorator of the corner is the compressed
tensorator of the realized ranges. -/
theorem cornerFunctor_μ_Eadj (Y Z : Corner d o) :
    mat ((cornerFunctor Fo hl).μ Y Z).hom ⬝
        (bc ((cornerFunctor Fo hl).obj Y) ((cornerFunctor Fo hl).obj Z)).Eᴴ =
      mat (G.rμ Y.obj Z.obj).hom ⬝ (bc (G.robj Y.obj) (G.robj Z.obj)).Eᴴ := by
  have h2 : (bc (G.robj Y.obj) (G.robj Z.obj)).Eᴴ ⬝
      (recastObj Fo (G.robj Y.obj) (csupp (hV := hV) hl Y)).bim.balancing
        (recastObj Fo (G.robj Z.obj) (csupp (hV := hV) hl Z)).bim Fo.toSeparability =
      (bc (G.robj Y.obj) (G.robj Z.obj)).Eᴴ := by
    rw [← bal_eq (Fo := Fo) (csupp (hV := hV) hl Y) (csupp (hV := hV) hl Z)]
    exact (bc (G.robj Y.obj) (G.robj Z.obj)).adj_balancing
  exact mul_recast_step _ _ _ _ (bc ((cornerFunctor Fo hl).obj Y) ((cornerFunctor Fo hl).obj Z)).range h2

omit [Fact (UnitProj d o)] in
/-- The left action of `o` on a range, in the base category. -/
theorem lact_f (Y : TargetRanges d) :
    (lact (unitK d o) Y).hom.f = (λ_ Y.obj.X).inv ≫ (o ⊗ₘ Y.obj.p) ≫ (λ_ Y.obj.X).hom := by
  change (Y.obj.p ≫ (λ_ Y.obj.X).inv) ≫ (o ⊗ₘ Y.obj.p) ≫ ((𝟙 _ ⊗ₘ Y.obj.p) ≫ (λ_ _).hom) = _
  symm
  rw [← Category.assoc (o ⊗ₘ Y.obj.p), tensorHom_comp_tensorHom, Category.comp_id, Y.obj.idem,
    leftUnitor_inv_naturality, Category.assoc, ← Category.assoc (_ ◁ _), ← MonoidalCategory.id_tensorHom,
    tensorHom_comp_tensorHom, Category.id_comp, Y.obj.idem]

omit [Fact (UnitProj d o)] in
/-- The right action of `o` on a range, in the base category. -/
theorem ract_f (Y : TargetRanges d) :
    (ract (unitK d o) Y).hom.f = (ρ_ Y.obj.X).inv ≫ (Y.obj.p ⊗ₘ o) ≫ (ρ_ Y.obj.X).hom := by
  change (Y.obj.p ≫ (ρ_ Y.obj.X).inv) ≫ (Y.obj.p ⊗ₘ o) ≫ ((Y.obj.p ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom) = _
  symm
  rw [← Category.assoc (Y.obj.p ⊗ₘ o), tensorHom_comp_tensorHom, Category.comp_id, Y.obj.idem,
    rightUnitor_inv_naturality, Category.assoc, ← Category.assoc (_ ▷ _), ← MonoidalCategory.tensorHom_id,
    tensorHom_comp_tensorHom, Category.id_comp, Y.obj.idem]

omit [Fact (UnitProj d o)] in
include hl in
/-- **The realized left action of `o` is left multiplication by the projection of the link.** -/
theorem map_lact_f (Y : TargetRanges d) :
    G.map (lact (unitK d o) Y).hom.f = CornerBim.leftP (G.obj Y.obj.X) hp hV ≫ G.rq Y := by
  have hlam := CornerBim.leftUnitor_P (hV := hV) (G.obj Y.obj.X) _ hl.link
  have e1 : G.map (λ_ Y.obj.X).hom ≫ G.map (λ_ Y.obj.X).inv = 𝟙 _ := by
    rw [← G.map_comp, Iso.hom_inv_id, G.map_id]
  have e2 : ((λ_ (G.obj Y.obj.X)).inv ≫ (G.ε.hom ▷ G.obj Y.obj.X) ≫ (G.μ (𝟙_ C) Y.obj.X).hom) ≫
      G.map (λ_ Y.obj.X).hom = 𝟙 _ := by
    rw [G.map_leftUnitor]; simp
  have hinv : G.map (λ_ Y.obj.X).inv =
      (λ_ (G.obj Y.obj.X)).inv ≫ (G.ε.hom ▷ G.obj Y.obj.X) ≫ (G.μ (𝟙_ C) Y.obj.X).hom := by
    calc G.map (λ_ Y.obj.X).inv = (((λ_ (G.obj Y.obj.X)).inv ≫ (G.ε.hom ▷ G.obj Y.obj.X) ≫
          (G.μ (𝟙_ C) Y.obj.X).hom) ≫ G.map (λ_ Y.obj.X).hom) ≫ G.map (λ_ Y.obj.X).inv := by
          rw [e2, Category.id_comp]
      _ = _ := by rw [Category.assoc, e1, Category.comp_id]
  have h3 : (G.ε.hom ▷ G.obj Y.obj.X) ≫ (G.map o ⊗ₘ G.map Y.obj.p) ≫ (G.ε.inv ▷ G.obj Y.obj.X) =
      ((G.ε.hom ≫ G.map o ≫ G.ε.inv) ⊗ₘ 𝟙 (G.obj Y.obj.X)) ≫ (𝟙 _ ⊗ₘ G.map Y.obj.p) := by
    simp only [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [lact_f, G.map_comp, G.map_comp, G.map_tensor, G.map_leftUnitor, hinv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (G.ε.hom ▷ G.obj Y.obj.X), ← Category.assoc (_ ≫ _), Category.assoc (G.ε.hom ▷ _), h3,
    Category.assoc, MonoidalCategory.id_tensorHom, MonoidalCategory.leftUnitor_naturality,
    ← Category.assoc (_ ⊗ₘ 𝟙 _), hlam]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

omit [Fact (UnitProj d o)] in
include hl in
/-- **The realized right action of `o` is right multiplication by the projection of the link.** -/
theorem map_ract_f (Y : TargetRanges d) :
    G.map (ract (unitK d o) Y).hom.f = CornerBim.rightP (G.obj Y.obj.X) hp hV ≫ G.rq Y := by
  have hrho := CornerBim.rightUnitor_P (hV := hV) (G.obj Y.obj.X) _ hl.link
  have e1 : G.map (ρ_ Y.obj.X).hom ≫ G.map (ρ_ Y.obj.X).inv = 𝟙 _ := by
    rw [← G.map_comp, Iso.hom_inv_id, G.map_id]
  have e2 : ((ρ_ (G.obj Y.obj.X)).inv ≫ (G.obj Y.obj.X ◁ G.ε.hom) ≫ (G.μ Y.obj.X (𝟙_ C)).hom) ≫
      G.map (ρ_ Y.obj.X).hom = 𝟙 _ := by
    rw [G.map_rightUnitor]; simp
  have hinv : G.map (ρ_ Y.obj.X).inv =
      (ρ_ (G.obj Y.obj.X)).inv ≫ (G.obj Y.obj.X ◁ G.ε.hom) ≫ (G.μ Y.obj.X (𝟙_ C)).hom := by
    calc G.map (ρ_ Y.obj.X).inv = (((ρ_ (G.obj Y.obj.X)).inv ≫ (G.obj Y.obj.X ◁ G.ε.hom) ≫
          (G.μ Y.obj.X (𝟙_ C)).hom) ≫ G.map (ρ_ Y.obj.X).hom) ≫ G.map (ρ_ Y.obj.X).inv := by
          rw [e2, Category.id_comp]
      _ = _ := by rw [Category.assoc, e1, Category.comp_id]
  have h3 : (G.obj Y.obj.X ◁ G.ε.hom) ≫ (G.map Y.obj.p ⊗ₘ G.map o) ≫ (G.obj Y.obj.X ◁ G.ε.inv) =
      (𝟙 (G.obj Y.obj.X) ⊗ₘ (G.ε.hom ≫ G.map o ≫ G.ε.inv)) ≫ (G.map Y.obj.p ⊗ₘ 𝟙 _) := by
    simp only [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [ract_f, G.map_comp, G.map_comp, G.map_tensor, G.map_rightUnitor, hinv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (G.obj Y.obj.X ◁ G.ε.hom), ← Category.assoc (_ ≫ _), Category.assoc (_ ◁ G.ε.hom), h3,
    Category.assoc, MonoidalCategory.tensorHom_id, MonoidalCategory.rightUnitor_naturality,
    ← Category.assoc (𝟙 _ ⊗ₘ _), hrho]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

omit [Fact (UnitProj d o)] in
include hl in
/-- **The realized compression to the corner** is left and right multiplication by the projection of the link
after the realized projection of the range. -/
theorem map_cproj_f (Y : TargetRanges d) :
    G.map (cproj o Y).hom.f = (CornerBim.leftP (G.obj Y.obj.X) hp hV ≫ G.rq Y) ≫
      (CornerBim.rightP (G.obj Y.obj.X) hp hV ≫ G.rq Y) := by
  change G.map ((lact (unitK d o) Y).hom.f ≫ (ract (unitK d o) Y).hom.f) = _
  rw [G.map_comp, map_lact_f G hl, map_ract_f G hl]

omit [Fact (UnitProj d o)] in
/-- Left multiplication by the projection commutes with maps of bimodules. -/
theorem leftP_mat_comm {M N : BimCat F} (f : M ⟶ N) :
    mat (CornerBim.leftP N hp hV) ⬝ mat f = mat f ⬝ mat (CornerBim.leftP M hp hV) :=
  (f.left_comm (Supported.pA hp)).symm

/-- **The unit step of the corner**: the comparison of the units of the corner is the projection onto the
realized unit range after the comparison of the units of the realization, in the coordinates of the
corner of the reference. -/
theorem cornerFunctor_ε_mat :
    mat ((cornerFunctor Fo hl).ε.hom) =
      (mat (G.rι (unitObj (Fact.out : UnitProj d o))))ᴴ ⬝ mat G.ε.hom ⬝ (coordT (F := F) Fo)ᴴ := by
  have hε : (mat G.ε.inv)ᴴ = mat G.ε.hom := by
    rw [← mat_adj, ← G.ε_unitary, BimWordRealization.adj_adj]
  change (coordT Fo ⬝ (mat G.ε.inv ⬝ mat (G.rι (unitObj (Fact.out : UnitProj d o)))))ᴴ = _
  rw [conjTranspose_mul, conjTranspose_mul, hε]
  rfl

/-- **The corner coordinates of the unit of the reference are the unit of the corner.** -/
theorem coordT_mul_refOne : coordT (F := F) Fo ⬝ refOne F = refOne Fo := by
  have h1 : cornerLin hV (1 : A) = 1 := Subtype.ext (map_one (cornerHom hV))
  have hexp : ∑ i, F.τ (F.b i) • cornerLin hV (F.b i) = 1 := by
    have e := F.expand 1
    simp only [mul_one] at e
    rw [← h1, ← e, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul (cornerLin hV) _ _).symm
  ext j u
  simp only [Matrix.mul_apply, coordT_apply, refOne, Matrix.of_apply]
  calc ∑ i, Fo.τ (Fo.b j * cornerLin hV (F.b i)) * F.τ (F.b i) =
        Fo.τ (Fo.b j * ∑ i, F.τ (F.b i) • cornerLin hV (F.b i)) := by
        rw [Finset.mul_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
    _ = Fo.τ (Fo.b j) := by rw [hexp, mul_one]

end CornerStep

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) (z : C)

/-- **The unitary part of the chart of a word**: the identification of the realized word with the realized
relabelled word, the composite tensorator and the identification of the balanced words. -/
def bimU (X : Word (Bool ⊕ κ)) : G.obj (real (gl R D) X) ⟶ (bimP G R D z X).bo :=
  eqToHom (congrArg G.obj (bimQ_eq G R D z X).symm) ≫ (bimTau G R D z X).hom ≫
    eqToHom (congrArg BalObj.bo (bimP_eq G R D z X).symm)

/-- The bimodule chart of a word is the balancing isometry of its realized object times the matrix
    of the comparison unitary. -/
theorem bimChart_eq_bQ (X : Word (Bool ⊕ κ)) :
    bimChart G R D z X = BalObj.bQ (bimP G R D z X) ⬝ mat (bimU G R D z X) := by
  unfold bimChart bimU
  simp only [mat_comp, Matrix.mul_assoc]

/-- The conjugation of a tensor product of maps by identifications of the factors. -/
theorem map_eqToHom_tensor_conj {A₁ A₁' B₁ B₁' : C} (hA : A₁ = A₁') (hB : B₁ = B₁') {P P' Q Q' : BimCat F}
    (hP : P = P') (hQ : Q = Q') (τA : G.obj A₁' ⟶ P) (τB : G.obj B₁' ⟶ Q) (h : A₁ ⊗ B₁ = A₁' ⊗ B₁')
    (h' : P ⊗ Q = P' ⊗ Q') :
    G.map (eqToHom h) ≫ ((G.μ A₁' B₁').inv ≫ (τA ⊗ₘ τB)) ≫ eqToHom h' =
      (G.μ A₁ B₁).inv ≫ ((G.map (eqToHom hA) ≫ τA ≫ eqToHom hP) ⊗ₘ (G.map (eqToHom hB) ≫ τB ≫ eqToHom hQ)) := by
  subst hA hB hP hQ
  simp [G.map_id]

/-- **The unitary part of the chart of a product word** is the inverse tensorator followed by the product
of the unitary parts. -/
theorem bimU_tensor (X Y : Word (Bool ⊕ κ)) :
    bimU G R D z (.tensor X Y) =
      (G.μ (real (gl R D) X) (real (gl R D) Y)).inv ≫ (bimU G R D z X ⊗ₘ bimU G R D z Y) := by
  unfold bimU
  rw [← bimFunctor_map_eqToHom G (bimQ_eq G R D z (.tensor X Y)).symm,
    ← bimFunctor_map_eqToHom G (bimQ_eq G R D z X).symm, ← bimFunctor_map_eqToHom G (bimQ_eq G R D z Y).symm]
  exact map_eqToHom_tensor_conj G (bimQ_eq G R D z X).symm (bimQ_eq G R D z Y).symm
    (congrArg BalObj.bo (bimP_eq G R D z X).symm) (congrArg BalObj.bo (bimP_eq G R D z Y).symm)
    (bimTau G R D z X).hom (bimTau G R D z Y).hom _ _

/-- The matrix identity behind the chart of a product word. -/
theorem chart_tensor_step {i₁ i₂ m₁ m₂ b g w x₁ x₂ : Type*} [Fintype i₁] [Fintype i₂] [Fintype m₁]
    [Fintype m₂] [Fintype b] [Fintype g] [Fintype w] [Fintype x₁] [Fintype x₂] [DecidableEq m₁] [DecidableEq m₂]
    [DecidableEq g] (Q₁ : Matrix i₁ m₁ ℂ) (Q₂ : Matrix i₂ m₂ ℂ) (E : Matrix (m₁ × m₂) b ℂ) (T : Matrix b g ℂ)
    (Mi : Matrix g w ℂ) (M : Matrix w g ℂ) (EG : Matrix (x₁ × x₂) g ℂ) (U₁ : Matrix m₁ x₁ ℂ) (U₂ : Matrix m₂ x₂ ℂ)
    (hQ₁ : Q₁ᴴ ⬝ Q₁ = 1) (hQ₂ : Q₂ᴴ ⬝ Q₂ = 1) (hM : Mi ⬝ M = 1) (hT : T ⬝ EGᴴ = Eᴴ ⬝ (U₁ ⊗ₖ U₂)) :
    (Q₁ ⊗ₖ Q₂) ⬝ E ⬝ (T ⬝ Mi) ⬝ M ⬝ EGᴴ =
      ((Q₁ ⊗ₖ Q₂) ⬝ E) ⬝ ((Q₁ ⊗ₖ Q₂) ⬝ E)ᴴ ⬝ ((Q₁ ⬝ U₁) ⊗ₖ (Q₂ ⬝ U₂)) := by
  have hQ : (Q₁ ⊗ₖ Q₂)ᴴ ⬝ (Q₁ ⊗ₖ Q₂) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hQ₁, hQ₂, one_kronecker_one]
  calc (Q₁ ⊗ₖ Q₂) ⬝ E ⬝ (T ⬝ Mi) ⬝ M ⬝ EGᴴ = (Q₁ ⊗ₖ Q₂) ⬝ E ⬝ (T ⬝ (Mi ⬝ M) ⬝ EGᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (Q₁ ⊗ₖ Q₂) ⬝ E ⬝ (Eᴴ ⬝ (U₁ ⊗ₖ U₂)) := by rw [hM, Matrix.mul_one, hT]
    _ = (Q₁ ⊗ₖ Q₂) ⬝ E ⬝ (Eᴴ ⬝ (((Q₁ ⊗ₖ Q₂)ᴴ ⬝ (Q₁ ⊗ₖ Q₂)) ⬝ (U₁ ⊗ₖ U₂))) := by rw [hQ, Matrix.one_mul]
    _ = _ := by rw [conjTranspose_mul, mul_kronecker_mul]; simp only [Matrix.mul_assoc]

/-- The flat coordinates of a product word are the Kronecker product of the flat coordinates after the
chosen coordinates of the balanced product. -/
theorem bQ_bimP_tensor (X Y : Word (Bool ⊕ κ)) :
    BalObj.bQ (bimP G R D z (.tensor X Y)) =
      (BalObj.bQ (bimP G R D z X) ⊗ₖ BalObj.bQ (bimP G R D z Y)) ⬝ (bc (bimP G R D z X).bo (bimP G R D z Y).bo).E :=
  rfl

/-- **The chart of a product word** (Lemma 43.3): the chart of `X Y` after the tensorator, on balanced
classes, is the product of the balancing projections at the joins after the Kronecker product of the charts
of `X` and `Y`. -/
theorem bimChart_tensor (X Y : Word (Bool ⊕ κ)) :
    bimChart G R D z (.tensor X Y) ⬝ mat (G.μ (real (gl R D) X) (real (gl R D) Y)).hom ⬝
        (bc (G.obj (real (gl R D) X)) (G.obj (real (gl R D) Y))).Eᴴ =
      BalObj.bP (bimA G R D z) (bimP G R D z (.tensor X Y)).word ⬝ (bimChart G R D z X ⊗ₖ bimChart G R D z Y) := by
  have hU : mat (bimU G R D z (.tensor X Y)) =
      mat (bimU G R D z X ⊗ₘ bimU G R D z Y) ⬝ mat (G.μ (real (gl R D) X) (real (gl R D) Y)).inv := by
    rw [bimU_tensor, mat_comp]
  have hM : mat (G.μ (real (gl R D) X) (real (gl R D) Y)).inv ⬝
      mat (G.μ (real (gl R D) X) (real (gl R D) Y)).hom = 1 := by
    rw [← mat_comp, Iso.hom_inv_id, mat_id]
  rw [bimChart_eq_bQ, bimChart_eq_bQ, bimChart_eq_bQ, hU, ← BalObj.bQ_range, bQ_bimP_tensor]
  exact chart_tensor_step (BalObj.bQ (bimP G R D z X)) (BalObj.bQ (bimP G R D z Y))
    (bc (bimP G R D z X).bo (bimP G R D z Y).bo).E (mat (bimU G R D z X ⊗ₘ bimU G R D z Y))
    (mat (G.μ (real (gl R D) X) (real (gl R D) Y)).inv) (mat (G.μ (real (gl R D) X) (real (gl R D) Y)).hom)
    (bc (G.obj (real (gl R D) X)) (G.obj (real (gl R D) Y))).E (mat (bimU G R D z X)) (mat (bimU G R D z Y))
    (BalObj.bQ_iso _) (BalObj.bQ_iso _) hM (mat_tensorHom_mul_Eadj (bimU G R D z X) (bimU G R D z Y))

/-- The unitary part of the chart of the empty word is the inverse comparison of the units. -/
theorem bimU_empty : bimU G R D z .empty = G.ε.inv := by
  change eqToHom (rfl : G.obj (𝟙_ C) = G.obj (𝟙_ C)) ≫ G.ε.inv ≫ eqToHom (rfl : 𝟙_ (BimCat F) = 𝟙_ (BimCat F)) =
    G.ε.inv
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **The chart of the empty word is the inverse comparison of the units.** -/
theorem bimChart_empty : bimChart G R D z .empty = mat G.ε.inv := by
  rw [bimChart_eq_bQ, bimU_empty]
  exact Matrix.one_mul _

end Words

section Tower

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)} {F : RefFrobenius A}
  (G : BimFunctor d F) {Z : DetectorPassage (Envelope.monoidalDagger d)}
  {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger Z)} {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData A V} {hp : V * Vᴴ ∈ A} (Fo : RefFrobenius (cornerAlg hV))
  (hl : CornerLink (towerR G Z Xs gens) o hp)

/-- Four matrices, right-nested, regrouped. -/
theorem mul_four_right {a b c e f g : Type*} [Fintype b] [Fintype c] [Fintype e] [Fintype f]
    (M1 : Matrix a b ℂ) (M2 : Matrix b c ℂ) (M3 : Matrix c e ℂ) (M4 : Matrix e f ℂ) (Y : Matrix f g ℂ) :
    M1 ⬝ (M2 ⬝ (M3 ⬝ (M4 ⬝ Y))) = M1 ⬝ (M2 ⬝ (M3 ⬝ M4)) ⬝ Y := by
  simp only [Matrix.mul_assoc]

/-- **The charts of the corner are monoidal** (Theorem 43.9 and Section 43): on balanced classes, the
tensorator of the realized ranges of the corner, read in the charts of two ranges, is the chart of their
product at the product of the summands after the tensorator of the base realization. -/
theorem towerChart_μ (P Q : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o)))
    (i : (towerSum Xs gens o P).ι) (j : (towerSum Xs gens o Q).ι) :
    mat ((cornerFunctor Fo hl).ranges.μ P Q).hom ⬝
        (bc ((cornerFunctor Fo hl).ranges.obj P) ((cornerFunctor Fo hl).ranges.obj Q)).Eᴴ ⬝
        (towerChart G Fo hl P i ⊗ₖ towerChart G Fo hl Q j) =
      towerChart G Fo hl (P ⊗ Q) (i, j) ⬝ (mat (G.μ ((towerSum Xs gens o P).X i) ((towerSum Xs gens o Q).X j)).hom ⬝
        (bc (G.obj ((towerSum Xs gens o P).X i)) (G.obj ((towerSum Xs gens o Q).X j))).Eᴴ) :=
  (rμ_chart (cornerFunctor Fo hl) P Q (tcChartT G (cornerUnder P) i) (tcChartT G (cornerUnder Q) j)).trans
    ((congrArg (mat (adj ((cornerFunctor Fo hl).rι (P ⊗ Q))) ⬝ ·)
      ((congrArg (· ⬝ (tcChartT G (cornerUnder P) i ⊗ₖ tcChartT G (cornerUnder Q) j))
        (cornerFunctor_μ_Eadj (towerR G Z Xs gens) Fo hl P.obj.X Q.obj.X)).trans
      ((rμ_chart (towerR G Z Xs gens) (cornerUnder P) (cornerUnder Q) (envChartT G (tcUnder (cornerUnder P)) i)
          (envChartT G (tcUnder (cornerUnder Q)) j)).trans
        (congrArg (mat (adj ((towerR G Z Xs gens).rι (cornerUnder P ⊗ cornerUnder Q))) ⬝ ·)
          ((rμ_chart G.envelope (tcUnder (cornerUnder P)) (tcUnder (cornerUnder Q))
              (mat (inclOf (G.summ (tcUnder (cornerUnder P)).obj.X) i))
              (mat (inclOf (G.summ (tcUnder (cornerUnder Q)).obj.X) j))).trans
            (congrArg (mat (adj (G.envelope.rι (tcUnder (cornerUnder P) ⊗ tcUnder (cornerUnder Q)))) ⬝ ·)
              (envelope_μ_chart G _ _ i j))))))).trans
      (mul_four_right _ _ _ _ _))

/-- A product of Kronecker products after a matrix. -/
theorem mul_kron_mul_eq {a b c b' c' e f : Type*} [Fintype b] [Fintype c] [Fintype b'] [Fintype c'] [Fintype e]
    [Fintype f]
    (M : Matrix a (e × f) ℂ) (A : Matrix e b ℂ) (B : Matrix f c ℂ) (A' : Matrix b b' ℂ) (B' : Matrix c c' ℂ) :
    M ⬝ ((A ⊗ₖ B) ⬝ (A' ⊗ₖ B')) = M ⬝ ((A ⬝ A') ⊗ₖ (B ⬝ B')) := by
  rw [mul_kronecker_mul]

/-- Three rewrites of a chain of matrices. -/
theorem inner_chain_step {a b c e f k₀ k₂ k₃ : Type*} [Fintype b] [Fintype c] [Fintype e] [Fintype f]
    [Fintype k₂] [Fintype k₃]
    {pw : Matrix a b ℂ} {tc : Matrix b c ℂ} {M0 : Matrix c k₀ ℂ} {Mμ : Matrix b e ℂ} {Eh : Matrix e k₂ ℂ}
    {K2 : Matrix k₂ k₀ ℂ} {Mμ' : Matrix a f ℂ} {T : Matrix f e ℂ} {Eh' : Matrix f k₃ ℂ} {K3 : Matrix k₃ k₂ ℂ}
    (h2 : Mμ ⬝ Eh ⬝ K2 = tc ⬝ M0) (h3 : pw ⬝ Mμ = Mμ' ⬝ T) (h4 : T ⬝ Eh = Eh' ⬝ K3) :
    pw ⬝ tc ⬝ M0 = Mμ' ⬝ Eh' ⬝ (K3 ⬝ K2) := by
  calc pw ⬝ tc ⬝ M0 = pw ⬝ (tc ⬝ M0) := Matrix.mul_assoc _ _ _
    _ = pw ⬝ (Mμ ⬝ Eh ⬝ K2) := by rw [h2]
    _ = (pw ⬝ Mμ) ⬝ Eh ⬝ K2 := by simp only [Matrix.mul_assoc]
    _ = Mμ' ⬝ (T ⬝ Eh) ⬝ K2 := by rw [h3]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h4]; simp only [Matrix.mul_assoc]

/-- Four matrices, with an idempotent conjugated by a unitary. -/
theorem absorb_link_step {a b c : Type*} [Fintype b] [Fintype c] [DecidableEq b] [DecidableEq c]
    (Q : Matrix a b ℂ) (P : Matrix b b ℂ) (Eh : Matrix b c ℂ) (Ei : Matrix c b ℂ) (Lp : Matrix c c ℂ)
    (hQ : Q ⬝ P = Q) (hE : Eh ⬝ Ei = 1) (hl : Ei ⬝ P ⬝ Eh = Lp) : Q ⬝ Eh ⬝ Lp = Q ⬝ Eh := by
  rw [← hl]
  calc Q ⬝ Eh ⬝ (Ei ⬝ P ⬝ Eh) = Q ⬝ (Eh ⬝ Ei) ⬝ P ⬝ Eh := by simp only [Matrix.mul_assoc]
    _ = Q ⬝ Eh := by rw [hE, Matrix.mul_one, hQ]

/-- A change of coordinates absorbed after an absorbed projection. -/
theorem unit_coord_chain {a b c e k : Type*} [Fintype b] [Fintype c] [Fintype e] [Fintype k]
    (A : Matrix a b ℂ) (Q : Matrix b c ℂ) (Eh : Matrix c e ℂ) (cT : Matrix k e ℂ) (Lp : Matrix e e ℂ)
    (hc : cTᴴ ⬝ cT = Lp) (ha : Q ⬝ Eh ⬝ Lp = Q ⬝ Eh) : A ⬝ (Q ⬝ Eh ⬝ cTᴴ) ⬝ cT = A ⬝ (Q ⬝ Eh) := by
  calc A ⬝ (Q ⬝ Eh ⬝ cTᴴ) ⬝ cT = A ⬝ (Q ⬝ Eh ⬝ (cTᴴ ⬝ cT)) := by simp only [Matrix.mul_assoc]
    _ = A ⬝ (Q ⬝ Eh ⬝ Lp) := by rw [hc]
    _ = A ⬝ (Q ⬝ Eh) := by rw [ha]

/-- Five matrices, right-nested, regrouped. -/
theorem mul_unit_assoc {a b c e f g : Type*} [Fintype b] [Fintype c] [Fintype e] [Fintype f]
    (A : Matrix a b ℂ) (Q : Matrix b c ℂ) (C₁ : Matrix c e ℂ) (D₁ : Matrix e f ℂ) (E₁ : Matrix f g ℂ) :
    A ⬝ (Q ⬝ (C₁ ⬝ (D₁ ⬝ E₁))) = A ⬝ (Q ⬝ (C₁ ⬝ D₁)) ⬝ E₁ := by
  simp only [Matrix.mul_assoc]

/-- **The comparison of the units of the realized ranges of the corner, on the coordinates of the corner**:
on the corner coordinates of an element of the reference, it is the chart of the unit range after the
comparison of the units of the base realization (the projection of the link is absorbed by the chart). -/
theorem towerChart_ε_coordT :
    mat ((cornerFunctor Fo hl).ranges.ε.hom) ⬝ coordT (F := F) Fo =
      towerChart G Fo hl (𝟙_ _) () ⬝ mat G.ε.hom := by
  have hQ : (mat ((towerR G Z Xs gens).rι (unitObj (Fact.out : UnitProj (tcDagger Xs gens) o))))ᴴ ⬝
      mat ((towerR G Z Xs gens).map o) =
      (mat ((towerR G Z Xs gens).rι (unitObj (Fact.out : UnitProj (tcDagger Xs gens) o))))ᴴ := by
    rw [← mat_adj, ← mat_comp]
    exact congrArg mat ((towerR G Z Xs gens).rq_rιadj (unitObj (Fact.out : UnitProj (tcDagger Xs gens) o)))
  have hE : mat ((towerR G Z Xs gens).ε.hom) ⬝ mat ((towerR G Z Xs gens).ε.inv) = 1 := by
    rw [← mat_comp, Iso.inv_hom_id, mat_id]
  have hl' : mat ((towerR G Z Xs gens).ε.inv) ⬝ mat ((towerR G Z Xs gens).map o) ⬝
      mat ((towerR G Z Xs gens).ε.hom) = F.leftMat (Supported.pA hp) := by
    rw [← hl.link, mat_comp, mat_comp, Matrix.mul_assoc]
  exact ((congrArg (· ⬝ coordT (F := F) Fo) (congrArg (mat (adj ((cornerFunctor Fo hl).rι (𝟙_ _))) ⬝ ·)
    (cornerFunctor_ε_mat (towerR G Z Xs gens) Fo hl))).trans
    (unit_coord_chain _ _ _ _ _ (coordT_adj_mul (Fo := Fo) (hp := hp)) (absorb_link_step _ _ _ _ _ hQ hE hl'))).trans
    (mul_unit_assoc _ _ _ _ _)

/-- A product of two isometries is an isometry. -/
theorem iso_two_step {a b c : Type*} [Fintype a] [Fintype b] [DecidableEq b] [DecidableEq c]
    {A : Matrix a b ℂ} {I : Matrix b c ℂ} (hA : Aᴴ ⬝ A = 1) (hI : Iᴴ ⬝ I = 1) : (A ⬝ I)ᴴ ⬝ (A ⬝ I) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul, hI]

/-- **The chart of a range of the envelope with the identity projection is an isometry.** -/
theorem envChartT_iso (B : TargetRanges (Envelope.monoidalDagger d)) (hB : B.obj.p = 𝟙 _) (i : B.obj.X.ι) :
    (envChartT G B i)ᴴ ⬝ envChartT G B i = 1 := by
  have hr : mat (G.envelope.rq B) = 1 := by
    rw [← mat_id]
    change mat (G.envelope.map B.obj.p) = _
    rw [hB]
    exact congrArg mat (G.envelope.map_id _)
  have hA : (mat (adj (G.envelope.rι B)))ᴴ ⬝ mat (adj (G.envelope.rι B)) = 1 := by
    have e : (mat (adj (G.envelope.rι B)))ᴴ ⬝ mat (adj (G.envelope.rι B)) =
        mat (adj (G.envelope.rι B) ≫ G.envelope.rι B) := by
      rw [mat_comp, mat_adj, conjTranspose_conjTranspose]
    rw [e, G.envelope.rι_range, hr]
  have hI : (mat (inclOf (G.summ B.obj.X) i))ᴴ ⬝ mat (inclOf (G.summ B.obj.X) i) = 1 := by
    rw [← mat_adj, ← mat_comp, inclOf_iso, mat_id]
  exact iso_two_step hA hI

/-- A matrix commuting past two factors. -/
theorem comm_two_step {a b c : Type*} [Fintype a] [Fintype b] [Fintype c] {P2 : Matrix a a ℂ} {P1 : Matrix b b ℂ}
    {P0 : Matrix c c ℂ} {A : Matrix a b ℂ} {B : Matrix b c ℂ} (hA : P2 ⬝ A = A ⬝ P1) (hB : P1 ⬝ B = B ⬝ P0) :
    P2 ⬝ (A ⬝ B) = (A ⬝ B) ⬝ P0 := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, Matrix.mul_assoc]

section OneLetter

variable (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
  (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) {iA : κ} (w : L ⟶ Rm iA)

/-- **The inner chart of the word `L^n`**: the realized identification `w^{⊗n}` after the chart of the
corner at the summand under `L^n`. -/
def towerWordInner (n : ℕ) :
    Matrix ((cornerFunctor Fo hl).ranges.obj (real (gl Rm D) (lwA (.inr iA) n))).bim.ι
      (G.obj (towerWordSum Xs gens o L idxL (.inr iA) n)).bim.ι ℂ :=
  mat ((cornerFunctor Fo hl).ranges.map (powMap (gl Rm D) (.inr iA) w n)) ⬝
    towerChart G Fo hl (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n))
      (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n))

/-- **The inner charts of the words in `L` are monoidal**: after the tensorator of the base realization on
balanced classes, the inner chart of `L^{n+2}` is the tensorator of the realized ranges of the corner on
balanced classes after the Kronecker product of the inner charts of `L` and `L^{n+1}`. -/
theorem towerWordInner_succ_succ (n : ℕ) :
    towerWordInner G Fo hl L idxL D w (n + 2) ⬝
        (mat (G.μ ((towerSum Xs gens o L).X idxL) (towerWordSum Xs gens o L idxL (.inr iA) (n + 1))).hom ⬝
          (bc (G.obj ((towerSum Xs gens o L).X idxL)) (G.obj (towerWordSum Xs gens o L idxL (.inr iA) (n + 1)))).Eᴴ) =
      mat ((cornerFunctor Fo hl).ranges.μ (Rm iA) (real (gl Rm D) (lwA (.inr iA) (n + 1)))).hom ⬝
        (bc ((cornerFunctor Fo hl).ranges.obj (Rm iA))
          ((cornerFunctor Fo hl).ranges.obj (real (gl Rm D) (lwA (.inr iA) (n + 1))))).Eᴴ ⬝
        (towerWordInner G Fo hl L idxL D w 1 ⊗ₖ towerWordInner G Fo hl L idxL D w (n + 1)) := by
  refine (inner_chain_step
    (towerChart_μ G Fo hl L (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) (n + 1))) idxL
      (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) (n + 1))))
    (map_tensor_mul_μ (cornerFunctor Fo hl).ranges w (powMap (gl Rm D) (.inr iA) w (n + 1)))
    (mat_tensorHom_mul_Eadj ((cornerFunctor Fo hl).ranges.map w)
      ((cornerFunctor Fo hl).ranges.map (powMap (gl Rm D) (.inr iA) w (n + 1))))).trans ?_
  exact mul_kron_mul_eq _ _ _ _ _

/-- A product of matrices reindexed in its columns. -/
theorem mul_submatrix_right {a b c e : Type*} [Fintype b] (M : Matrix a b ℂ) (N : Matrix b c ℂ) (f : e ≃ c) :
    (M ⬝ N).submatrix id f = M ⬝ N.submatrix id f := by
  ext i j
  simp [Matrix.mul_apply]

/-- The step of the encoders of a product. -/
theorem enc_succ_step {a b m₁ m₂ x₁ x₂ y₁ y₂ e : Type*} [Fintype b] [Fintype m₁] [Fintype m₂] [Fintype x₁]
    [Fintype x₂] {I : Matrix a b ℂ} {M0 : Matrix b (x₁ × x₂) ℂ} {P : Matrix x₁ y₁ ℂ} {Q : Matrix x₂ y₂ ℂ}
    {F : Matrix b e ℂ} {f : y₁ × y₂ ≃ e} {N : Matrix a (m₁ × m₂) ℂ} {A : Matrix m₁ x₁ ℂ} {B : Matrix m₂ x₂ ℂ}
    (h1 : M0 ⬝ (P ⊗ₖ Q) = F.submatrix id f) (h2 : I ⬝ M0 = N ⬝ (A ⊗ₖ B)) :
    (I ⬝ F).submatrix id f = N ⬝ ((A ⬝ P) ⊗ₖ (B ⬝ Q)) := by
  rw [mul_submatrix_right, ← h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, ← mul_kronecker_mul]

/-- **The encoders of the words in `L` are monoidal** for any encoders `enc` of the base realization whose
products, after the tensorator on balanced classes, are the encoders of the products: the inner chart of
`L^{n+2}` after the encoder of its summand is the tensorator of the realized ranges of the corner on balanced
classes after the Kronecker product of the encoders of `L` and `L^{n+1}`. -/
theorem towerWordEnc_succ_succ {β : C → Type} [∀ X, Fintype (β X)] [∀ X, DecidableEq (β X)]
    (enc : ∀ X : C, Matrix (G.obj X).bim.ι (β X) ℂ) (eβ : ∀ X Y : C, β (X ⊗ Y) ≃ β X × β Y)
    (henc : ∀ X Y : C, mat (G.μ X Y).hom ⬝ (bc (G.obj X) (G.obj Y)).Eᴴ ⬝ (enc X ⊗ₖ enc Y) =
      (enc (X ⊗ Y)).submatrix id (eβ X Y).symm) (n : ℕ) :
    (towerWordInner G Fo hl L idxL D w (n + 2) ⬝ enc (towerWordSum Xs gens o L idxL (.inr iA) (n + 2))).submatrix
        id (eβ ((towerSum Xs gens o L).X idxL) (towerWordSum Xs gens o L idxL (.inr iA) (n + 1))).symm =
      mat ((cornerFunctor Fo hl).ranges.μ (Rm iA) (real (gl Rm D) (lwA (.inr iA) (n + 1)))).hom ⬝
        (bc ((cornerFunctor Fo hl).ranges.obj (Rm iA))
          ((cornerFunctor Fo hl).ranges.obj (real (gl Rm D) (lwA (.inr iA) (n + 1))))).Eᴴ ⬝
        ((towerWordInner G Fo hl L idxL D w 1 ⬝ enc (towerWordSum Xs gens o L idxL (.inr iA) 1)) ⊗ₖ
          (towerWordInner G Fo hl L idxL D w (n + 1) ⬝ enc (towerWordSum Xs gens o L idxL (.inr iA) (n + 1)))) := by
  exact enc_succ_step (henc _ _) (towerWordInner_succ_succ G Fo hl L idxL D w n)

/-- The step of the encoder of the empty word. -/
theorem enc_zero_step {a a' b c e g u : Type*} [Fintype a'] [Fintype b] [Fintype c] [Fintype e] [Fintype g]
    {Pw : Matrix a a' ℂ} {Tc : Matrix a' b ℂ} {Tc₀ : Matrix a b ℂ} {En : Matrix b c ℂ} {f : u ≃ c}
    {Eh : Matrix b e ℂ} {r : Matrix e u ℂ} {Ge : Matrix a g ℂ} {cT : Matrix g e ℂ} {ro : Matrix g u ℂ}
    (hPT : Pw ⬝ Tc = Tc₀) (henc0 : Eh ⬝ r = En.submatrix id f) (hT : Ge ⬝ cT = Tc₀ ⬝ Eh) (hc : cT ⬝ r = ro) :
    (Pw ⬝ Tc ⬝ En).submatrix id f = Ge ⬝ ro := by
  rw [hPT, mul_submatrix_right, ← henc0, ← Matrix.mul_assoc, ← hT, Matrix.mul_assoc, hc]

/-- **The encoder of the empty word** (Theorem 43.9 and Lemma 43.3): for encoders of the base realization reading the
unit of the reference at the unit, the inner chart of the empty word after its encoder is the comparison of the
units of the realized ranges of the corner at the unit of the corner of the reference. -/
theorem towerWordEnc_zero {β : C → Type} [∀ X, Fintype (β X)] [∀ X, DecidableEq (β X)]
    (enc : ∀ X : C, Matrix (G.obj X).bim.ι (β X) ℂ) (e0 : Unit ≃ β (𝟙_ C))
    (henc0 : mat G.ε.hom ⬝ refOne F = (enc (𝟙_ C)).submatrix id e0) :
    (towerWordInner G Fo hl L idxL D w 0 ⬝ enc (towerWordSum Xs gens o L idxL (.inr iA) 0)).submatrix id e0 =
      mat ((cornerFunctor Fo hl).ranges.ε.hom) ⬝ refOne Fo := by
  have hPT : mat ((cornerFunctor Fo hl).ranges.map (powMap (gl Rm D) (.inr iA) w 0)) ⬝
      towerChart G Fo hl (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) 0))
        (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) 0)) = towerChart G Fo hl (𝟙_ _) () :=
    (congrArg (· ⬝ towerChart G Fo hl (𝟙_ _) ())
      ((congrArg mat ((cornerFunctor Fo hl).ranges.map_id (𝟙_ _))).trans (mat_id _))).trans (Matrix.one_mul _)
  exact enc_zero_step hPT henc0 (towerChart_ε_coordT G Fo hl) (coordT_mul_refOne Fo)

/-- The step of the charts of a product word after the encoders. -/
theorem chart_enc_step {a b c e x₁ x₂ y₁ y₂ k₁ k₂ : Type*} [Fintype b] [Fintype c]
    [Fintype x₁] [Fintype x₂] [Fintype k₁] [Fintype k₂]
    {Ch : Matrix a b ℂ} {I : Matrix b e ℂ} {f : y₁ × y₂ ≃ e} {Mμ : Matrix b c ℂ} {Eh : Matrix c (x₁ × x₂) ℂ}
    {P : Matrix x₁ y₁ ℂ} {Q : Matrix x₂ y₂ ℂ} {Pb : Matrix a (k₁ × k₂) ℂ} {C1 : Matrix k₁ x₁ ℂ} {C2 : Matrix k₂ x₂ ℂ}
    (hA : I.submatrix id f = Mμ ⬝ Eh ⬝ (P ⊗ₖ Q)) (hB : Ch ⬝ Mμ ⬝ Eh = Pb ⬝ (C1 ⊗ₖ C2)) :
    (Ch ⬝ I).submatrix id f = Pb ⬝ ((C1 ⬝ P) ⊗ₖ (C2 ⬝ Q)) := by
  rw [mul_submatrix_right, hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB, Matrix.mul_assoc, ← mul_kronecker_mul]

/-- **The encoders of the words in `L` in the charts of the realized words are balanced Kronecker products**
(Theorem 43.9, Lemma 43.3): in the charts of the words, the encoder of `L^{n+2}` is the product of the balancing
projections at the joins after the Kronecker product of the encoders of `L` and `L^{n+1}`. -/
theorem towerWordChartEnc_succ_succ {β : C → Type} [∀ X, Fintype (β X)] [∀ X, DecidableEq (β X)]
    (enc : ∀ X : C, Matrix (G.obj X).bim.ι (β X) ℂ) (eβ : ∀ X Y : C, β (X ⊗ Y) ≃ β X × β Y)
    (henc : ∀ X Y : C, mat (G.μ X Y).hom ⬝ (bc (G.obj X) (G.obj Y)).Eᴴ ⬝ (enc X ⊗ₖ enc Y) =
      (enc (X ⊗ Y)).submatrix id (eβ X Y).symm) (z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o)))
    (n : ℕ) :
    (bimChart (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) (n + 2)) ⬝
        (towerWordInner G Fo hl L idxL D w (n + 2) ⬝ enc (towerWordSum Xs gens o L idxL (.inr iA) (n + 2)))).submatrix
        id (eβ ((towerSum Xs gens o L).X idxL) (towerWordSum Xs gens o L idxL (.inr iA) (n + 1))).symm =
      BalObj.bP (bimA (cornerFunctor Fo hl).ranges Rm D z)
          (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) (n + 2))).word ⬝
        ((bimChart (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) 1) ⬝
            (towerWordInner G Fo hl L idxL D w 1 ⬝ enc (towerWordSum Xs gens o L idxL (.inr iA) 1))) ⊗ₖ
          (bimChart (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) (n + 1)) ⬝
            (towerWordInner G Fo hl L idxL D w (n + 1) ⬝ enc (towerWordSum Xs gens o L idxL (.inr iA) (n + 1))))) :=
  chart_enc_step (towerWordEnc_succ_succ G Fo hl L idxL D w enc eβ henc n)
    (bimChart_tensor (cornerFunctor Fo hl).ranges Rm D z (.letter (.inr iA)) (lwA (.inr iA) (n + 1)))

end OneLetter

end Tower


end SymPlGH.Decision.Compile.Bal
