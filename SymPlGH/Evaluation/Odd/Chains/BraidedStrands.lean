module

public import SymPlGH.Evaluation.Odd.Fine.CutHostCable
public import SymPlGH.Evaluation.Odd.Chains.MoritaRealize
public import SymPlGH.Evaluation.Odd.Structure.RangeFrobeniusSplit
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftBlockFacts

/-!
# The self-passage of a twisted host from two braided strands (Lemmas 15.16 and 15.17)

See Lemma 15.16 (the total-zero lifts of both chains, with their tensor products, units, duals, the
natural structural arrows and the induced crossings, generate a symmetric C*-tensor category: the hexagons hold by
cabling, the braid identity by the naturality at each other's passages) and Lemma 15.17 (`C_0 = B := D_0 ⊗_τ A_0`
is special with the product `μ` and the unit `ι`, and the passage of the host through itself is the cable of the
passages of its two factors).

In a monoidal dagger category, for two special dagger Frobenius algebras `A true`, `A false` and a twist
`τ : A_false A_true → A_true A_false` passing both:

* `twistAlgebra`: the twisted product `A_true ⊗_τ A_false`, a special dagger Frobenius algebra
  (`TwistPassage.laws`, Lemma 15.16);
* `StrandPassages A`: passages of the two algebras through every object, cabled over tensor products, trivial on
  the unit and unitary; `StrandPassages.X p`, the detector of the strand `p`;
* `BraidedStrands A τ`: the passed slot natural for the products and units of both algebras, for `τ` and for the
  passages of both strands (the braid relations), and the passing slot flipping the unit and passing the product
  of each strand and passing `τ` (Lemmas 17.15 and 15.16);
* `BraidedStrands.hostCable`: **the self-passage of the twisted host**, the cable of the two strands passing the
  host, the strand `false` passing first; it is natural for the product of the host on both slots
  (`hostCable_mulNatural`, `hostCable_throughMul`), passes the unit of the host on both slots
  (`hostCable_unitFlip`, `hostCable_throughUnit`) and satisfies the braid relation (`hostCable_braid`), so the
  braided opposite of the host is a special dagger Frobenius algebra (`hostOp`, Lemma 15.17).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Decision.Spaces.Pair.DetectorPassage (natural_comp natural_id natural_associator
  natural_associator_inv natural_leftUnitor_inv natural_tensorHom)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The twisted product of two special dagger Frobenius algebras** through a twist passing both
(Lemmas 15.16 and 15.17): the product `(m_R ⊗ m_L)(1 ⊗ τ ⊗ 1)` and the unit `η_R ⊗ η_L`. -/
abbrev twistAlgebra (AR AL : FrobeniusAlgebra d) {τ : AL.obj ⊗ AR.obj ⟶ AR.obj ⊗ AL.obj}
    (hτ : TwistPassage AR AL τ) : FrobeniusAlgebra d where
  obj := AR.obj ⊗ AL.obj
  mul := twistedMul AR AL τ
  unit := twistedUnit AR AL
  mul_assoc := hτ.laws.1
  unit_mul := hτ.laws.2.1
  mul_unit := hτ.laws.2.2.1
  special := hτ.laws.2.2.2.1
  frobenius := hτ.laws.2.2.2.2

/-- **The passages of a tensor product are natural for the twisted product** when the twist passes the carrier. -/
theorem _root_.SymPlGH.Evaluation.Odd.Structure.tensorLeft_mulNatural_twist {D : MonoidalDagger C}
    {AR AL : FrobeniusAlgebra D} {τ : AL.obj ⊗ AR.obj ⟶ AR.obj ⊗ AL.obj}
    (hτ : TwistPassage AR AL τ) {Z : C} {p : Passage D AR.obj Z} {q : Passage D AL.obj Z} (hp : p.MulNatural AR)
    (hq : q.MulNatural AL) (hτZ : Detectors.ObjNatural (q.tensorLeft p) (p.tensorLeft q) τ) :
    (p.tensorLeft q).MulNatural (twistAlgebra AR AL hτ) :=
  (Detectors.mulNatural_iff _ _).2 ((Detectors.objNatural_twist p q hτZ).comp
    (Detectors.ObjNatural.tensor ((Detectors.mulNatural_iff _ _).1 hp) ((Detectors.mulNatural_iff _ _).1 hq)))

/-- **The passages of a tensor product flip the unit of the twisted product.** -/
theorem _root_.SymPlGH.Evaluation.Odd.Structure.tensorLeft_unitFlip_twist {D : MonoidalDagger C}
    {AR AL : FrobeniusAlgebra D} {τ : AL.obj ⊗ AR.obj ⟶ AR.obj ⊗ AL.obj}
    (hτ : TwistPassage AR AL τ) {Z : C} {p : Passage D AR.obj Z} {q : Passage D AL.obj Z} (hp : p.UnitFlip AR)
    (hq : q.UnitFlip AL) : (p.tensorLeft q).UnitFlip (twistAlgebra AR AL hτ) :=
  (Detectors.unitFlip_iff _ _).2 ((Detectors.ObjNatural.leftUnitor_inv (Passage.ofUnit Z)).comp
    (Detectors.ObjNatural.tensor ((Detectors.unitFlip_iff _ _).1 hp) ((Detectors.unitFlip_iff _ _).1 hq)))

/-! ### The twist of two split algebras -/

section SplitTwist

private theorem smul_tensorHom_bs (r : ℂ) {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (r • f) ⊗ₘ g = r • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    MonoidalCategory.tensorHom_def]

private theorem tensorHom_smul_bs (r : ℂ) {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    f ⊗ₘ (r • g) = r • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
    MonoidalCategory.tensorHom_def]

variable {A B : FrobeniusAlgebra d} {XA XB : C} {ιA : XA ⟶ A.obj} {ιB : XB ⟶ B.obj}

/-- A map into a product of two ranges is determined by its composite with the two inclusions. -/
theorem splitTwist_cancel (isoA : ιA ≫ d.adjoint ιA = 𝟙 XA) (isoB : ιB ≫ d.adjoint ιB = 𝟙 XB) {Y : C}
    {f g : Y ⟶ XA ⊗ XB} (e : f ≫ (ιA ⊗ₘ ιB) = g ≫ (ιA ⊗ₘ ιB)) : f = g := by
  have i2 : (ιA ⊗ₘ ιB) ≫ (d.adjoint ιA ⊗ₘ d.adjoint ιB) = 𝟙 _ := by
    rw [tensorHom_comp_tensorHom, isoA, isoB, MonoidalCategory.id_tensorHom_id]
  calc f = f ≫ (ιA ⊗ₘ ιB) ≫ (d.adjoint ιA ⊗ₘ d.adjoint ιB) := by rw [i2, Category.comp_id]
    _ = (g ≫ (ιA ⊗ₘ ιB)) ≫ (d.adjoint ιA ⊗ₘ d.adjoint ιB) := by rw [← Category.assoc, e]
    _ = g := by rw [Category.assoc, i2, Category.comp_id]

/-- **The compression of a map passing the two projections intertwines the inclusions.** -/
theorem splitTwist_ι {PA : A.obj ⟶ A.obj} {PB : B.obj ⟶ B.obj} (isoA : ιA ≫ d.adjoint ιA = 𝟙 XA)
    (projA : d.adjoint ιA ≫ ιA = PA) (isoB : ιB ≫ d.adjoint ιB = 𝟙 XB) (projB : d.adjoint ιB ≫ ιB = PB)
    {σ : B.obj ⊗ A.obj ⟶ A.obj ⊗ B.obj} (hσ : σ ≫ (PA ⊗ₘ PB) = (PB ⊗ₘ PA) ≫ σ) :
    (ιB ⊗ₘ ιA) ≫ σ ≫ (d.adjoint ιA ⊗ₘ d.adjoint ιB) ≫ (ιA ⊗ₘ ιB) = (ιB ⊗ₘ ιA) ≫ σ := by
  rw [tensorHom_comp_tensorHom, projA, projB, hσ, ← Category.assoc, tensorHom_comp_tensorHom,
    RangeClosure.split_ι_P ιA isoA projA, RangeClosure.split_ι_P ιB isoB projB]

/-- The double passage of the compression, through the inclusions. -/
theorem splitTwist_braid_ι {σ : B.obj ⊗ A.obj ⟶ A.obj ⊗ B.obj} {σ' : XB ⊗ XA ⟶ XA ⊗ XB}
    (hσι : σ' ≫ (ιA ⊗ₘ ιB) = (ιB ⊗ₘ ιA) ≫ σ) :
    ((α_ XB XA XA).inv ≫ (σ' ▷ XA) ≫ (α_ XA XB XA).hom ≫ (XA ◁ σ') ≫ (α_ XA XA XB).inv) ≫
        ((ιA ⊗ₘ ιA) ⊗ₘ ιB) =
      (ιB ⊗ₘ (ιA ⊗ₘ ιA)) ≫ (α_ B.obj A.obj A.obj).inv ≫ (σ ▷ A.obj) ≫ (α_ A.obj B.obj A.obj).hom ≫
        (A.obj ◁ σ) ≫ (α_ A.obj A.obj B.obj).inv := by
  calc ((α_ XB XA XA).inv ≫ (σ' ▷ XA) ≫ (α_ XA XB XA).hom ≫ (XA ◁ σ') ≫ (α_ XA XA XB).inv) ≫
        ((ιA ⊗ₘ ιA) ⊗ₘ ιB)
      = (α_ XB XA XA).inv ≫ (σ' ▷ XA) ≫ (α_ XA XB XA).hom ≫ ((XA ◁ σ') ≫ (ιA ⊗ₘ (ιA ⊗ₘ ιB))) ≫
          (α_ A.obj A.obj B.obj).inv := by
        simp only [Category.assoc, associator_inv_naturality]
    _ = (α_ XB XA XA).inv ≫ (σ' ▷ XA) ≫ ((α_ XA XB XA).hom ≫ (ιA ⊗ₘ (ιB ⊗ₘ ιA))) ≫ (A.obj ◁ σ) ≫
          (α_ A.obj A.obj B.obj).inv := by
        rw [whiskerLeft_comp_tensorHom, hσι, ← tensorHom_comp_whiskerLeft]
        simp only [Category.assoc]
    _ = (α_ XB XA XA).inv ≫ ((σ' ▷ XA) ≫ ((ιA ⊗ₘ ιB) ⊗ₘ ιA)) ≫ (α_ A.obj B.obj A.obj).hom ≫
          (A.obj ◁ σ) ≫ (α_ A.obj A.obj B.obj).inv := by
        rw [← associator_naturality]
        simp only [Category.assoc]
    _ = ((α_ XB XA XA).inv ≫ ((ιB ⊗ₘ ιA) ⊗ₘ ιA)) ≫ (σ ▷ A.obj) ≫ (α_ A.obj B.obj A.obj).hom ≫
          (A.obj ◁ σ) ≫ (α_ A.obj A.obj B.obj).inv := by
        rw [whiskerRight_comp_tensorHom, hσι, ← tensorHom_comp_whiskerRight]
        simp only [Category.assoc]
    _ = _ := by
        rw [← associator_inv_naturality]
        simp only [Category.assoc]

/-- **The product of the range passes the compression** when the product of the algebra passes the map: the
passage of a detector through a product of two letters, restricted to the ranges. -/
theorem splitTwist_natR {PA : A.obj ⟶ A.obj} {cA : ℝ} (hA : RangeClosure A PA cA)
    (isoA : ιA ≫ d.adjoint ιA = 𝟙 XA) (projA : d.adjoint ιA ≫ ιA = PA) (isoB : ιB ≫ d.adjoint ιB = 𝟙 XB)
    {σ : B.obj ⊗ A.obj ⟶ A.obj ⊗ B.obj} {σ' : XB ⊗ XA ⟶ XA ⊗ XB}
    (hσι : σ' ≫ (ιA ⊗ₘ ιB) = (ιB ⊗ₘ ιA) ≫ σ)
    (hnat : (B.obj ◁ A.mul) ≫ σ = ((α_ B.obj A.obj A.obj).inv ≫ (σ ▷ A.obj) ≫ (α_ A.obj B.obj A.obj).hom ≫
      (A.obj ◁ σ) ≫ (α_ A.obj A.obj B.obj).inv) ≫ (A.mul ▷ B.obj)) :
    (XB ◁ RangeClosure.splitMul (A := A) (c := cA) ιA) ≫ σ' = ((α_ XB XA XA).inv ≫ (σ' ▷ XA) ≫
      (α_ XA XB XA).hom ≫ (XA ◁ σ') ≫ (α_ XA XA XB).inv) ≫ (RangeClosure.splitMul (A := A) (c := cA) ιA ▷ XB) := by
  apply splitTwist_cancel isoA isoB
  have hm := RangeClosure.splitMul_ι hA ιA isoA projA
  calc ((XB ◁ RangeClosure.splitMul (A := A) (c := cA) ιA) ≫ σ') ≫ (ιA ⊗ₘ ιB)
      = (ιB ⊗ₘ (RangeClosure.splitMul (A := A) (c := cA) ιA ≫ ιA)) ≫ σ := by
        rw [Category.assoc, hσι, ← Category.assoc, whiskerLeft_comp_tensorHom]
    _ = RangeClosure.k cA • ((ιB ⊗ₘ (ιA ⊗ₘ ιA)) ≫ (B.obj ◁ A.mul) ≫ σ) := by
        rw [hm, tensorHom_smul_bs, Linear.smul_comp, ← tensorHom_comp_whiskerLeft, Category.assoc]
    _ = RangeClosure.k cA • (((α_ XB XA XA).inv ≫ (σ' ▷ XA) ≫ (α_ XA XB XA).hom ≫ (XA ◁ σ') ≫
          (α_ XA XA XB).inv) ≫ ((ιA ⊗ₘ ιA) ⊗ₘ ιB) ≫ (A.mul ▷ B.obj)) := by
        rw [hnat, ← Category.assoc ((α_ XB XA XA).inv ≫ _), splitTwist_braid_ι hσι]
        simp only [Category.assoc]
    _ = (((α_ XB XA XA).inv ≫ (σ' ▷ XA) ≫ (α_ XA XB XA).hom ≫ (XA ◁ σ') ≫ (α_ XA XA XB).inv) ≫
          (RangeClosure.splitMul (A := A) (c := cA) ιA ▷ XB)) ≫ (ιA ⊗ₘ ιB) := by
        rw [Category.assoc ((α_ XB XA XA).inv ≫ _), whiskerRight_comp_tensorHom, hm, smul_tensorHom_bs,
          Linear.comp_smul, ← tensorHom_comp_whiskerRight]

/-- **The unit of the range passes the compression** when the unit of the algebra passes the map. -/
theorem splitTwist_unitR {PA : A.obj ⟶ A.obj} {cA : ℝ} (hA : RangeClosure A PA cA)
    (isoA : ιA ≫ d.adjoint ιA = 𝟙 XA) (projA : d.adjoint ιA ≫ ιA = PA) (isoB : ιB ≫ d.adjoint ιB = 𝟙 XB)
    {σ : B.obj ⊗ A.obj ⟶ A.obj ⊗ B.obj} {σ' : XB ⊗ XA ⟶ XA ⊗ XB}
    (hσι : σ' ≫ (ιA ⊗ₘ ιB) = (ιB ⊗ₘ ιA) ≫ σ)
    (hunit : (B.obj ◁ A.unit) ≫ σ = ((ρ_ B.obj).hom ≫ (λ_ B.obj).inv) ≫ (A.unit ▷ B.obj)) :
    (XB ◁ RangeClosure.splitUnit (A := A) (c := cA) ιA) ≫ σ' =
      ((ρ_ XB).hom ≫ (λ_ XB).inv) ≫ (RangeClosure.splitUnit (A := A) (c := cA) ιA ▷ XB) := by
  apply splitTwist_cancel isoA isoB
  have hu := RangeClosure.splitUnit_ι hA ιA isoA projA
  calc ((XB ◁ RangeClosure.splitUnit (A := A) (c := cA) ιA) ≫ σ') ≫ (ιA ⊗ₘ ιB)
      = (ιB ⊗ₘ (RangeClosure.splitUnit (A := A) (c := cA) ιA ≫ ιA)) ≫ σ := by
        rw [Category.assoc, hσι, ← Category.assoc, whiskerLeft_comp_tensorHom]
    _ = RangeClosure.k' cA • ((ιB ▷ 𝟙_ C) ≫ (B.obj ◁ A.unit) ≫ σ) := by
        rw [hu, tensorHom_smul_bs, Linear.smul_comp, MonoidalCategory.tensorHom_def, Category.assoc]
    _ = RangeClosure.k' cA • (((ρ_ XB).hom ≫ (λ_ XB).inv) ≫ (A.unit ⊗ₘ ιB)) := by
        rw [hunit, MonoidalCategory.tensorHom_def']
        simp only [Category.assoc]
        rw [← Category.assoc (ιB ▷ 𝟙_ C), rightUnitor_naturality, Category.assoc, ← Category.assoc ιB,
          leftUnitor_inv_naturality, Category.assoc]
    _ = (((ρ_ XB).hom ≫ (λ_ XB).inv) ≫ (RangeClosure.splitUnit (A := A) (c := cA) ιA ▷ XB)) ≫
          (ιA ⊗ₘ ιB) := by
        rw [Category.assoc ((ρ_ XB).hom ≫ (λ_ XB).inv), whiskerRight_comp_tensorHom, hu, smul_tensorHom_bs,
          Linear.comp_smul]

/-- **The twist of two split algebras** (Theorem 15.11 on the vacua, Lemma 15.17): a twist of two special dagger
Frobenius algebras passing the closed projections of both restricts to a twist of the algebras on their ranges. -/
theorem twistPassage_split {AR AL : FrobeniusAlgebra d} {τ : AL.obj ⊗ AR.obj ⟶ AR.obj ⊗ AL.obj}
    (h : TwistPassage AR AL τ) {PR : AR.obj ⟶ AR.obj} {PL : AL.obj ⟶ AL.obj} {cR cL : ℝ}
    (hR : RangeClosure AR PR cR) (hL : RangeClosure AL PL cL) {XR XL : C} {ιR : XR ⟶ AR.obj}
    {ιL : XL ⟶ AL.obj} (isoR : ιR ≫ d.adjoint ιR = 𝟙 XR) (projR : d.adjoint ιR ≫ ιR = PR)
    (isoL : ιL ≫ d.adjoint ιL = 𝟙 XL) (projL : d.adjoint ιL ≫ ιL = PL)
    (commL : (PL ▷ AR.obj) ≫ τ = τ ≫ (AR.obj ◁ PL)) (commR : (AL.obj ◁ PR) ≫ τ = τ ≫ (PR ▷ AL.obj)) :
    TwistPassage (hR.splitAlgebra ιR isoR projR) (hL.splitAlgebra ιL isoL projL)
      ((ιL ⊗ₘ ιR) ≫ τ ≫ (d.adjoint ιR ⊗ₘ d.adjoint ιL)) := by
  have hPP : τ ≫ (PR ⊗ₘ PL) = (PL ⊗ₘ PR) ≫ τ := by
    rw [MonoidalCategory.tensorHom_def PL PR, Category.assoc, commR, ← Category.assoc, commL, Category.assoc,
      whisker_exchange, ← MonoidalCategory.tensorHom_def]
  have hPP' : d.adjoint τ ≫ (PL ⊗ₘ PR) = (PR ⊗ₘ PL) ≫ d.adjoint τ := by
    have e := congrArg d.adjoint hPP
    simp only [d.adjoint_comp, Fine.adjoint_tensorHom', hR.sa, hL.sa] at e
    exact e.symm
  have hadj : d.adjoint ((ιL ⊗ₘ ιR) ≫ τ ≫ (d.adjoint ιR ⊗ₘ d.adjoint ιL)) =
      (ιR ⊗ₘ ιL) ≫ d.adjoint τ ≫ (d.adjoint ιL ⊗ₘ d.adjoint ιR) := by
    simp only [d.adjoint_comp, Fine.adjoint_tensorHom', d.adjoint_adjoint, Category.assoc]
  have hι : ((ιL ⊗ₘ ιR) ≫ τ ≫ (d.adjoint ιR ⊗ₘ d.adjoint ιL)) ≫ (ιR ⊗ₘ ιL) = (ιL ⊗ₘ ιR) ≫ τ := by
    rw [Category.assoc, Category.assoc]
    exact splitTwist_ι isoR projR isoL projL hPP
  have hι' : ((ιR ⊗ₘ ιL) ≫ d.adjoint τ ≫ (d.adjoint ιL ⊗ₘ d.adjoint ιR)) ≫ (ιL ⊗ₘ ιR) =
      (ιR ⊗ₘ ιL) ≫ d.adjoint τ := by
    rw [Category.assoc, Category.assoc]
    exact splitTwist_ι isoL projL isoR projR hPP'
  have u1 : d.adjoint ((ιL ⊗ₘ ιR) ≫ τ ≫ (d.adjoint ιR ⊗ₘ d.adjoint ιL)) ≫
      ((ιL ⊗ₘ ιR) ≫ τ ≫ (d.adjoint ιR ⊗ₘ d.adjoint ιL)) = 𝟙 (XR ⊗ XL) := by
    rw [hadj]
    simp only [Category.assoc]
    rw [← Category.assoc (d.adjoint ιL ⊗ₘ d.adjoint ιR), tensorHom_comp_tensorHom, projL, projR,
      ← Category.assoc (d.adjoint τ), hPP', Category.assoc, ← Category.assoc (d.adjoint τ), h.unitary,
      Category.id_comp, ← Category.assoc, tensorHom_comp_tensorHom,
      RangeClosure.split_ι_P ιR isoR projR, RangeClosure.split_ι_P ιL isoL projL, tensorHom_comp_tensorHom, isoR,
      isoL, MonoidalCategory.id_tensorHom_id]
  have u2 : ((ιL ⊗ₘ ιR) ≫ τ ≫ (d.adjoint ιR ⊗ₘ d.adjoint ιL)) ≫
      d.adjoint ((ιL ⊗ₘ ιR) ≫ τ ≫ (d.adjoint ιR ⊗ₘ d.adjoint ιL)) = 𝟙 (XL ⊗ XR) := by
    rw [hadj]
    simp only [Category.assoc]
    rw [← Category.assoc (d.adjoint ιR ⊗ₘ d.adjoint ιL), tensorHom_comp_tensorHom, projR, projL,
      ← Category.assoc τ, hPP, Category.assoc, ← Category.assoc τ, h.unitary',
      Category.id_comp, ← Category.assoc, tensorHom_comp_tensorHom,
      RangeClosure.split_ι_P ιL isoL projL, RangeClosure.split_ι_P ιR isoR projR, tensorHom_comp_tensorHom, isoL,
      isoR, MonoidalCategory.id_tensorHom_id]
  have n1 := splitTwist_natR hR isoR projR isoL hι h.natR
  have n2 := splitTwist_natR hL isoL projL isoR hι' h.natL'
  have n3 := splitTwist_unitR hR isoR projR isoL hι h.unitR
  have n4 := splitTwist_unitR hL isoL projL isoR hι' h.unitL'
  rw [← hadj] at n2 n4
  exact ⟨u1, u2, n1, n2, n3, n4⟩

end SplitTwist

/-- **A map of detectors carried through two objects is carried through their tensor product.** -/
theorem flips_tensor {X Y : DetectorPassage d} {f : X.obj ⟶ Y.obj} {T T' : C}
    (h : DetectorPassage.Flips X Y f T) (h' : DetectorPassage.Flips X Y f T') :
    DetectorPassage.Flips X Y f (T ⊗ T') := by
  unfold DetectorPassage.Flips at *
  first | rw [X.tensor, Y.tensor] | (rw [X.tensor]; dsimp only; rw [Y.tensor])
  calc (f ▷ (T ⊗ T')) ≫ (α_ _ _ _).inv ≫ (Y.pass T ▷ T') ≫ (α_ _ _ _).hom ≫ (T ◁ Y.pass T') ≫
        (α_ _ _ _).inv
      = (α_ _ _ _).inv ≫ (((f ▷ T) ≫ Y.pass T) ▷ T') ≫ (α_ _ _ _).hom ≫ (T ◁ Y.pass T') ≫
          (α_ _ _ _).inv := by monoidal
    _ = (α_ _ _ _).inv ≫ ((X.pass T ≫ (T ◁ f)) ▷ T') ≫ (α_ _ _ _).hom ≫ (T ◁ Y.pass T') ≫
          (α_ _ _ _).inv := by rw [h]
    _ = (α_ _ _ _).inv ≫ (X.pass T ▷ T') ≫ (α_ _ _ _).hom ≫ (T ◁ ((f ▷ T') ≫ Y.pass T')) ≫
          (α_ _ _ _).inv := by monoidal
    _ = (α_ _ _ _).inv ≫ (X.pass T ▷ T') ≫ (α_ _ _ _).hom ≫ (T ◁ (X.pass T' ≫ (T' ◁ f))) ≫
          (α_ _ _ _).inv := by rw [h']
    _ = ((α_ _ _ _).inv ≫ (X.pass T ▷ T') ≫ (α_ _ _ _).hom ≫ (T ◁ X.pass T') ≫ (α_ _ _ _).inv) ≫
          ((T ⊗ T') ◁ f) := by monoidal

/-- **The passages of two strands through every object**: cabled over tensor products, trivial on the unit,
unitary. -/
structure StrandPassages (A : Bool → FrobeniusAlgebra d) where
  pass : ∀ (p : Bool) (T : C), (A p).obj ⊗ T ⟶ T ⊗ (A p).obj
  tensor : ∀ p T T', pass p (T ⊗ T') =
    (α_ _ _ _).inv ≫ pass p T ▷ T' ≫ (α_ _ _ _).hom ≫ T ◁ pass p T' ≫ (α_ _ _ _).inv
  unit : ∀ p, pass p (𝟙_ C) = (ρ_ _).hom ≫ (λ_ _).inv
  unitary : ∀ p T, d.adjoint (pass p T) ≫ pass p T = 𝟙 _
  unitary' : ∀ p T, pass p T ≫ d.adjoint (pass p T) = 𝟙 _

/-- The detector of the strand `p`. -/
abbrev StrandPassages.X {A : Bool → FrobeniusAlgebra d} (S : StrandPassages A) (p : Bool) : DetectorPassage d where
  obj := (A p).obj
  pass := S.pass p
  tensor := S.tensor p
  unit := S.unit p
  unitary := S.unitary p
  unitary' := S.unitary' p

/-- **Two braided strands with the twist of their host** (Lemmas 15.16 and 17.15): in the passed slot the passages of
both strands are natural for the products and units of both algebras, for the twist `τ` and for the passages of
both strands (the braid relations); in the passing slot, through the objects of both strands, each strand flips its
unit and passes its product as the cable of its two inputs, and `τ` carries the cable of the strands in one order to
the cable in the other. -/
structure BraidedStrands (A : Bool → FrobeniusAlgebra d)
    (τ : (A false).obj ⊗ (A true).obj ⟶ (A true).obj ⊗ (A false).obj) extends StrandPassages A where
  twist : TwistPassage (A true) (A false) τ
  natMul : ∀ p p', (toStrandPassages.X p).Natural (A p').mul
  natUnit : ∀ p p', (toStrandPassages.X p).Natural (A p').unit
  natTau : ∀ p, (toStrandPassages.X p).Natural τ
  braid : ∀ p p' (T : C), (toStrandPassages.X p).Natural (pass p' T)
  flipUnit : ∀ p p', (toStrandPassages.X p).UnitFlip (A p).unit (A p').obj
  flipMul : ∀ p p', (toStrandPassages.X p).MulFlip (A p).mul (A p').obj
  flipTau : ∀ p', DetectorPassage.Flips
    (DetectorPassage.cable (toStrandPassages.X false) (toStrandPassages.X true))
    (DetectorPassage.cable (toStrandPassages.X true) (toStrandPassages.X false)) τ (A p').obj

namespace BraidedStrands

variable {A : Bool → FrobeniusAlgebra d} {τ : (A false).obj ⊗ (A true).obj ⟶ (A true).obj ⊗ (A false).obj}
  (B : BraidedStrands A τ)

/-- **The twisted host** `A_true ⊗_τ A_false` (Lemma 15.17). -/
abbrev host : FrobeniusAlgebra d := twistAlgebra (A true) (A false) B.twist

/-- **The passage of the host through every object**: the cable of the two strands, the strand `false` passing
first. -/
abbrev hostDetector : DetectorPassage d :=
  { DetectorPassage.cable (B.X true) (B.X false) with obj := B.host.obj }

/-- **The self-passage of the host** (Lemmas 15.16 and 15.17): the passage of the host through itself. -/
def hostCable : Passage d B.host.obj B.host.obj where
  map := B.hostDetector.pass B.host.obj
  unitary_left := B.hostDetector.unitary' _
  unitary_right := B.hostDetector.unitary _

/-- The host cable is the passage of the host detector through the host. -/
theorem hostCable_map : B.hostCable.map = B.hostDetector.pass B.host.obj := rfl

/-! #### The passed slot -/

/-- Each braided strand is natural for the multiplication of the host. -/
theorem strand_natural_hostMul (p : Bool) : (B.X p).Natural B.host.mul := by
  have hR : (B.X p).Natural (A true).mul := B.natMul p true
  have hL : (B.X p).Natural (A false).mul := B.natMul p false
  show (B.X p).Natural (SymPlGH.Evaluation.Odd.Fine.twist (A true).obj (A false).obj τ ≫
    ((A true).mul ⊗ₘ (A false).mul))
  unfold SymPlGH.Evaluation.Odd.Fine.twist
  exact natural_comp (natural_comp (natural_associator _ _ _)
    (natural_comp (natural_tensorHom (natural_id _) (natural_comp (natural_associator_inv _ _ _)
      (natural_comp (natural_tensorHom (B.natTau p) (natural_id _))
        (natural_associator _ _ _)))) (natural_associator_inv _ _ _)))
    (natural_tensorHom hR hL)

/-- Each braided strand is natural for the unit of the host. -/
theorem strand_natural_hostUnit (p : Bool) : (B.X p).Natural B.host.unit :=
  natural_comp (natural_leftUnitor_inv _) (natural_tensorHom (B.natUnit p true) (B.natUnit p false))

/-- Each braided strand is natural for the cable passage of the two strands. -/
theorem strand_natural_cablePass (p : Bool) (T : C) :
    (B.X p).Natural (DetectorPassage.cablePass (B.X true) (B.X false) T) := by
  unfold DetectorPassage.cablePass
  exact natural_comp (natural_associator _ _ _) (natural_comp
    (DetectorPassage.natural_whiskerLeft _ (B.braid p false T)) (natural_comp (natural_associator_inv _ _ _)
      (natural_comp (DetectorPassage.natural_whiskerRight (B.braid p true T) _) (natural_associator _ _ _))))

/-- The host detector is natural for every map for which both strands are natural. -/
theorem hostDetector_natural {T T' : C} {f : T ⟶ T'} (h : ∀ p, (B.X p).Natural f) :
    B.hostDetector.Natural f :=
  DetectorPassage.cable_natural (h true) (h false)

/-! #### The passing slot -/

/-- The host unit passes the host literally. -/
theorem hostUnit_unitFlip : B.hostDetector.UnitFlip B.host.unit B.host.obj :=
  DetectorPassage.UnitFlip.cable ((B.flipUnit true true).tensor (B.flipUnit true false))
    ((B.flipUnit false true).tensor (B.flipUnit false false))

/-- **The host product passes the host** as the cable of its two inputs: the product of the host is the twist,
passing by `flipTau`, followed by the two strand products. -/
theorem hostMul_mulFlip : B.hostDetector.MulFlip B.host.mul B.host.obj := by
  have hR : DetectorPassage.Flips (DetectorPassage.cable (B.X true) (B.X true)) (B.X true)
      (A true).mul B.host.obj := (B.flipMul true true).tensor (B.flipMul true false)
  have hL : DetectorPassage.Flips (DetectorPassage.cable (B.X false) (B.X false))
      (B.X false) (A false).mul B.host.obj := (B.flipMul false true).tensor (B.flipMul false false)
  have htw : DetectorPassage.Flips (DetectorPassage.cable (DetectorPassage.cable (B.X true) (B.X false))
        (DetectorPassage.cable (B.X true) (B.X false)))
      (DetectorPassage.cable (DetectorPassage.cable (B.X true) (B.X true))
        (DetectorPassage.cable (B.X false) (B.X false)))
      (SymPlGH.Evaluation.Odd.Fine.twist (A true).obj (A false).obj τ) B.host.obj := by
    unfold SymPlGH.Evaluation.Odd.Fine.twist
    exact (DetectorPassage.Flips.associator_hom _ _ _ _).comp
      (((DetectorPassage.Flips.id _ _).cable ((DetectorPassage.Flips.associator_inv _ _ _ _).comp
        (((flips_tensor (B.flipTau true) (B.flipTau false)).cable (DetectorPassage.Flips.id _ _)).comp
          (DetectorPassage.Flips.associator_hom _ _ _ _)))).comp
        (DetectorPassage.Flips.associator_inv _ _ _ _))
  exact htw.comp (DetectorPassage.Flips.cable hR hL)

/-! #### The laws of the self-passage of the host -/

/-- **The self-passage of the host is natural for the product of the passing host.** -/
theorem hostCable_mulNatural : B.hostCable.MulNatural B.host := by
  have h : (B.host.mul ▷ B.host.obj) ≫ B.hostDetector.pass B.host.obj =
      DetectorPassage.cablePass B.hostDetector B.hostDetector B.host.obj ≫ (B.host.obj ◁ B.host.mul) :=
    B.hostMul_mulFlip
  unfold Passage.MulNatural
  rw [hostCable_map]
  refine h.trans ?_
  unfold DetectorPassage.cablePass
  simp only [Category.assoc]

/-- **The self-passage of the host is natural for the product of the passed host.** -/
theorem hostCable_throughMul : B.hostCable.ThroughMul B.host := by
  have h0 : B.hostDetector.Natural B.host.mul := B.hostDetector_natural fun p => B.strand_natural_hostMul p
  unfold DetectorPassage.Natural at h0
  rw [B.hostDetector.tensor B.host.obj B.host.obj] at h0
  unfold Passage.ThroughMul
  rw [hostCable_map, h0]
  simp only [Category.assoc]

/-- **The unit of the passing host passes the host literally.** -/
theorem hostCable_unitFlip : B.hostCable.UnitFlip B.host :=
  B.hostUnit_unitFlip

/-- **The self-passage of the host passes the unit of the passed host literally.** -/
theorem hostCable_throughUnit : B.hostCable.ThroughUnit B.host := by
  have h0 : B.hostDetector.Natural B.host.unit := B.hostDetector_natural fun p => B.strand_natural_hostUnit p
  unfold DetectorPassage.Natural at h0
  rw [B.hostDetector.unit] at h0
  unfold Passage.ThroughUnit
  rw [hostCable_map, h0]
  simp

/-- **The braid relation of the self-passage of the host** (Lemma 15.16). -/
theorem hostCable_braid : MoritaRealize.BraidRel B.host B.hostCable := by
  have h0 : B.hostDetector.Natural (B.hostDetector.pass B.host.obj) :=
    B.hostDetector_natural fun p => B.strand_natural_cablePass p B.host.obj
  unfold DetectorPassage.Natural at h0
  rw [B.hostDetector.tensor B.host.obj B.hostDetector.obj] at h0
  have h : B.host.obj ◁ B.hostDetector.pass B.host.obj ≫ (α_ B.host.obj B.host.obj B.host.obj).inv ≫
      B.hostDetector.pass B.host.obj ▷ B.host.obj ≫ (α_ B.host.obj B.host.obj B.host.obj).hom ≫
      B.host.obj ◁ B.hostDetector.pass B.host.obj ≫ (α_ B.host.obj B.host.obj B.host.obj).inv =
      ((α_ B.host.obj B.host.obj B.host.obj).inv ≫ B.hostDetector.pass B.host.obj ▷ B.host.obj ≫
      (α_ B.host.obj B.host.obj B.host.obj).hom ≫ B.host.obj ◁ B.hostDetector.pass B.host.obj ≫
      (α_ B.host.obj B.host.obj B.host.obj).inv) ≫ B.hostDetector.pass B.host.obj ▷ B.host.obj := h0
  simp only [Category.assoc] at h
  unfold MoritaRealize.BraidRel
  rw [hostCable_map]
  calc (B.hostDetector.pass B.host.obj ▷ B.host.obj) ≫ (α_ B.host.obj B.host.obj B.host.obj).hom ≫
        (B.host.obj ◁ B.hostDetector.pass B.host.obj) ≫ (α_ B.host.obj B.host.obj B.host.obj).inv ≫
        (B.hostDetector.pass B.host.obj ▷ B.host.obj)
      = (α_ B.host.obj B.host.obj B.host.obj).hom ≫ ((α_ B.host.obj B.host.obj B.host.obj).inv ≫
          B.hostDetector.pass B.host.obj ▷ B.host.obj ≫ (α_ B.host.obj B.host.obj B.host.obj).hom ≫
          B.host.obj ◁ B.hostDetector.pass B.host.obj ≫ (α_ B.host.obj B.host.obj B.host.obj).inv ≫
          B.hostDetector.pass B.host.obj ▷ B.host.obj) := by
        simp only [Iso.hom_inv_id_assoc]
    _ = (α_ B.host.obj B.host.obj B.host.obj).hom ≫ (B.host.obj ◁ B.hostDetector.pass B.host.obj ≫
          (α_ B.host.obj B.host.obj B.host.obj).inv ≫ B.hostDetector.pass B.host.obj ▷ B.host.obj ≫
          (α_ B.host.obj B.host.obj B.host.obj).hom ≫ B.host.obj ◁ B.hostDetector.pass B.host.obj ≫
          (α_ B.host.obj B.host.obj B.host.obj).inv) := by
        rw [h]
    _ = _ := rfl

end BraidedStrands

end SymPlGH.Evaluation.Odd.Chains
