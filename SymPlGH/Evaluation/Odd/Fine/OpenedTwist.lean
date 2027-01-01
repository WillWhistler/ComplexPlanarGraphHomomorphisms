module

public import SymPlGH.Evaluation.Odd.Fine.OpenedPassNatural
public import SymPlGH.Evaluation.Odd.Fine.LetterProduct
public import SymPlGH.Evaluation.Odd.Fine.WordPassing
public import SymPlGH.Evaluation.Odd.Fine.HostFrobenius
public import SymPlGH.Evaluation.Odd.Fine.SHostExchange

/-!
# The opening of a physical twist of two carriers is a twist of their opened letters (Lemmas 15.16 and 13.19)

Lemma 15.16, Lemma 13.19 (the opening is a strong monoidal
dagger functor and opens the maps natural for the codes), and the crossing
`e F(τ)` of the two probes.

On a slot resolution of any code family, at a passing component, let `P_L`, `P_R` be carriers with natural special
dagger Frobenius products and units, opened to the letters `letterAlg`, and let `g : P_L ⊗ P_R → P_R ⊗ P_L` be a
natural unitary matrix natural for the products and the units of both carriers, each in its slot (the physical
squares). Then:

* `TwistPassage.of_passing`: a unitary `τ` passing the product and the unit of each algebra in the slot of that algebra
  is a twist (the laws of `τ^*` follow by unitarity);
* `openedTwistPassage`: the opening `τ = Φ F(g) Φ⁻¹` (`tensorOpened`) is a twist of the opened letters. The squares of
  `g` for both carriers open to the squares of `τ` (`tensorOpened_cable_mul`, `tensorOpened_cable_unit` for the carrier
  passed through, `tensorOpened_mulNatural`, `tensorOpened_unitFlip` for the passing carrier), and unitarity opens to
  unitarity (`tensorOpenedPassage`); the adjoint of `τ` is the opening of `gᴴ` (`adjoint_tensorOpened`);
* `copyTwistPassage`: for the COPY letters (the product `copyᴴ` and the unit of ones) and a matrix `g` with the laws of
  a native probe exchange (unitary, natural for the COPY of both strands, both unit flips), the opening of `g` is a
  twist of the opened COPY letters; the laws are read in the Kronecker forms by `throughForm_of`,
  `throughCopy_of_second`, `mulForm_of_passNatural`, `throughUnitForm_of_units` and `unitForm_of_units`;
* `tensorOpened_slotRight`: the opening of a natural endomorphism of the passed carrier passes `τ` in its slot when its
  matrix passes `g` in that slot (for the passing carrier this is `tensorOpened_passing`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- **A twist from the passages of both algebras by `τ`**: a unitary `τ` passing the product and the unit of `A_R` (in
the slot of `A_R`) and those of `A_L` (in the slot of `A_L`) is a twist; the laws of `τ^*` for `A_L` follow by
unitarity. -/
theorem TwistPassage.of_passing {AR AL : FrobeniusAlgebra D} {τ : AL.obj ⊗ AR.obj ⟶ AR.obj ⊗ AL.obj}
    (unitary : D.adjoint τ ≫ τ = 𝟙 _) (unitary' : τ ≫ D.adjoint τ = 𝟙 _)
    (natR : (AL.obj ◁ AR.mul) ≫ τ = ((α_ AL.obj AR.obj AR.obj).inv ≫ (τ ▷ AR.obj) ≫
      (α_ AR.obj AL.obj AR.obj).hom ≫ (AR.obj ◁ τ) ≫ (α_ AR.obj AR.obj AL.obj).inv) ≫ (AR.mul ▷ AL.obj))
    (nat_l : (AL.mul ▷ AR.obj) ≫ τ = (α_ AL.obj AL.obj AR.obj).hom ≫ (AL.obj ◁ τ) ≫
      (α_ AL.obj AR.obj AL.obj).inv ≫ (τ ▷ AL.obj) ≫ (α_ AR.obj AL.obj AL.obj).hom ≫ (AR.obj ◁ AL.mul))
    (unitR : (AL.obj ◁ AR.unit) ≫ τ = ((ρ_ AL.obj).hom ≫ (λ_ AL.obj).inv) ≫ (AR.unit ▷ AL.obj))
    (unitL : (λ_ AR.obj).inv ≫ (AL.unit ▷ AR.obj) ≫ τ = (ρ_ AR.obj).inv ≫ (AR.obj ◁ AL.unit)) :
    TwistPassage AR AL τ where
  unitary := unitary
  unitary' := unitary'
  natR := natR
  natL' := by
    have hQ : ((α_ AR.obj AL.obj AL.obj).inv ≫ (D.adjoint τ ▷ AL.obj) ≫ (α_ AL.obj AR.obj AL.obj).hom ≫
        (AL.obj ◁ D.adjoint τ) ≫ (α_ AL.obj AL.obj AR.obj).inv) ≫ ((α_ AL.obj AL.obj AR.obj).hom ≫
        (AL.obj ◁ τ) ≫ (α_ AL.obj AR.obj AL.obj).inv ≫ (τ ▷ AL.obj) ≫ (α_ AR.obj AL.obj AL.obj).hom) = 𝟙 _ := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, unitary, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, unitary,
        MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
    calc (AR.obj ◁ AL.mul) ≫ D.adjoint τ
        = (((α_ AR.obj AL.obj AL.obj).inv ≫ (D.adjoint τ ▷ AL.obj) ≫ (α_ AL.obj AR.obj AL.obj).hom ≫
            (AL.obj ◁ D.adjoint τ) ≫ (α_ AL.obj AL.obj AR.obj).inv) ≫ ((α_ AL.obj AL.obj AR.obj).hom ≫
            (AL.obj ◁ τ) ≫ (α_ AL.obj AR.obj AL.obj).inv ≫ (τ ▷ AL.obj) ≫ (α_ AR.obj AL.obj AL.obj).hom)) ≫
            (AR.obj ◁ AL.mul) ≫ D.adjoint τ := by
          rw [hQ, Category.id_comp]
      _ = ((α_ AR.obj AL.obj AL.obj).inv ≫ (D.adjoint τ ▷ AL.obj) ≫ (α_ AL.obj AR.obj AL.obj).hom ≫
            (AL.obj ◁ D.adjoint τ) ≫ (α_ AL.obj AL.obj AR.obj).inv) ≫ ((AL.mul ▷ AR.obj) ≫ τ) ≫
            D.adjoint τ := by
          rw [nat_l]
          simp only [Category.assoc]
      _ = ((α_ AR.obj AL.obj AL.obj).inv ≫ (D.adjoint τ ▷ AL.obj) ≫ (α_ AL.obj AR.obj AL.obj).hom ≫
            (AL.obj ◁ D.adjoint τ) ≫ (α_ AL.obj AL.obj AR.obj).inv) ≫ (AL.mul ▷ AR.obj) := by
          rw [Category.assoc (AL.mul ▷ AR.obj), unitary', Category.comp_id]
  unitR := unitR
  unitL' := by
    have e : AR.obj ◁ AL.unit = (ρ_ AR.obj).hom ≫ (λ_ AR.obj).inv ≫ (AL.unit ▷ AR.obj) ≫ τ := by
      rw [unitL, Iso.hom_inv_id_assoc]
    rw [e]
    simp only [Category.assoc, unitary', Category.comp_id]

end Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {PL : F.Carrier X} {PR : F.Carrier Y}
  (pL : CPass R V PL) (pR : CPass R V PR) {g : Matrix (Y × X) (X × Y) ℂ}
  (hg : Carrier.Hom (PL.tensor PR) (PR.tensor PL) g)

/-- **The adjoint of an opened map between tensor carriers is the opening of the adjoint matrix.** -/
theorem adjoint_tensorOpened :
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        (tensorOpened R hV hp hg pL pR (passesCarrier_tensor R hV hp PL PR pL pR) pR pL
          (passesCarrier_tensor R hV hp PR PL pR pL)) =
      tensorOpened R hV hp hg.adjoint pR pL (passesCarrier_tensor R hV hp PR PL pR pL) pL pR
        (passesCarrier_tensor R hV hp PL PR pL pR) := by
  unfold tensorOpened
  simp only [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_comp, Category.assoc]
  erw [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_adjoint, adj_carrierHom]
  rfl

/-- **An opened endomorphism of the passed carrier passes the opened twist in its slot**:
`(F(P_L) ◁ F(φ)) τ = τ (F(φ) ▷ F(P_L))` when `g (1 ⊗ φ) = (φ ⊗ 1) g`. -/
theorem tensorOpened_slotRight {φ : Matrix Y Y ℂ} (hφ : Carrier.Hom PR PR φ)
    (hmat : g * ((1 : Matrix X X ℂ) ⊗ₖ φ) = (φ ⊗ₖ (1 : Matrix X X ℂ)) * g) :
    (FO R hV hp PL pL ◁ carrierHom R hV hp hφ pR pR) ≫
        tensorOpened R hV hp hg pL pR (passesCarrier_tensor R hV hp PL PR pL pR) pR pL
          (passesCarrier_tensor R hV hp PR PL pR pL) =
      tensorOpened R hV hp hg pL pR (passesCarrier_tensor R hV hp PL PR pL pR) pR pL
          (passesCarrier_tensor R hV hp PR PL pR pL) ≫
        (carrierHom R hV hp hφ pR pR ▷ FO R hV hp PL pL) := by
  apply (cancel_mono (carrierTensorIso R PR PL hV hp pR pL (passesCarrier_tensor R hV hp PR PL pR pL)).hom).mp
  unfold tensorOpened
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% (nat_right PL hφ pL pR pR (passesCarrier_tensor R hV hp PL PR pL pR)
      (passesCarrier_tensor R hV hp PL PR pL pR)),
    nat_left PL hφ pR pR pL (passesCarrier_tensor R hV hp PR PL pR pL) (passesCarrier_tensor R hV hp PR PL pR pL),
    Iso.inv_hom_id_assoc, carrierHom_comp, carrierHom_comp,
    carrierHom_congr R hV hp (((Carrier.Hom.id PL).kron hφ).comp hg) (hg.comp (hφ.kron (Carrier.Hom.id PL))) hmat]

variable {μL : Matrix X (X × X) ℂ} {uL : Matrix X Unit ℂ} (hSL : SpecialDaggerFrobeniusMatrix μL uL 1)
  (hμL : Carrier.Hom (PL.tensor PL) PL μL) (huL : Carrier.Hom (Carrier.unitC F) PL uL)
  {μR : Matrix Y (Y × Y) ℂ} {uR : Matrix Y Unit ℂ} (hSR : SpecialDaggerFrobeniusMatrix μR uR 1)
  (hμR : Carrier.Hom (PR.tensor PR) PR μR) (huR : Carrier.Hom (Carrier.unitC F) PR uR)

/-- **The opening of a physical twist is a twist of the opened letters** (Lemmas 15.16 and 13.19):
for a unitary natural `g : P_L ⊗ P_R → P_R ⊗ P_L` natural for the products and the units of both carriers,
in their slots, the opening `τ = Φ F(g) Φ⁻¹` is a twist of the opened letters of `P_R` and `P_L`. -/
theorem openedTwistPassage (hu₁ : gᴴ * g = 1) (hu₂ : g * gᴴ = 1)
    (hmulR : g * ((1 : Matrix X X ℂ) ⊗ₖ μR) =
      (μR ⊗ₖ (1 : Matrix X X ℂ)) * Carrier.assocMat Y Y X * ((1 : Matrix Y Y ℂ) ⊗ₖ g) *
        (Carrier.assocMat Y X Y)ᴴ * (g ⊗ₖ (1 : Matrix Y Y ℂ)) * Carrier.assocMat X Y Y)
    (hmulL : g * (μL ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ μL) * (Carrier.assocMat Y X X)ᴴ * (g ⊗ₖ (1 : Matrix X X ℂ)) *
        Carrier.assocMat X Y X * ((1 : Matrix X X ℂ) ⊗ₖ g) * (Carrier.assocMat X X Y)ᴴ)
    (hunitR : g * (((1 : Matrix X X ℂ) ⊗ₖ uR) * (Carrier.rightUnitorMat X)ᴴ) =
      (uR ⊗ₖ (1 : Matrix X X ℂ)) * (Carrier.leftUnitorMat X)ᴴ)
    (hunitL : g * ((uL ⊗ₖ (1 : Matrix Y Y ℂ)) * (Carrier.leftUnitorMat Y)ᴴ) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ uL) * (Carrier.rightUnitorMat Y)ᴴ) :
    TwistPassage (letterAlg R PR hSR hV hp hμR huR pR) (letterAlg R PL hSL hV hp hμL huL pL)
      (tensorOpened R hV hp hg pL pR (passesCarrier_tensor R hV hp PL PR pL pR) pR pL
        (passesCarrier_tensor R hV hp PR PL pR pL)) := by
  have pU := passesCarrier_unitC R hV hp
  have pt := fun {X₁ X₂ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    (P₁ : F.Carrier X₁) (P₂ : F.Carrier X₂) p₁ p₂ => passesCarrier_tensor R hV hp P₁ P₂ p₁ p₂
  refine TwistPassage.of_passing
    (tensorOpenedPassage R hV hp hg hu₁ hu₂ pL pR (pt PL PR pL pR) (pt PR PL pR pL)).unitary_right
    (tensorOpenedPassage R hV hp hg hu₁ hu₂ pL pR (pt PL PR pL pR) (pt PR PL pR pL)).unitary_left ?_ ?_ ?_ ?_
  · rw [letterMul_eq R PR hSR hV hp hμR huR pR (pt PR PR pR pR)]
    exact tensorOpened_cable_mul R hV hp pL pR hμR hg hmulR
  · rw [letterMul_eq R PL hSL hV hp hμL huL pL (pt PL PL pL pL)]
    exact tensorOpened_mulNatural hμL hg pL pR (pt PL PR pL pR) (pt PR PL pR pL) (pt PL PL pL pL)
      (pt _ _ pL (pt _ _ pL pR)) (pt _ _ (pt _ _ pL pL) pR) (pt _ _ pL (pt _ _ pR pL)) (pt _ _ (pt _ _ pL pR) pL)
      (pt _ _ pR (pt _ _ pL pL)) (pt _ _ (pt _ _ pR pL) pL) hmulL
  · rw [letterUnit_eq R PR hSR hV hp hμR huR pR pU]
    exact tensorOpened_cable_unit R hV hp pL pR pU huR hg hunitR
  · rw [letterUnit_eq R PL hSL hV hp hμL huL pL pU]
    exact tensorOpened_unitFlip pU huL hg pL pR (pt PL PR pL pR) (pt PR PL pR pL) (pt _ _ pU pR) (pt _ _ pR pU)
      hunitL

/-- **The opened COPY letters are twisted by the opening of a native exchange** (Lemma 15.16: each is an actual
unitary natural for the COPY of both strands, flipping both units): for a natural matrix `g` with the laws of a
native
probe exchange, the opening of `g` is a twist of the opened COPY letters of the two carriers. -/
theorem copyTwistPassage (hSL : SpecialDaggerFrobeniusMatrix (coordinateCopy (C := X))ᴴ (onesCol X) 1)
    (hμL : Carrier.Hom (PL.tensor PL) PL (coordinateCopy (C := X))ᴴ)
    (huL : Carrier.Hom (Carrier.unitC F) PL (onesCol X))
    (hSR : SpecialDaggerFrobeniusMatrix (coordinateCopy (C := Y))ᴴ (onesCol Y) 1)
    (hμR : Carrier.Hom (PR.tensor PR) PR (coordinateCopy (C := Y))ᴴ)
    (huR : Carrier.Hom (Carrier.unitC F) PR (onesCol Y))
    (iso : gᴴ * g = 1) (coiso : g * gᴴ = 1)
    (copyLeft : MatrixPassNatural (successiveCablePassage g g) g (coordinateCopy (C := X))ᴴ)
    (copyRight : MatrixPassNatural (successiveCablePassage (secondProbeExchange g) (secondProbeExchange g))
      (secondProbeExchange g) (coordinateCopy (C := Y))ᴴ)
    (units : ProbeExchangeUnits g) :
    TwistPassage (letterAlg R PR hSR hV hp hμR huR pR) (letterAlg R PL hSL hV hp hμL huL pL)
      (tensorOpened R hV hp hg pL pR (passesCarrier_tensor R hV hp PL PR pL pR) pR pL
        (passesCarrier_tensor R hV hp PR PL pR pL)) :=
  openedTwistPassage R hV hp pL pR hg hSL hμL huL hSR hμR huR iso coiso
    (throughForm_of (throughCopy_of_second g copyRight)) (mulForm_of_passNatural copyLeft)
    (throughUnitForm_of_units g units) (unitForm_of_units g units)

end SymPlGH.Evaluation.Odd.Fine
