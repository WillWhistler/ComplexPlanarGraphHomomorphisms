module

public import SymPlGH.Paper.UnitarySuperFibreParity
public import SymPlGH.Decision.Spaces.Pair.Letter
public import SymPlGH.Decision.Spaces.Pair.FrobeniusDual
public import SymPlGH.Decision.Spaces.Pair.CentralUnits
public import SymPlGH.Evaluation.Odd.Detectors.RangeRetracts
public import SymPlGH.Tensor.Symmetry.ProjectionSplitting

/-!
# The sum of the letters and their conjugates as a self-dual wire with signed coordinates

Section 43, Lemma 43.6 (a), and Theorem 13.32. For central letters with conjugates (`PairSetup`), a family of
letters closed under conjugation up to a permutation, and finite orthogonal sums:

* realized maps of ranges of central words commute with the half-braidings of the realized ranges
  (`realize_hb_natural`); the half-braiding of a realized tensor product is the cable of those of the factors
  (`rangeHalfBraiding_tensor`), and that of the realized unit is given by the unitors (`rangeHalfBraiding_unit`);
* the orthogonal sum `Y` of the realized letters (`sumWire`) with the summed passages (`sumHb`) is a central letter
  (`sumLetters`), dual to itself by the direct sum of the realized cups of the letters (`sumPair`), whose cups are
  central (`cupSum_central`, `sumDuals`);
* the ranges of the strings of `Y` form a scalar calculus (`sumSetup`; its scalars are numbers by
  `targetUnit_scalar`), which has signed coordinates reading the parity projection (`exists_sumWire_signed`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Fibres
open SymPlGH.IdempotentCompletion

universe u v

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] IdempotentCompletion.symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {D : Λ → C} {d : MonoidalDagger C} {Z : CentralLetters D d}

/-- The projection of a range of a central word, as a map of the target. -/
abbrev prj (X : CentralRanges Z) : real D X.obj.X.obj ⟶ real D X.obj.X.obj := X.obj.p.hom

/-- The projection of a range commutes with its crossing. -/
theorem prj_balance (X : CentralRanges Z) (W : TargetRanges d) :
    (prj X ⊗ₘ W.obj.p) ≫ Z.crossing X.obj.X.obj W.obj.X = Z.crossing X.obj.X.obj W.obj.X ≫ (W.obj.p ⊗ₘ prj X) := by
  have hp : IsCentral Z (prj X) := X.obj.p.property
  rw [MonoidalCategory.tensorHom_def, Category.assoc, Z.crossing_natural, ← Category.assoc, hp W.obj.X, Category.assoc,
    whisker_exchange, ← MonoidalCategory.tensorHom_def]

/-- A realized map of central ranges commutes with the half-braidings of the realized ranges. -/
theorem realize_hb_natural {X X' : CentralRanges Z} (f : X ⟶ X') (W : TargetRanges d) :
    realize f ▷ W ≫ (rangeHalfBraiding X').hb W = (rangeHalfBraiding X).hb W ≫ W ◁ realize f := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  have hf : IsCentral Z (und f) := f.hom.f.property
  have hp : IsCentral Z (prj X) := X.obj.p.property
  have hu1 : prj X ≫ und f = und f := congrArg (fun k => k.hom) (Karoubi.p_comp f.hom)
  have hu2 : und f ≫ prj X' = und f := congrArg (fun k => k.hom) (Karoubi.comp_p f.hom)
  have hw : W.obj.p ≫ W.obj.p = W.obj.p := W.obj.idem
  change (und f ⊗ₘ W.obj.p) ≫ ((prj X' ⊗ₘ W.obj.p) ≫
      Z.crossing X'.obj.X.obj W.obj.X) =
    ((prj X ⊗ₘ W.obj.p) ≫ Z.crossing X.obj.X.obj W.obj.X) ≫
      (W.obj.p ⊗ₘ und f)
  have hX := prj_balance X W
  rw [← Category.assoc, tensorHom_comp_tensorHom, hu2, hw, MonoidalCategory.tensorHom_def, Category.assoc,
    Z.crossing_natural, ← Category.assoc, hf W.obj.X, Category.assoc, whisker_exchange, ← MonoidalCategory.tensorHom_def, hX,
    Category.assoc, tensorHom_comp_tensorHom, hw, hu1]

/-- The half-braiding of the realized unit is given by the unitors. -/
theorem rangeHalfBraiding_unit (W : TargetRanges d) :
    (rangeHalfBraiding (𝟙_ (CentralRanges Z))).hb W = (λ_ W).hom ≫ (ρ_ W).inv := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  have hw : W.obj.p ≫ W.obj.p = W.obj.p := W.obj.idem
  change (𝟙 _ ⊗ₘ W.obj.p) ≫ ((λ_ W.obj.X).hom ≫ (ρ_ W.obj.X).inv) =
    ((𝟙 _ ⊗ₘ W.obj.p) ≫ (λ_ W.obj.X).hom) ≫ (W.obj.p ≫ (ρ_ W.obj.X).inv)
  rw [id_tensorHom, leftUnitor_naturality_assoc, leftUnitor_naturality, Category.assoc, reassoc_of% hw]

/-- The half-braiding of a realized tensor product is the cable of the half-braidings of the factors. -/
theorem rangeHalfBraiding_tensor (X X' : CentralRanges Z) (W : TargetRanges d) :
    (rangeHalfBraiding (X ⊗ X')).hb W =
      (α_ _ _ _).hom ≫ realizeObj Z X ◁ (rangeHalfBraiding X').hb W ≫ (α_ _ _ _).inv ≫
        (rangeHalfBraiding X).hb W ▷ realizeObj Z X' ≫ (α_ _ _ _).hom := by
  apply ObjectProperty.hom_ext
  change cornerHom (X := IdempotentCompletion.tensorObj (realizeObj Z (X ⊗ X')).obj W.obj)
      (Y := IdempotentCompletion.tensorObj W.obj (realizeObj Z (X ⊗ X')).obj)
      (Z.crossing (.tensor X.obj.X.obj X'.obj.X.obj) W.obj.X) (prj_balance (X ⊗ X') W) =
    (IdempotentCompletion.associator _ _ _).hom ≫
      IdempotentCompletion.tensorHom (𝟙 _) (cornerHom (X := IdempotentCompletion.tensorObj (realizeObj Z X').obj W.obj)
        (Y := IdempotentCompletion.tensorObj W.obj (realizeObj Z X').obj) (Z.crossing X'.obj.X.obj W.obj.X) (prj_balance X' W)) ≫
      (IdempotentCompletion.associator _ _ _).inv ≫
      IdempotentCompletion.tensorHom (cornerHom (X := IdempotentCompletion.tensorObj (realizeObj Z X).obj W.obj)
        (Y := IdempotentCompletion.tensorObj W.obj (realizeObj Z X).obj) (Z.crossing X.obj.X.obj W.obj.X) (prj_balance X W)) (𝟙 _) ≫
      (IdempotentCompletion.associator _ _ _).hom
  rw [tensorHom_id_cornerHom, tensorHom_cornerHom_id]
  simp only [IdempotentCompletion.associator, cornerIso]
  erw [cornerHom_comp, cornerHom_comp, cornerHom_comp, cornerHom_comp]
  rfl

section Cable

variable {K : Type u} [Category.{v} K] [MonoidalCategory K]

/-- **The cable of two half-braidings restricted to summands** is the cable of the half-braidings of the summands. -/
theorem cable_restrict {Y₁ Y₂ A₁ A₂ W : K} (i₁ : A₁ ⟶ Y₁) (i₂ : A₂ ⟶ Y₂) (h₁ : Y₁ ⊗ W ⟶ W ⊗ Y₁)
    (h₂ : Y₂ ⊗ W ⟶ W ⊗ Y₂) (k₁ : A₁ ⊗ W ⟶ W ⊗ A₁) (k₂ : A₂ ⊗ W ⟶ W ⊗ A₂)
    (r₁ : i₁ ▷ W ≫ h₁ = k₁ ≫ W ◁ i₁) (r₂ : i₂ ▷ W ≫ h₂ = k₂ ≫ W ◁ i₂) :
    (i₁ ⊗ₘ i₂) ▷ W ≫ ((α_ Y₁ Y₂ W).hom ≫ Y₁ ◁ h₂ ≫ (α_ Y₁ W Y₂).inv ≫ h₁ ▷ Y₂ ≫ (α_ W Y₁ Y₂).hom) =
      ((α_ A₁ A₂ W).hom ≫ A₁ ◁ k₂ ≫ (α_ A₁ W A₂).inv ≫ k₁ ▷ A₂ ≫ (α_ W A₁ A₂).hom) ≫ W ◁ (i₁ ⊗ₘ i₂) := by
  rw [← tensorHom_id] at r₁ r₂
  rw [← id_tensorHom] at r₁ r₂
  calc (i₁ ⊗ₘ i₂) ▷ W ≫ ((α_ Y₁ Y₂ W).hom ≫ Y₁ ◁ h₂ ≫ (α_ Y₁ W Y₂).inv ≫ h₁ ▷ Y₂ ≫ (α_ W Y₁ Y₂).hom)
      = (α_ A₁ A₂ W).hom ≫ (i₁ ⊗ₘ ((i₂ ⊗ₘ 𝟙 W) ≫ h₂)) ≫ (α_ Y₁ W Y₂).inv ≫ h₁ ▷ Y₂ ≫
          (α_ W Y₁ Y₂).hom := by
        rw [← tensorHom_id, associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          Category.comp_id]
    _ = (α_ A₁ A₂ W).hom ≫ (𝟙 A₁ ⊗ₘ k₂) ≫ ((i₁ ⊗ₘ (𝟙 W ⊗ₘ i₂)) ≫ (α_ Y₁ W Y₂).inv) ≫ h₁ ▷ Y₂ ≫
          (α_ W Y₁ Y₂).hom := by
        rw [r₂]
        simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = (α_ A₁ A₂ W).hom ≫ (𝟙 A₁ ⊗ₘ k₂) ≫ (α_ A₁ W A₂).inv ≫ (((i₁ ⊗ₘ 𝟙 W) ≫ h₁) ⊗ₘ i₂) ≫
          (α_ W Y₁ Y₂).hom := by
        rw [associator_inv_naturality, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          Category.comp_id]
    _ = ((α_ A₁ A₂ W).hom ≫ A₁ ◁ k₂ ≫ (α_ A₁ W A₂).inv ≫ k₁ ▷ A₂ ≫ (α_ W A₁ A₂).hom) ≫ W ◁ (i₁ ⊗ₘ i₂) := by
        rw [r₁, show ((k₁ ≫ (𝟙 W ⊗ₘ i₁)) ⊗ₘ i₂) = (k₁ ▷ A₂) ≫ ((𝟙 W ⊗ₘ i₁) ⊗ₘ i₂) by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]]
        simp only [Category.assoc]
        rw [associator_naturality]
        simp only [id_tensorHom]

end Cable

section CupSum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {D : Λ → C} {d : MonoidalDagger C} {Z : CentralLetters D d}

/-- **A sum of realized cups placed in summands is central** for a half-braiding that restricts on the summands to
the half-braidings of the realized ranges. -/
theorem cupSum_central {Y : TargetRanges d} (hY : HalfBraiding (DaggerKaroubi.monoidalDagger d) Y) {m : ℕ}
    (X X' : Fin m → CentralRanges Z) (f : ∀ k, 𝟙_ (CentralRanges Z) ⟶ X k ⊗ X' k)
    (i : ∀ k, realizeObj Z (X k) ⟶ Y) (i' : ∀ k, realizeObj Z (X' k) ⟶ Y)
    (r : ∀ k W, i k ▷ W ≫ hY.hb W = (rangeHalfBraiding (X k)).hb W ≫ W ◁ i k)
    (r' : ∀ k W, i' k ▷ W ≫ hY.hb W = (rangeHalfBraiding (X' k)).hb W ≫ W ◁ i' k) (W : TargetRanges d) :
    (∑ k, realize (f k) ≫ (i k ⊗ₘ i' k)) ▷ W ≫
        ((α_ Y Y W).hom ≫ Y ◁ hY.hb W ≫ (α_ Y W Y).inv ≫ hY.hb W ▷ Y ≫ (α_ W Y Y).hom) =
      ((λ_ W).hom ≫ (ρ_ W).inv) ≫ W ◁ (∑ k, realize (f k) ≫ (i k ⊗ₘ i' k)) := by
  rw [sum_whiskerRight, Preadditive.sum_comp, whiskerLeft_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [comp_whiskerRight, Category.assoc,
    cable_restrict (i k) (i' k) _ _ _ _ (r k W) (r' k W), ← rangeHalfBraiding_tensor, ← Category.assoc,
    realize_hb_natural, rangeHalfBraiding_unit, Category.assoc, ← whiskerLeft_comp]

end CupSum

section SumWire

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {D : Λ → C} {d : MonoidalDagger C}

local notation "dK" => DaggerKaroubi.monoidalDagger d

namespace PairSetup

variable (U : PairSetup d D)

/-- **The cups of a central letter and its conjugate** as a conjugate pair of ranges of central words. -/
def letterPairC (a : Λ) :
    ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger U.Z)) (U.letterObj a) :=
  letI := letterPairing U.Q a
  inclPair (d := centralDagger U.Z)
    (ConjugatePair.ofExactPairing (d := centralDagger U.Z) (X := cw (.letter a)) (cw (.letter (U.Q.conj a))))

theorem letterPairC_dual (a : Λ) : (U.letterPairC a).dual = U.letterObj (U.Q.conj a) := rfl

variable {Ι : Type} [Fintype Ι] (lt : Ι → Λ) (σ : Ι ≃ Ι) (hσ : ∀ i, lt (σ i) = U.Q.conj (lt i))
  (sums : HasOrthSums d)

/-- The realized letters of the sum wire. -/
abbrev sumSummand (k : Fin (Fintype.card Ι)) : TargetRanges d :=
  realizeObj U.Z (U.letterObj (lt ((Fintype.equivFin Ι).symm k)))

include sums in
theorem exists_sumWire : ∃ S : TargetRanges d, Nonempty (OrthDecomp dK S _ (U.sumSummand lt)) :=
  range_has_orth_sums sums _ _

/-- **The sum wire** `Y`: the orthogonal sum of the realized letters. -/
def sumWire : TargetRanges d := (U.exists_sumWire lt sums).choose

/-- The decomposition of the sum wire into the realized letters. -/
def sumDecomp : OrthDecomp dK (U.sumWire lt sums) _ (U.sumSummand lt) :=
  (U.exists_sumWire lt sums).choose_spec.some

/-- The passage of the sum wire: the passages of the letters, summed. -/
def sumHb : HalfBraiding dK (U.sumWire lt sums) :=
  HalfBraiding.ofDecomp (U.sumDecomp lt sums)
    (fun k => rangeHalfBraiding (U.letterObj (lt ((Fintype.equivFin Ι).symm k))))

/-- **The sum wire is a central letter.** -/
def sumLetters : CentralLetters (fun _ : Unit => U.sumWire lt sums) dK where
  hb _ := (U.sumHb lt sums).hb
  natural _ _ _ f := (U.sumHb lt sums).natural f
  tensor _ Y Y' := (U.sumHb lt sums).tensor Y Y'
  unit _ := (U.sumHb lt sums).unit
  unitary _ Y := (U.sumHb lt sums).unitary Y
  unitary' _ Y := (U.sumHb lt sums).unitary' Y
  symm _ _ := ofDecomp_symm _ _ _ _ fun _ _ => realize_symm _ _

/-- The permutation of the summands carrying a letter to its conjugate. -/
def sumPerm : Fin (Fintype.card Ι) ≃ Fin (Fintype.card Ι) :=
  (Fintype.equivFin Ι).symm.trans (σ.trans (Fintype.equivFin Ι))

include hσ in
theorem sumPerm_conj (k : Fin (Fintype.card Ι)) :
    U.Q.conj (lt ((Fintype.equivFin Ι).symm k)) = lt ((Fintype.equivFin Ι).symm (sumPerm σ k)) := by
  simp [sumPerm, hσ]

/-- An equality of letters as an equality of realized letters. -/
theorem letterReal_eq {x y : Λ} (h : x = y) : realizeObj U.Z (U.letterObj x) = realizeObj U.Z (U.letterObj y) :=
  congrArg (fun z => realizeObj U.Z (U.letterObj z)) h

theorem eqToHom_letter_hb {x y : Λ} (h : x = y) (W : TargetRanges d) :
    eqToHom (U.letterReal_eq h) ▷ W ≫ (rangeHalfBraiding (U.letterObj y)).hb W =
      (rangeHalfBraiding (U.letterObj x)).hb W ≫ W ◁ eqToHom (U.letterReal_eq h) := by
  subst h
  simp

/-- The decomposition of the sum wire into the realized conjugate letters. -/
def sumDecompBar :
    OrthDecomp dK (U.sumWire lt sums) _
      (fun k => realizeObj U.Z (U.letterObj (U.Q.conj (lt ((Fintype.equivFin Ι).symm k))))) where
  ι k := eqToHom (U.letterReal_eq (U.sumPerm_conj lt σ hσ k)) ≫ (U.sumDecomp lt sums).ι (sumPerm σ k)
  iso k := by
    rw [(dK).adjoint_comp, adjoint_eqToHom, Category.assoc, ← Category.assoc ((U.sumDecomp lt sums).ι _),
      (U.sumDecomp lt sums).iso, Category.id_comp, eqToHom_trans, eqToHom_refl]
  orth j k h := by
    rw [(dK).adjoint_comp, adjoint_eqToHom, Category.assoc, ← Category.assoc ((U.sumDecomp lt sums).ι _),
      (U.sumDecomp lt sums).orth _ _ ((sumPerm σ).injective.ne h)]
    simp
  total := by
    have e : ∀ k, (dK).adjoint (eqToHom (U.letterReal_eq (U.sumPerm_conj lt σ hσ k)) ≫
        (U.sumDecomp lt sums).ι (sumPerm σ k)) ≫ eqToHom (U.letterReal_eq (U.sumPerm_conj lt σ hσ k)) ≫
        (U.sumDecomp lt sums).ι (sumPerm σ k) =
        (dK).adjoint ((U.sumDecomp lt sums).ι (sumPerm σ k)) ≫ (U.sumDecomp lt sums).ι (sumPerm σ k) := by
      intro k
      rw [(dK).adjoint_comp, adjoint_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    simp only [e]
    rw [Equiv.sum_comp (sumPerm σ) (fun j => (dK).adjoint ((U.sumDecomp lt sums).ι j) ≫ (U.sumDecomp lt sums).ι j)]
    exact (U.sumDecomp lt sums).total

/-- **The cups of the sum wire**, dual to itself: the direct sum of the realized cups of the letters. -/
def sumPair : ConjugatePair dK (U.sumWire lt sums) :=
  ConjugatePair.directSum (fun k => realizePair (U.letterPairC (lt ((Fintype.equivFin Ι).symm k))))
    (U.sumDecomp lt sums) (U.sumDecompBar lt σ hσ sums)

theorem sumPair_dual : (U.sumPair lt σ hσ sums).dual = U.sumWire lt sums := rfl

theorem sumDecomp_restrict (k : Fin (Fintype.card Ι)) (W : TargetRanges d) :
    (U.sumDecomp lt sums).ι k ▷ W ≫ (U.sumHb lt sums).hb W =
      (rangeHalfBraiding (U.letterObj (lt ((Fintype.equivFin Ι).symm k)))).hb W ≫ W ◁ (U.sumDecomp lt sums).ι k :=
  ofDecomp_restrict _ _ k W

theorem sumDecompBar_restrict (k : Fin (Fintype.card Ι)) (W : TargetRanges d) :
    (U.sumDecompBar lt σ hσ sums).ι k ▷ W ≫ (U.sumHb lt sums).hb W =
      (rangeHalfBraiding (U.letterPairC (lt ((Fintype.equivFin Ι).symm k))).dual).hb W ≫
        W ◁ (U.sumDecompBar lt σ hσ sums).ι k := by
  change (eqToHom _ ≫ (U.sumDecomp lt sums).ι (sumPerm σ k)) ▷ W ≫ _ = _
  rw [comp_whiskerRight, Category.assoc, U.sumDecomp_restrict, ← Category.assoc,
    U.eqToHom_letter_hb (U.sumPerm_conj lt σ hσ k), Category.assoc, ← whiskerLeft_comp]
  rfl

theorem sumPair_s_central :
    IsCentral (U.sumLetters lt sums) (U := .empty) (W := .tensor (.letter ()) (.letter ()))
      (U.sumPair lt σ hσ sums).s := fun W =>
  cupSum_central (U.sumHb lt sums) _ _ (fun k => (U.letterPairC (lt ((Fintype.equivFin Ι).symm k))).s)
    _ _ (U.sumDecomp_restrict lt sums) (U.sumDecompBar_restrict lt σ hσ sums) W

theorem sumPair_r_central :
    IsCentral (U.sumLetters lt sums) (U := .empty) (W := .tensor (.letter ()) (.letter ()))
      (U.sumPair lt σ hσ sums).r := fun W =>
  cupSum_central (U.sumHb lt sums) _ _ (fun k => (U.letterPairC (lt ((Fintype.equivFin Ι).symm k))).r)
    _ _ (U.sumDecompBar_restrict lt σ hσ sums) (U.sumDecomp_restrict lt sums) W

/-- **The sum wire is dual to itself by central cups.** -/
def sumDuals : CentralDuals (U.sumLetters lt sums) where
  conj _ := ()
  coev _ := (U.sumPair lt σ hσ sums).s
  ev _ := (dK).adjoint (U.sumPair lt σ hσ sums).r
  coev_central _ := U.sumPair_s_central lt σ hσ sums
  ev_central _ := isCentral_adjoint (U.sumPair_r_central lt σ hσ sums)
  zig _ := (U.sumPair lt σ hσ sums).zig
  zag _ := (U.sumPair lt σ hσ sums).zag

variable (hcu : ∀ f : 𝟙_ (TargetRanges d) ⟶ 𝟙_ (TargetRanges d), IsCentralUnit f → ∃ c : ℂ, f = c • 𝟙 _)

include U in
theorem targetUnit_ne : 𝟙 (𝟙_ (TargetRanges d)) ≠ 0 := fun h => U.ne (by
  have e := congrArg (fun k : 𝟙_ (TargetRanges d) ⟶ 𝟙_ (TargetRanges d) => k.hom.f) h
  exact e)

/-- **The scalar calculus of the sum wire**: the ranges of the strings of the self-dual sum wire. -/
def sumSetup : PairSetup dK (fun _ : Unit => U.sumWire lt sums) where
  Z := U.sumLetters lt sums
  Q := U.sumDuals lt σ hσ sums
  rows X := rangeRowState X (U.rows X.obj.X)
  fin := Fibres.range_finiteDimensional _ U.fin
  ne := U.targetUnit_ne
  hcu f hf := hcu f (isCentralUnit_of_crossing hf)

open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Detectors.Retracts in
/-- **The sum wire has signed coordinates** (Theorem 13.32 for the scalar calculus of the sum wire): a unitary super
fibre of the ranges of its strings whose parity reads the parity projection, `1 - 2 parity`; the cups exchanged by
the symmetry are even, the even part `Y⁺` of the sum wire is even and its odd part `Y⁻` is odd. -/
theorem exists_sumWire_signedCoordinates :
    letI := (U.sumSetup lt σ hσ sums hcu).rigid
    ∃ ω : UnitarySuperFibre (CentralRanges (U.sumSetup lt σ hσ sums hcu).Z)
        (DaggerKaroubi.monoidalDagger (centralDagger (U.sumSetup lt σ hσ sums hcu).Z)),
      (∀ X, ω.γ X = ω.map (𝟙 X - (2 : ℂ) • (U.sumSetup lt σ hσ sums hcu).setting.parity X)) ∧
      (∀ (X : CentralRanges (U.sumSetup lt σ hσ sums hcu).Z)
        (P : ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger (U.sumSetup lt σ hσ sums hcu).Z)) X),
        P.r ≫ (β_ P.dual X).hom = P.s → ω.γ X = 1) ∧
      ω.γ ((U.sumSetup lt σ hσ sums hcu).posObj ()) = 1 ∧ ω.γ ((U.sumSetup lt σ hσ sums hcu).negObj ()) = -1 := by
  let V := U.sumSetup lt σ hσ sums hcu
  let _ : RightRigidCategory (CentralWords V.Z) := centralRigid V.Q
  let _ : RightRigidCategory (CentralRanges V.Z) := V.rigid
  have : IsIdempotentComplete (CentralRanges V.Z) :=
    daggerKaroubi_isIdempotentComplete (centralDagger V.Z) (centralRowState _ V.rows)
      (fun X => central_finiteDimensional V.fin X X)
  have hgen : SimpleRetracts (V.letterObj ()) :=
    simpleRetracts_of_letters V.Z (V0 := V.letterObj ()) fun _ => ⟨1, (λ_ _).inv, (λ_ _).hom, Iso.inv_hom_id _⟩
  obtain ⟨ω, hω, hex⟩ := exists_unitarySuperFibre_of_setting V.setting
    (fun X Y => Fibres.range_finiteDimensional _ (central_finiteDimensional V.fin) X Y) _ hgen
  exact ⟨ω, hω, hex, UnitarySuperFibre.gamma_of_parity_zero V.setting ω hω (V.parity_posObj ()),
    UnitarySuperFibre.gamma_of_plus_zero V.setting ω hω (V.plus_negObj ())⟩

include σ hσ sums hcu in
open SymPlGH.Evaluation.Symmetric in
/-- **The sum of the letters and their conjugates has signed coordinates** (Theorem 13.32): it is the orthogonal sum
`Y` of the realized letters, with the summed passages and dual to itself by central cups; the ranges of its strings
form a scalar calculus with a unitary super fibre `ω` reading the parity projection as `(1 - γ)/2`; `Y` is the
orthogonal sum of its even part `Y⁺`, on which `γ = 1`, and its odd part `Y⁻`, on which `γ = -1`; and every wire
whose cups are exchanged by the passage is even. -/
theorem exists_sumWire_signed :
    ∃ (Y : TargetRanges d)
      (OY : OrthDecomp dK Y (Fintype.card Ι)
        (fun k => realizeObj U.Z (U.letterObj (lt ((Fintype.equivFin Ι).symm k)))))
      (V : PairSetup dK (fun _ : Unit => Y)),
      (∀ k W, OY.ι k ▷ W ≫ V.Z.hb () W =
        (rangeHalfBraiding (U.letterObj (lt ((Fintype.equivFin Ι).symm k)))).hb W ≫ W ◁ OY.ι k) ∧
      letI := V.rigid
      ∃ ω : UnitarySuperFibre (CentralRanges V.Z) (DaggerKaroubi.monoidalDagger (centralDagger V.Z)),
        (∀ X, ω.map (V.setting.parity X) = (1 / 2 : ℂ) • (1 - ω.γ X)) ∧
        (∀ X, ω.map (V.setting.plus X) = (1 / 2 : ℂ) • (1 + ω.γ X)) ∧
        (∀ (X : CentralRanges V.Z) (P : ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger V.Z)) X),
          P.r ≫ (β_ P.dual X).hom = P.s → ω.γ X = 1) ∧
        V.setting.plus (V.letterObj ()) + V.setting.parity (V.letterObj ()) = 𝟙 _ ∧
        ω.γ (V.posObj ()) = 1 ∧ ω.γ (V.negObj ()) = -1 := by
  let V := U.sumSetup lt σ hσ sums hcu
  let _ : RightRigidCategory (CentralWords V.Z) := centralRigid V.Q
  let _ : RightRigidCategory (CentralRanges V.Z) := V.rigid
  have : IsIdempotentComplete (CentralRanges V.Z) :=
    daggerKaroubi_isIdempotentComplete (centralDagger V.Z) (centralRowState _ V.rows)
      (fun X => central_finiteDimensional V.fin X X)
  obtain ⟨ω, hω, hex, hp, hn⟩ := U.exists_sumWire_signedCoordinates lt σ hσ sums hcu
  exact ⟨U.sumWire lt sums, U.sumDecomp lt sums, V, U.sumDecomp_restrict lt sums, ω,
    UnitarySuperFibre.map_parity V.setting ω hω, UnitarySuperFibre.map_plus V.setting ω hω, hex,
    V.setting.plus_add_parity _, hp, hn⟩

end PairSetup

/-- **The scalars of the self-adjoint ranges** are those of the base: if every endomorphism of the unit commuting
with every wire on both sides is a number, so is every such endomorphism of the unit range. -/
theorem targetUnit_scalar (hC : ∀ g : 𝟙_ C ⟶ 𝟙_ C, IsCentralUnit g → ∃ a : ℂ, g = a • 𝟙 _)
    (f : 𝟙_ (TargetRanges d) ⟶ 𝟙_ (TargetRanges d)) (hf : IsCentralUnit f) : ∃ a : ℂ, f = a • 𝟙 _ := by
  obtain ⟨a, ha⟩ := hC f.hom.f (fun Y => by
    have e := congrArg (fun k : incl d Y ⟶ incl d Y => k.hom.f) (hf (incl d Y))
    change (𝟙 Y ≫ (λ_ Y).inv) ≫ (f.hom.f ⊗ₘ 𝟙 Y) ≫ ((𝟙 (𝟙_ C) ⊗ₘ 𝟙 Y) ≫ (λ_ Y).hom) =
      (𝟙 Y ≫ (ρ_ Y).inv) ≫ (𝟙 Y ⊗ₘ f.hom.f) ≫ ((𝟙 Y ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ Y).hom) at e
    simp only [Category.id_comp, tensorHom_id, id_tensorHom] at e
    erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp] at e
    exact e)
  exact ⟨a, by apply ObjectProperty.hom_ext; apply Karoubi.hom_ext; exact ha⟩

end SumWire

end SymPlGH.Decision.Spaces.Pair
