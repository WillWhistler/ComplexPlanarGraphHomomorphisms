module

public import SymPlGH.Evaluation.Odd.Fine.CutVacuumFibre
public import SymPlGH.Evaluation.Odd.Structure.RangeFrobenius
public import SymPlGH.Evaluation.Symmetric.VacuumStandard

/-!
# The vacuum of each strand of a cut as a Frobenius algebra of the symmetric family (Lemma 15.16, Lemma 15.17)

Lemma 15.16 (`D_0` and `A_0` are special dagger Frobenius subalgebras, with the products
`s_R^(1/2) μ` and `s_L^(1/2) μ` restricted; the positions form a group with
the vacuum as zero, `Π_(a+b)` fixing the
split `S_ab`), Lemma 15.17 (the vacuum `B = C_0`, total-zero, special, in the symmetric
family with the super fibre functor `ω`).

For the crossings `Cr` of the vacua of a cut:

* `VacuumCrossings.tcStrand`: a strand as a Frobenius algebra of the natural component `Tc` (its product and unit are
  natural for both detectors);
* `VacuumCrossings.strandClosure`, `strandVacuum`: the vacuum projection is a closed projection (`VacuumStrand.closed`,
  the fusion of the positions, Lemma 15.16) with the restricted product special up to `s⁻¹` (the
  vacuum law), so the vacuum range is a special dagger Frobenius
  algebra of the self-adjoint ranges of `Tc`, with the product `s^(1/2) (Π_0 ⊗ Π_0) m Π_0` and the unit
  `s^(-1/2) η` (Lemma 15.16);
* `VacuumCrossings.strandVacuum_mul_central`, `strandVacuum_unit_central`: its product and unit pass every object
  through the cabled passages (the product law, the unit flip and the vacuum covariance of the passing slot);
* `VacuumCrossings.vacuumLetterAlgebra`: **the vacuum of each strand as a special dagger Frobenius algebra of the
  symmetric family** (the ranges of central words in the vacuum ranges).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Idempotents SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres SymPlGH.CompactOpening
  SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

namespace VacuumCrossings

variable {K : CutVacua D} (Cr : VacuumCrossings K)

/-! ### A strand as a Frobenius algebra of the natural component -/

/-- The product of a strand as an arrow of the natural component. -/
def tcMul (p : Bool) :
    Cr.detectorRanges.tcObjOf p ⊗ Cr.detectorRanges.tcObjOf p ⟶ Cr.detectorRanges.tcObjOf p :=
  ObjectProperty.homMk ⟨Cr.dmul p, fun x => Cr.natMul x p⟩

/-- **A strand as a Frobenius algebra of the natural component** (its product and unit are natural for both
detectors, Section 44). -/
def tcStrand (p : Bool) : FrobeniusAlgebra (tcDagger Cr.Xs Cr.gens) where
  obj := Cr.detectorRanges.tcObjOf p
  mul := Cr.tcMul p
  unit := Cr.tcUnit p
  mul_assoc := (tcObj Cr.Xs Cr.gens).ι.map_injective (WideSubcategory.hom_ext _ (K.strand p).A.mul_assoc)
  unit_mul := (tcObj Cr.Xs Cr.gens).ι.map_injective (WideSubcategory.hom_ext _ (K.strand p).A.unit_mul)
  mul_unit := (tcObj Cr.Xs Cr.gens).ι.map_injective (WideSubcategory.hom_ext _ (K.strand p).A.mul_unit)
  special := (tcObj Cr.Xs Cr.gens).ι.map_injective (WideSubcategory.hom_ext _ (K.strand p).A.special)
  frobenius := (tcObj Cr.Xs Cr.gens).ι.map_injective (WideSubcategory.hom_ext _ (K.strand p).A.frobenius)

/-- **The vacuum projection of a strand is a closed projection** of its Frobenius algebra in `Tc`, with the
restricted product special up to `s⁻¹` (Lemma 15.16). -/
theorem strandClosure (p : Bool) :
    RangeClosure (Cr.tcStrand p) (Cr.detectorRanges.tcProj p) (((K.strand p).s : ℝ))⁻¹ where
  idem := Cr.detectorRanges.tcProj_idem p
  sa := Cr.detectorRanges.tcProj_sa p
  closed := (tcObj Cr.Xs Cr.gens).ι.map_injective (WideSubcategory.hom_ext _ (K.strand p).closed)
  unit := (tcObj Cr.Xs Cr.gens).ι.map_injective (WideSubcategory.hom_ext _ (K.strand p).unit_vac)
  special := (tcObj Cr.Xs Cr.gens).ι.map_injective (WideSubcategory.hom_ext _ (by
    change D.adjoint (K.strand p).A.mul ≫ ((K.strand p).P ⊗ₘ (K.strand p).P) ≫ (K.strand p).A.mul =
        (((((K.strand p).s : ℝ))⁻¹ : ℝ) : ℂ) • (K.strand p).P
    rw [(K.strand p).vacuum]
    push_cast
    rfl))
  pos := inv_pos.mpr (Nat.cast_pos.mpr (K.strand p).s_pos)

/-- **The vacuum of a strand**: the special dagger Frobenius algebra on its vacuum range, with the product
`s^(1/2) (Π_0 ⊗ Π_0) m Π_0` and the unit `s^(-1/2) η` (Lemma 15.16). -/
def strandVacuum (p : Bool) : FrobeniusAlgebra (DaggerKaroubi.monoidalDagger (tcDagger Cr.Xs Cr.gens)) :=
  (Cr.strandClosure p).algebra

/-- The underlying multiplication of the strand vacuum is the scaled cut multiplication of the
    detector. -/
theorem und_strandVacuum_mul (p : Bool) :
    rangeUnd (Cr.strandVacuum p).mul =
      RangeClosure.k ((((K.strand p).s : ℝ))⁻¹) • ((Cr.detectorRanges.proj p ⊗ₘ Cr.detectorRanges.proj p) ≫
        Cr.dmul p ≫ Cr.detectorRanges.proj p) := rfl

/-- The underlying unit of the strand vacuum is the scaled detector unit. -/
theorem und_strandVacuum_unit (p : Bool) :
    rangeUnd (Cr.strandVacuum p).unit = RangeClosure.k' ((((K.strand p).s : ℝ))⁻¹) • Cr.dunit p := rfl

/-! ### The vacuum algebra of a strand passes every object -/

/-- The restricted product of a strand passes every object as the cable of its two inputs (the product law and
the vacuum covariance of the passing slot, Lemma 15.16). -/
theorem restrictedMul_pass (p : Bool) (T : C) :
    ((Cr.detectorRanges.proj p ⊗ₘ Cr.detectorRanges.proj p) ≫ Cr.dmul p ≫ Cr.detectorRanges.proj p) ▷ T ≫
        (Cr.Xs p).pass T =
      DetectorPassage.cablePass (Cr.Xs p) (Cr.Xs p) T ≫
        T ◁ ((Cr.detectorRanges.proj p ⊗ₘ Cr.detectorRanges.proj p) ≫ Cr.dmul p ≫ Cr.detectorRanges.proj p) := by
  have hP : Cr.detectorRanges.proj p ▷ T ≫ (Cr.Xs p).pass T =
      (Cr.Xs p).pass T ≫ T ◁ Cr.detectorRanges.proj p := Cr.flipVac p T
  have hm : Cr.dmul p ▷ T ≫ (Cr.Xs p).pass T =
      DetectorPassage.cablePass (Cr.Xs p) (Cr.Xs p) T ≫ T ◁ Cr.dmul p := Cr.flipMul p T
  have hPP : (Cr.detectorRanges.proj p ⊗ₘ Cr.detectorRanges.proj p) ▷ T ≫
      DetectorPassage.cablePass (Cr.Xs p) (Cr.Xs p) T =
        DetectorPassage.cablePass (Cr.Xs p) (Cr.Xs p) T ≫
          T ◁ (Cr.detectorRanges.proj p ⊗ₘ Cr.detectorRanges.proj p) :=
    Cr.detectorRanges.amb_proj_comm (.tensor (.letter p) (.letter p)) T
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hP, reassoc_of% hm, reassoc_of% hPP]

/-- The multiplication of the strand vacuum is central. -/
theorem strandVacuum_mul_central (p : Bool) :
    IsCentral Cr.detectorRanges.tcRangeCentralLetters (U := .tensor (.letter p) (.letter p)) (W := .letter p)
      (Cr.strandVacuum p).mul := by
  refine Cr.detectorRanges.isCentral_of_ambient _ fun T => ?_
  rw [Cr.und_strandVacuum_mul p]
  change (RangeClosure.k _ • _) ▷ T ≫ (Cr.Xs p).pass T =
    DetectorPassage.cablePass (Cr.Xs p) (Cr.Xs p) T ≫ T ◁ (RangeClosure.k _ • _)
  rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    Cr.restrictedMul_pass p T]

/-- The unit of the strand vacuum is central. -/
theorem strandVacuum_unit_central (p : Bool) :
    IsCentral Cr.detectorRanges.tcRangeCentralLetters (U := .empty) (W := .letter p) (Cr.strandVacuum p).unit := by
  refine Cr.detectorRanges.isCentral_of_ambient _ fun T => ?_
  rw [Cr.und_strandVacuum_unit p]
  change (RangeClosure.k' _ • Cr.dunit p) ▷ T ≫ (Cr.Xs p).pass T =
    ((λ_ T).hom ≫ (ρ_ T).inv) ≫ T ◁ (RangeClosure.k' _ • Cr.dunit p)
  rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    Cr.unit_pass p T, Category.assoc]

/-! ### The vacuum of a strand in the symmetric family -/

variable (rows : ∀ X : C, D.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))

/-- **The vacuum of a strand as a special dagger Frobenius algebra of the symmetric family**
(Lemmas 15.16 and 15.17): the product and the unit of the vacuum range, central, read on the range of the letter. -/
def vacuumLetterAlgebra (p : Bool) :
    FrobeniusAlgebra (DaggerKaroubi.monoidalDagger (centralDagger Cr.detectorRanges.tcRangeCentralLetters)) where
  obj := (Cr.vacuumPairSetup rows fin).letterObj p
  mul := (Cr.vacuumPairSetup rows fin).letterMul p (Cr.strandVacuum p).mul (Cr.strandVacuum_mul_central p)
  unit := (Cr.vacuumPairSetup rows fin).letterUnit p (Cr.strandVacuum p).unit (Cr.strandVacuum_unit_central p)
  mul_assoc := (Cr.vacuumPairSetup rows fin).letter_assoc p _ (Cr.strandVacuum_mul_central p) _
    (Cr.strandVacuum_unit_central p) (Cr.strandVacuum p).mul_assoc
  unit_mul := (Cr.vacuumPairSetup rows fin).letter_unitLeft p _ (Cr.strandVacuum_mul_central p) _
    (Cr.strandVacuum_unit_central p) (Cr.strandVacuum p).unit_mul
  mul_unit := (Cr.vacuumPairSetup rows fin).letter_unitRight p _ (Cr.strandVacuum_mul_central p) _
    (Cr.strandVacuum_unit_central p) (Cr.strandVacuum p).mul_unit
  special := (Cr.vacuumPairSetup rows fin).letter_special p _ (Cr.strandVacuum_mul_central p) _
    (Cr.strandVacuum_unit_central p) (Cr.strandVacuum p).special
  frobenius := (Cr.vacuumPairSetup rows fin).letter_frobenius p _ (Cr.strandVacuum_mul_central p) _
    (Cr.strandVacuum_unit_central p) (Cr.strandVacuum p).frobenius

end VacuumCrossings

end SymPlGH.Evaluation.Odd.Fine
