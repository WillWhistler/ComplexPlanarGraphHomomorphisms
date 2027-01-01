module

public import SymPlGH.Evaluation.Odd.Fine.CutVacuumDuals
public import SymPlGH.Evaluation.Odd.Detectors.CentralReduction
public import SymPlGH.Evaluation.Odd.Detectors.RangeRetracts
public import SymPlGH.Decision.Spaces.Pair.SimpleUnits
public import SymPlGH.Decision.Spaces.Pair.Letter
public import SymPlGH.Tensor.Symmetry.SymmetryInputPowers
public import SymPlGH.Tensor.Symmetry.ProjectionSplitting

/-!
# The super fibre functor of the vacuum ranges of a cut (Lemma 15.17)

Lemma 15.17 (on every simple component of the endomorphisms of the unit, the
symmetric family has a simple unit and positive conjugates, and its dimensions are ordinary
dimensions. Theorem 13.32 gives a faithful symmetric *-functor `ω` into super Hilbert spaces),
Section 44 (the natural category `Tc` and its simple-unit corners), Lemma 43.6
(the pair criterion), Theorem 13.32 (a countable list generating on objects, allowing duals, sums and ranges).

For the crossings `Cr` of a cut, the symmetric family of Lemma 15.17 is formed on the vacuum ranges of
the two strands (`CutCrossings.detectorRanges`):

* `CutCrossings.tc_unit_scalar`, `simpleUnit_one`: the closed arrows of the natural component `Tc` are
  scalars (the closed arrows natural for both strands, Lemma 15.16), so its unit is a simple unit and no
  corner is needed;
* `CutCrossings.vacuumPairSetup`: the vacuum ranges with their restricted passages, their self-duality by
  the strand cups (`CutCrossings.vacuumDuals`), the functionals and finite dimension of the ambient and the
  scalar closed arrows form the data of the pair criterion; the ranges of central words in the vacuum
  ranges are then a symmetric, right rigid, positive dagger category with simple unit;
* `CutCrossings.vacUnit`: the unit of a strand is a central point of its vacuum range (the unit flip), and
  it is nonzero; normalized, it splits off the vacuum range;
* `CutCrossings.vacuum_simpleRetracts`: each vacuum range is a retract of the vacuum word `B_R B_L` through
  the normalized unit of the other strand, so the vacuum word generates the family;
* `CutCrossings.exists_vacuumFibre`: **the unitary super fibre `ω` of the vacuum ranges** Lemma 15.17,
  Theorem 13.32.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Idempotents SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres SymPlGH.CompactOpening
  SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion SymPlGH.Tensor.Symmetry SymPlGH.Evaluation.Odd.Detectors.Retracts

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

/-- The unit of a strand is nonzero: a zero unit would make the strand, and its vacuum projection, zero. -/
theorem CutVacua.strandUnit_ne_zero (K : CutVacua D) (p : Bool) : (K.strand p).A.unit ≠ 0 := by
  intro h
  apply (K.strand p).ne_zero
  have h2 : 𝟙 (K.strand p).A.obj = 0 := by
    rw [← (K.strand p).A.unit_mul, h, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
      Limits.comp_zero]
  rw [← Category.comp_id (K.strand p).P, h2, Limits.comp_zero]

/-- **The unit object of a cut is nonzero**: a zero unit object would make every object zero, the strands
and their vacuum projections included. -/
theorem CutVacua.unit_ne_zero (K : CutVacua D) : 𝟙 (𝟙_ C) ≠ 0 := by
  intro h
  apply (K.strand true).ne_zero
  have h2 : 𝟙 (K.strand true).A.obj = 0 :=
    calc 𝟙 (K.strand true).A.obj
        = (λ_ (K.strand true).A.obj).inv ≫ (𝟙 (𝟙_ C) ▷ (K.strand true).A.obj) ≫
            (λ_ (K.strand true).A.obj).hom := by
          rw [id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
      _ = 0 := by rw [h, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]
  rw [← Category.comp_id (K.strand true).P, h2, Limits.comp_zero]

namespace VacuumCrossings

variable {K : CutVacua D} (Cr : VacuumCrossings K)

/-- **The closed arrows of the self-adjoint ranges of the natural component are scalars.** -/
theorem karoubi_unit_scalar
    (f : 𝟙_ (DaggerKaroubi (tcDagger Cr.Xs Cr.gens).toComplexDagger) ⟶
      𝟙_ (DaggerKaroubi (tcDagger Cr.Xs Cr.gens).toComplexDagger)) :
    ∃ a : ℂ, f = a • 𝟙 _ := by
  obtain ⟨a, ha⟩ := Cr.scalar (rangeUnd f) fun p => DetectorRanges.natural_und f p
  exact ⟨a, DetectorRanges.und_injective ha⟩

/-- **The data of the pair criterion on the vacuum ranges of a cut** (Lemma 15.17, Lemma 43.6,
Section 44): the vacuum ranges with their restricted passages, their self-duality by the strand cups, the
functionals and finite dimension of the ambient, and the scalar closed arrows. -/
def vacuumPairSetup (rows : ∀ X : C, D.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) :
    PairSetup (DaggerKaroubi.monoidalDagger (tcDagger Cr.Xs Cr.gens)) Cr.detectorRanges.letter where
  Z := Cr.detectorRanges.tcRangeCentralLetters
  Q := Cr.vacuumDuals
  rows X := rangeRowState X (tcRowState rows X.obj.X)
  fin X Y := range_finiteDimensional _ (tc_finiteDimensional fin) X Y
  ne h := tc_unit_ne_zero (Xs := Cr.Xs) (gens := Cr.gens) K.unit_ne_zero
    (congrArg (fun f => DaggerKaroubi.underlying (tcDagger Cr.Xs Cr.gens).toComplexDagger f) h)
  hcu f _ := Cr.karoubi_unit_scalar f

/-! ### The units of the vacuum ranges and generation by the vacuum word -/

/-- The unit of a strand as an arrow of the natural component. -/
def tcUnit (p : Bool) : 𝟙_ (NaturalComponent Cr.Xs Cr.gens) ⟶ Cr.detectorRanges.tcObjOf p :=
  ObjectProperty.homMk ⟨Cr.dunit p, fun x => Cr.natUnit x p⟩

/-- **The unit of a strand on its vacuum range**, an arrow of the self-adjoint ranges of `Tc`. -/
def vacUnit (p : Bool) :
    𝟙_ (DaggerKaroubi (tcDagger Cr.Xs Cr.gens).toComplexDagger) ⟶ Cr.detectorRanges.letter p :=
  ObjectProperty.homMk ⟨Cr.tcUnit p ≫ Cr.detectorRanges.tcProj p, by
    change 𝟙 _ ≫ (Cr.tcUnit p ≫ Cr.detectorRanges.tcProj p) ≫ Cr.detectorRanges.tcProj p = _
    rw [Category.id_comp, Category.assoc, Cr.detectorRanges.tcProj_idem]
    rfl⟩

/-- The underlying vacuum unit is the detector unit. -/
theorem und_vacUnit (p : Bool) : rangeUnd (Cr.vacUnit p) = Cr.dunit p := by
  change Cr.dunit p ≫ Cr.detectorRanges.proj p = _
  exact (K.strand p).unit_vac

/-- **The unit of a strand passes every object literally**: its vacuum point is central (the unit flip
and the vacuum covariance of the passing slot, Lemma 15.16). -/
theorem vacUnit_central (p : Bool) :
    IsCentral Cr.detectorRanges.tcRangeCentralLetters (U := .empty) (W := .letter p) (Cr.vacUnit p) := by
  refine Cr.detectorRanges.isCentral_of_ambient _ fun T => ?_
  rw [Cr.und_vacUnit p]
  change Cr.dunit p ▷ T ≫ (Cr.Xs p).pass T = ((λ_ T).hom ≫ (ρ_ T).inv) ≫ T ◁ Cr.dunit p
  rw [Category.assoc]
  exact Cr.unit_pass p T

/-- The vacuum units are nonzero. -/
theorem vacUnit_ne_zero (p : Bool) : Cr.vacUnit p ≠ 0 := by
  intro h
  apply K.strandUnit_ne_zero p
  have e := Cr.und_vacUnit p
  rw [h] at e
  exact e.symm.trans rfl

/-- **The normalized unit of a vacuum range splits off** (the unit has an invertible scalar norm). -/
theorem exists_vacUnit_split (rows : ∀ X : C, D.toComplexDagger.RowState X) (p : Bool) :
    ∃ w : Cr.detectorRanges.letter p ⟶ 𝟙_ (DaggerKaroubi (tcDagger Cr.Xs Cr.gens).toComplexDagger),
      IsCentral Cr.detectorRanges.tcRangeCentralLetters (U := .letter p) (W := .empty) w ∧
      Cr.vacUnit p ≫ w = 𝟙 _ := by
  let dK := DaggerKaroubi.monoidalDagger (tcDagger Cr.Xs Cr.gens)
  obtain ⟨c, hc⟩ := Cr.karoubi_unit_scalar (Cr.vacUnit p ≫ dK.adjoint (Cr.vacUnit p))
  have hc0 : c ≠ 0 := by
    intro c0
    apply Cr.vacUnit_ne_zero p
    apply (rangeRowState _ (tcRowState rows _)).faithful _ _
    change (rangeRowState _ (tcRowState rows _)).functional (Cr.vacUnit p ≫ dK.adjoint (Cr.vacUnit p)) = 0
    rw [hc, c0, zero_smul, map_zero]
  refine ⟨c⁻¹ • dK.adjoint (Cr.vacUnit p), isCentral_smul _ (isCentral_adjoint (Cr.vacUnit_central p)), ?_⟩
  rw [Linear.comp_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- The vacuum word `B_R B_L`. -/
abbrev vacWord : Word Bool := .tensor (.letter true) (.letter false)

/-- **Each vacuum range is a retract of a power of the vacuum word**, through the normalized unit of the
other strand. -/
theorem letter_isPowerRetract (rows : ∀ X : C, D.toComplexDagger.RowState X) (p : Bool) :
    IsPowerRetract (wordRange Cr.detectorRanges.tcRangeCentralLetters vacWord)
      (wordRange Cr.detectorRanges.tcRangeCentralLetters (.letter p)) := by
  let dK := DaggerKaroubi.monoidalDagger (tcDagger Cr.Xs Cr.gens)
  have self : IsPowerRetract (wordRange Cr.detectorRanges.tcRangeCentralLetters vacWord)
      (wordRange Cr.detectorRanges.tcRangeCentralLetters vacWord) :=
    ⟨1, (λ_ _).inv, (λ_ _).hom, Iso.inv_hom_id _⟩
  have hρ : ∀ U : Word Bool, IsCentral Cr.detectorRanges.tcRangeCentralLetters (U := U) (W := .tensor U .empty)
      (ρ_ (real Cr.detectorRanges.letter U)).inv := fun U => by
    have h := isCentral_adjoint (d := dK) (isCentral_rightUnitor (Z := Cr.detectorRanges.tcRangeCentralLetters) U)
    rwa [dK.adjoint_rightUnitor] at h
  have hlu : ∀ U : Word Bool, IsCentral Cr.detectorRanges.tcRangeCentralLetters (U := U) (W := .tensor .empty U)
      (λ_ (real Cr.detectorRanges.letter U)).inv := fun U => by
    have h := isCentral_adjoint (d := dK) (isCentral_leftUnitor (Z := Cr.detectorRanges.tcRangeCentralLetters) U)
    rwa [dK.adjoint_leftUnitor] at h
  cases p
  · -- `B_L` through the unit of `B_R` on the left
    obtain ⟨w, hw, hvw⟩ := Cr.exists_vacUnit_split rows true
    obtain ⟨i', p', h'⟩ := fullRange_retract Cr.detectorRanges.tcRangeCentralLetters (U := .letter false)
      (W := vacWord)
      ((λ_ (real Cr.detectorRanges.letter (.letter false))).inv ≫
        (Cr.vacUnit true ▷ real Cr.detectorRanges.letter (.letter false)))
      ((w ▷ real Cr.detectorRanges.letter (.letter false)) ≫ (λ_ (real Cr.detectorRanges.letter (.letter false))).hom)
      (isCentral_comp (U := .letter false) (W := .tensor .empty (.letter false)) (X := vacWord)
        (hlu (.letter false)) (isCentral_whiskerRight (Cr.vacUnit_central true) (.letter false)))
      (isCentral_comp (U := vacWord) (W := .tensor .empty (.letter false)) (X := .letter false)
        (isCentral_whiskerRight hw (.letter false)) (isCentral_leftUnitor (.letter false)))
      (by rw [Category.assoc, ← Category.assoc (Cr.vacUnit true ▷ _), ← comp_whiskerRight, hvw,
        id_whiskerRight, Category.id_comp, Iso.inv_hom_id])
    exact IsPowerRetract.of_retract i' p' h' self
  · -- `B_R` through the unit of `B_L` on the right
    obtain ⟨w, hw, hvw⟩ := Cr.exists_vacUnit_split rows false
    obtain ⟨i', p', h'⟩ := fullRange_retract Cr.detectorRanges.tcRangeCentralLetters (U := .letter true)
      (W := vacWord)
      ((ρ_ (real Cr.detectorRanges.letter (.letter true))).inv ≫
        (real Cr.detectorRanges.letter (.letter true) ◁ Cr.vacUnit false))
      ((real Cr.detectorRanges.letter (.letter true) ◁ w) ≫ (ρ_ (real Cr.detectorRanges.letter (.letter true))).hom)
      (isCentral_comp (U := .letter true) (W := .tensor (.letter true) .empty) (X := vacWord)
        (hρ (.letter true)) (isCentral_whiskerLeft (.letter true) (Cr.vacUnit_central false)))
      (isCentral_comp (U := vacWord) (W := .tensor (.letter true) .empty) (X := .letter true)
        (isCentral_whiskerLeft (.letter true) hw) (isCentral_rightUnitor (.letter true)))
      (by rw [Category.assoc, ← Category.assoc (_ ◁ Cr.vacUnit false), ← MonoidalCategory.whiskerLeft_comp,
        hvw, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id])
    exact IsPowerRetract.of_retract i' p' h' self

/-- **The vacuum word generates the symmetric family of the vacuum ranges**: every scalar simple range
has a nonzero arrow into a power of it Theorem 13.32. -/
theorem vacuum_simpleRetracts (rows : ∀ X : C, D.toComplexDagger.RowState X) :
    SimpleRetracts (wordRange Cr.detectorRanges.tcRangeCentralLetters vacWord) :=
  simpleRetracts_of_letters _ fun p => Cr.letter_isPowerRetract rows p

/-- **The unitary super fibre of the vacuum ranges of a cut** Lemma 15.17, Theorem 13.32: a faithful
unitary symmetric functor of the ranges of central words in the vacuum ranges into super Hilbert spaces,
with ordinary positive bends. -/
theorem exists_vacuumFibre (rows : ∀ X : C, D.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) :
    Nonempty (UnitarySuperFibre (CentralRanges Cr.detectorRanges.tcRangeCentralLetters)
      (DaggerKaroubi.monoidalDagger (centralDagger Cr.detectorRanges.tcRangeCentralLetters))) := by
  let U := Cr.vacuumPairSetup rows fin
  let _ : RightRigidCategory (CentralWords Cr.detectorRanges.tcRangeCentralLetters) := centralRigid U.Q
  let _ : RightRigidCategory (CentralRanges Cr.detectorRanges.tcRangeCentralLetters) := U.rigid
  have : IsIdempotentComplete (CentralRanges Cr.detectorRanges.tcRangeCentralLetters) :=
    daggerKaroubi_isIdempotentComplete (centralDagger Cr.detectorRanges.tcRangeCentralLetters)
      (centralRowState _ U.rows) (fun X => central_finiteDimensional U.fin X X)
  obtain ⟨ω, -, -⟩ := exists_unitarySuperFibre_of_powers
    (DaggerKaroubi.monoidalDagger (centralDagger Cr.detectorRanges.tcRangeCentralLetters))
    U.setting.unitary U.setting.rows
    (fun X Y => Fibres.range_finiteDimensional _ (central_finiteDimensional U.fin) X Y) U.setting.unit
    (wordRange Cr.detectorRanges.tcRangeCentralLetters vacWord) (Cr.vacuum_simpleRetracts rows)
  exact ⟨ω⟩

end VacuumCrossings

namespace CutCrossings

variable {R : PositiveRead D} {K : CutStrands R} (Cr : CutCrossings K)

/-- **The unitary super fibre of the vacuum ranges of a cut** Lemma 15.17, Theorem 13.32, from its vacua. -/
theorem exists_vacuumFibre (rows : ∀ X : C, D.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) :
    Nonempty (UnitarySuperFibre (CentralRanges Cr.detectorRanges.tcRangeCentralLetters)
      (DaggerKaroubi.monoidalDagger (centralDagger Cr.detectorRanges.tcRangeCentralLetters))) :=
  Cr.toVacuum.exists_vacuumFibre rows fin

end CutCrossings

end SymPlGH.Evaluation.Odd.Fine
