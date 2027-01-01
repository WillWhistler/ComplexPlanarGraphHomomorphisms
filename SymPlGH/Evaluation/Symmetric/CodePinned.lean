module

public import SymPlGH.Evaluation.Symmetric.PinPoint
public import SymPlGH.Evaluation.Symmetric.CodeOpenedPass
public import SymPlGH.Evaluation.Symmetric.CodePalette
public import SymPlGH.Evaluation.Symmetric.ComponentInputs
public import SymPlGH.Evaluation.Symmetric.ExtrasWords

/-!
# The grade reader pinned at an opened point is the opened projector

See Theorem 13.16 and Lemmas 17.6 and 17.27. In the first opening, the adjoint reader of the code
pinned at the opened point
`p_a` is the adjoint opened projector divided by `√d` (`openedProjector_adjoint_pin`). For a reading of an
alphabet with a code letter in the ranges with the extras whose reader `A → κ ⊗ A` is the adjoint reader of
the code range, carried by unitaries `u` of the strand and `v` of the code range, the reader pinned at the
opened point `i` in the extended opening is the image of that pin, conjugated by `u`
(`Extension.readingToOpened₂_pinned`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal

/-- The adjoint reader of the code in the first opening. -/
abbrev openedReaderAdj : K.openedStrand ⟶ (centralImage K.J).obj K.code ⊗ K.openedStrand :=
  (inclusion (centralImage K.J) K.fib).map (Φ.rangeDagger.adjoint K.reader)

set_option maxHeartbeats 1000000 in
/-- **The adjoint reader pinned at an opened point is the adjoint opened projector divided by `√d`.** -/
theorem openedProjector_adjoint_pin (d : ℕ) (a : K.Point) :
    K.openedDagger.adjoint (K.openedProjector d a) =
      ((Real.sqrt d : ℝ) : ℂ) • pin K.openedDagger K.openedReaderAdj (K.openedPoint a) := by
  have hP : K.openedProjector d a = ((Real.sqrt d : ℝ) : ℂ) • ((λ_ K.openedStrand).inv ≫
      ((K.openedPoint a : 𝟙_ K.Opened₁ ⟶ (show K.Opened₁ from (centralImage K.J).obj K.code)) ▷ K.openedStrand) ≫
        (inclusion (centralImage K.J) K.fib).map K.reader) := rfl
  have h2 := adjoint_point_read K.openedDagger (K := (show K.Opened₁ from (centralImage K.J).obj K.code))
    (W := K.openedStrand) (K.openedPoint a) ((inclusion (centralImage K.J) K.fib).map K.reader)
  have h3 : K.openedDagger.adjoint ((inclusion (centralImage K.J) K.fib).map K.reader) = K.openedReaderAdj :=
    K.daggerFibre.daggerOpened_source K.reader
  rw [hP]
  refine (adjoint_smul_eq K.openedDagger _ _).trans ?_
  rw [Complex.conj_ofReal]
  congr 1
  exact h2.trans (congrArg (fun m => pin K.openedDagger m (K.openedPoint a)) h3)

/-- The adjoint reader of the code range in the first opening. -/
abbrev openedRangeReaderAdj :
    K.openedStrand ⟶ K.codeRangeOpened ⊗ K.openedStrand :=
  (inclusion (centralImage K.J) K.fib).map (Φ.rangeDagger.adjoint (readerRange Φ Kin))

set_option maxHeartbeats 700000 in
/-- **The adjoint reader of the code range pinned at an opened point carried to the code range is the
adjoint reader of the code pinned at the opened point**: the code iso is unitary and carries the reader of the
code to the reader of the code range. -/
theorem pin_codeRange_point (a : K.Point) :
    pin K.openedDagger K.openedRangeReaderAdj
        (K.openedPoint a ≫ (inclusion (centralImage K.J) K.fib).map K.codeIso.hom) =
      pin K.openedDagger K.openedReaderAdj (K.openedPoint a) := by
  have hiso : K.openedDagger.adjoint ((inclusion (centralImage K.J) K.fib).map K.codeIso.hom) =
      (inclusion (centralImage K.J) K.fib).map K.codeIso.inv := K.codeIso_opened_unitary
  have hreader : Φ.rangeDagger.adjoint K.reader =
      Φ.rangeDagger.adjoint (readerRange Φ Kin) ≫ (K.codeIso.inv ▷ Φ.strandRange) := by
    rw [K.reader_real, Φ.rangeDagger.adjoint_comp, Φ.rangeDagger.adjoint_whiskerRight, K.codeIso_unitary]
  have hm : K.openedRangeReaderAdj ≫ ((inclusion (centralImage K.J) K.fib).map K.codeIso.inv ▷ K.openedStrand) =
      K.openedReaderAdj := by
    change CompactOpening.comp (source (I := centralImage K.J) (F := K.fib) (Φ.rangeDagger.adjoint (readerRange Φ Kin)))
        (rightWhisker Φ.strandRange (source (I := centralImage K.J) (F := K.fib) K.codeIso.inv)) =
      source (I := centralImage K.J) (F := K.fib) (Φ.rangeDagger.adjoint K.reader)
    rw [rightWhisker_source, source_comp, hreader]
  exact (pin_comp_point K.openedDagger K.openedRangeReaderAdj (K.openedPoint a)
    ((inclusion (centralImage K.J) K.fib).map K.codeIso.hom)).trans
      (congrArg (fun m => pin K.openedDagger m (K.openedPoint a))
        ((congrArg (fun z => K.openedRangeReaderAdj ≫ (z ▷ K.openedStrand)) hiso).trans hm))

/-- The adjoint reader of the code range pinned at the opened points of the code range. -/
theorem pin_codeRange (i : Fin (Fintype.card K.Point)) :
    pin K.openedDagger K.openedRangeReaderAdj (K.codeRangePoints.pt i) =
      pin K.openedDagger K.openedReaderAdj (K.openedPoint ((Fintype.equivFin K.Point).symm i)) :=
  K.pin_codeRange_point ((Fintype.equivFin K.Point).symm i)

namespace Extension

variable {K} (X : K.Extension)

attribute [local instance] CompactOpening.inclusionMonoidal

/-- The tensor comparison of the change of ambient at the code range and the strand is the included
tensor comparison of the ranges. -/
theorem mapO_μIso_inv_strand :
    (Functor.Monoidal.μIso X.mapO K.codeRangeOpened K.openedStrand).inv =
      (ι₂ X).map (Functor.Monoidal.μIso (rangeInclusion X.E X.t Φ) (codeRange Φ Kin) Φ.strandRange).inv :=
  rfl

/-- The included adjoint reader of the code range is its image under the change of ambient. -/
theorem mapO_rangeReaderAdj :
    X.mapO.map K.openedRangeReaderAdj =
      (ι₂ X).map ((rangeInclusion X.E X.t Φ).map (Φ.rangeDagger.adjoint (readerRange Φ Kin))) :=
  mapHom_source (rangeInclusion X.E X.t Φ) X.τ (Φ.rangeDagger.adjoint (readerRange Φ Kin))

set_option maxHeartbeats 3500000 in
/-- **The grade reader pinned at an opened point, in the extended opening** (Theorem 13.16 and Lemma 17.27): for a
reading in the ranges with the extras whose reader `A → κ ⊗ A` is the adjoint reader of the code range
carried by unitaries `u` of the strand and `v` of the code range, the reader pinned at the opened point `i`
is the image of the adjoint reader of the code pinned at the opened point, conjugated by `u`. -/
theorem readingToOpened₂_pin (D₁ : LetterDuals F₁) (c : UnitCharacter X.openedDagger₂) {ι' : Type}
    {A : Alphabet (Option ι')} (R : GeneratedReading (extRangeDagger (extendAlphabet F₁ X.E X.t)) A)
    (v : (rangeInclusion X.E X.t Φ).obj (codeRange Φ Kin) ≅ R.w (.letter none))
    (hv : (extRangeDagger (extendAlphabet F₁ X.E X.t)).adjoint v.hom = v.inv) {y : ι'}
    (u : (rangeInclusion X.E X.t Φ).obj Φ.strandRange ≅ R.w (.letter (some y)))
    (rd : A.homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y))))
    (hrd : R.G rd ≫ (R.e (.letter none) (.letter (some y))).hom =
      u.inv ≫ (rangeInclusion X.E X.t Φ).map (Φ.rangeDagger.adjoint (readerRange Φ Kin)) ≫
        (Functor.Monoidal.μIso (rangeInclusion X.E X.t Φ) (codeRange Φ Kin) Φ.strandRange).inv ≫
          (v.hom ⊗ₘ u.hom))
    (i : Fin (Fintype.card K.Point)) :
    pin X.openedDagger₂ ((X.readingToOpened₂ D₁ c R).G rd ≫
        ((X.readingToOpened₂ D₁ c R).e (.letter none) (.letter (some y))).hom) ((X.codePoints₂ v hv).pt i) =
      (ι₂ X).map u.inv ≫
        X.mapO.map (pin K.openedDagger K.openedReaderAdj (K.openedPoint ((Fintype.equivFin K.Point).symm i))) ≫
          (ι₂ X).map u.hom := by
  have hv₂ : X.openedDagger₂.adjoint ((ι₂ X).map v.hom) = (ι₂ X).map v.inv :=
    (ι₂_adjoint X v.hom).trans (congrArg (ι₂ X).map hv)
  have hm : (X.readingToOpened₂ D₁ c R).G rd ≫
      ((X.readingToOpened₂ D₁ c R).e (.letter none) (.letter (some y))).hom =
      (ι₂ X).map u.inv ≫ (X.mapO.map K.openedRangeReaderAdj ≫
        (Functor.Monoidal.μIso X.mapO K.codeRangeOpened K.openedStrand).inv) ≫
          ((ι₂ X).map v.hom ⊗ₘ (ι₂ X).map u.hom) := by
    change (ι₂ X).map (R.G rd) ≫ ((ι₂ X).map (R.e (.letter none) (.letter (some y))).hom ≫
      (Functor.Monoidal.μIso (ι₂ X) _ _).inv) = _
    rw [← Category.assoc, ← Functor.map_comp, hrd, mapO_rangeReaderAdj, mapO_μIso_inv_strand,
      Functor.Monoidal.μIso_inv (ι₂ X), ι₂_δ]
    simp only [Functor.map_comp]
    rw [ι₂_tensorHom]
    erw [Category.comp_id]
    exact congrArg ((ι₂ X).map u.inv ≫ ·) (Category.assoc _ _ _).symm
  have hpt : (X.codePoints₂ v hv).pt i =
      ((Functor.Monoidal.εIso X.mapO).hom ≫ X.mapO.map (K.codeRangePoints.pt i)) ≫ (ι₂ X).map v.hom := rfl
  rw [hm, hpt]
  refine (pin_conj X.openedDagger₂ ((ι₂ X).mapIso u) ((ι₂ X).mapIso v) hv₂ _ _).trans ?_
  exact congrArg (fun z => (ι₂ X).map u.inv ≫ z ≫ (ι₂ X).map u.hom)
    ((pin_map K.openedDagger X.mapO X.mapO_map_adjoint X.mapO_ε_unitary K.openedRangeReaderAdj
      (K.codeRangePoints.pt i)).symm.trans (congrArg X.mapO.map (pin_codeRange K i)))

end Extension

section Grades

variable {K}

attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal to_extended_additive to_extended_linear
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

/-- **The adjoint reader pinned at the opened point of a grade is the grade projector of the strand**, up to
`1/√d`, read in the component with the extras (Theorem 13.16; the grade projectors are the opened projectors,
self-adjoint as central idempotents). -/
theorem toExtended_pin_label (χ : K.ComponentDatum) (G : K.OpenedGrades χ) (g : G.Γ) :
    (toExtended χ).map (pin K.openedDagger K.openedReaderAdj (K.openedPoint (G.label g))) =
      (((Real.sqrt G.d : ℝ) : ℂ))⁻¹ •
        (toExtComponent χ).map ((G.grades.projection g).app ((toComponent χ).obj K.openedStrand)) := by
  have hd : (((Real.sqrt G.d : ℝ) : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt G.d := Real.sqrt_pos.mpr (by exact_mod_cast G.d_pos)
    exact_mod_cast this.ne'
  have hpin : pin K.openedDagger K.openedReaderAdj (K.openedPoint (G.label g)) =
      (((Real.sqrt G.d : ℝ) : ℂ))⁻¹ • K.openedDagger.adjoint (K.openedProjector G.d (G.label g)) := by
    rw [K.openedProjector_adjoint_pin, smul_smul, inv_mul_cancel₀ hd, one_smul]
  rw [hpin, Functor.map_smul]
  congr 1
  change (toExtComponent χ).map ((toComponent χ).map (K.openedDagger.adjoint (K.openedProjector G.d (G.label g)))) = _
  rw [← componentDagger'_map, ← G.strand g]
  exact congrArg (toExtComponent χ).map (G.grade_adjoint (componentRows χ) g _)

end Grades

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
