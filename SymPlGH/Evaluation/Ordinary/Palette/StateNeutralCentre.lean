module

public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralAlgebra
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreCutOps
public import SymPlGH.Evaluation.Ordinary.Palette.StateCodeVacuum
public import SymPlGH.Evaluation.Ordinary.Palette.StateCodeLiterals
public import SymPlGH.Evaluation.Symmetric.GradeClosureCount
public import SymPlGH.Evaluation.Structural.AtomVacuum

/-!
# The centre of the neutral part at the pointed cut category of the palette with the extras

Lemma 17.19 (`P_Z := m_N c_(N,N) (theta_N ⊗ I) m_N^*`, using the normalization of `N`; all `D_i` are one
number `D`), Theorem 17.23 (`dim V = r d`), Lemma 17.6 (`√d ρ(e₀ ⊗ η) = η`), Lemmas 17.15 and 17.16,
Theorems 17.1 and 17.23. For an input with the reader
and the vacuum of the code of the atoms, the vacuum reads the strand unit with the factor `d^(-1/2)`
(`stateVacuumReading`); so on the unit component of the palette with the extras the vacuum label is the label of the
neutral grade and the grades have the rank of the atoms (`stateGrades_label_one`, `stateGrades_d`), there are as many
grades as atoms (`stateGrades_card`, from `dim V = r d`), the read vacuum is the opened point of the neutral grade
(`statePalette_vacuum_one`), and the normalization of the centre projection is the square of the norm of the scale of
the coordinate algebra of the neutral part (`stateNeutral_pzScale`).

At the pointed cut category of a selected orbit, with the read vacuum at the opened point of the neutral grade and this
normalization, for a unitary matrix of cup coordinates and points of the neutral sector that exchange the factors of
the read crossing, the blocks of the coordinate algebra of the neutral part have one nonzero dimension
(`stateNeutralCut_blockDim`) and the centre projection has a chart of the record code letter with algebraic entries
(`stateNeutralCut_exists_zChart`); when the points pass the crossings literally and the opened points of the code pass
the code maps in the palette with the extras, the code maps of the record palette at such a chart are literal at the
product points of the opened points of the code and the pairs of normalized block points, in every plain palette of
the regular fibre over the roster (`stateNeutralCut_recordZ_opsLiteral`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "Kl" => liftCodeOpeningInput L P.hdiag P.scale P.frt

/-! ## The vacuum reading of an input with the reader and the vacuum of the atoms -/

section Vacuum

variable {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}

/-- **The vacuum reads the strand unit with the factor `d^(-1/2)`** (Lemma 17.6, `√d ρ(e₀ ⊗ η) = η`), for an input
with the reader and the vacuum point of the code of the atoms. -/
theorem stateVacuumReading (hr : Kin.reader = codeReader P.atoms) (hpt : Kin.point = (Kl).point)
    (unit_mem : (fun (_ : Fin ((liftAlph L P.hdiag P.frt).dim ())) (_ : Unit) => (1 : ℂ)) ∈
      (liftAlph L P.hdiag P.frt).homSpan .empty (.letter ())) :
    VacuumReading (Φ := Φ) (Kin := Kin) unit_mem P.atoms.d := by
  unfold VacuumReading
  apply TypedFamily.rread_injective
  rw [TypedFamily.rread_comp, TypedFamily.rread_comp, TypedFamily.rread_comp, TypedFamily.rread_smul,
    TypedFamily.rread_whiskerRight, TypedFamily.rread_leftUnitor_inv]
  simp only [TypedFamily.rread, Obj.read_leftUnitor_inv]
  have h1 : Obj.read (readerRange Φ Kin).hom.f = Kin.reader := rfl
  have h2 : Obj.read (pointRange Φ Kin).hom.f = Kin.point := rfl
  have h3 : Obj.read Φ.strandRange.obj.p = 1 := rfl
  have h4 : Obj.read (strandUnit Φ unit_mem).hom.f = Matrix.of fun (_ : Fin L.order) (_ : Unit) => (1 : ℂ) := rfl
  rw [h1, h2, h3, h4, hr, hpt]
  exact atom_vac_matrix P.atoms

/-- The rank of the strand is the number of atoms times their rank, and it is positive. -/
theorem liftAlph_dim_pos : 0 < (liftAlph L P.hdiag P.frt).dim () := by
  have h : 0 < Fintype.card P.atoms.A * P.atoms.d :=
    Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨P.atoms.vac⟩) P.atoms.d_pos
  rw [P.atoms.dim, Fintype.card_fin] at h
  exact h

/-- The reader of the lifted input is the code reader of the atoms. -/
theorem liftFamilyInput_reader : (liftFamilyInput P).reader = codeReader P.atoms :=
  lift_reader_eq L P.hdiag P.scale P.frt

/-- The vacuum point of the lifted input. -/
theorem liftFamilyInput_point : (liftFamilyInput P).point = (Kl).point :=
  congrArg Structural.CodeOpeningInput.point (liftFamilyInput_eq P)

end Vacuum

/-! ## The grades of the unit component of the palette with the extras -/

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  openedRightRigid Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
  componentRightRigid componentLeftRigid
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] paletteProjectionMonoidal palette₂ProjectionMonoidal paletteInclusionMonoidal
attribute [local instance] projectionInclMonoidal toExtComponentMonoidal CompactOpening.inclusionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
set_option quotPrecheck false in
local notation "χ" => stateDatum P words Kc hG char

section Grades

variable (Kc : CodeOpeningData (liftTypedFamily L P.hdiag P.scale P.frt) (liftFamilyInput P))
  (hG : ∀ A, PassesExtras (Φ := liftTypedFamily L P.hdiag P.scale P.frt) (E := LineExtra P words)
    (t := lineExtraMat P words) ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph L P.hdiag P.frt))

variable (G : Kc.OpenedGrades (stateDatum P words Kc hG char)) (hK : (liftFamilyInput P).code = codePK P.atoms)
  [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]

variable (hlabel : Function.Surjective G.label)

include hlabel in
/-- **The vacuum label is the label of the neutral grade** (Section 17 and Lemma 17.15). -/
theorem stateGrades_label_one : G.label 1 = Kc.vac :=
  (OpenedGrades.label_one_eq_vac (G := G) (hlabel := hlabel)
    (hd' := P.atoms.d_pos) (hv := stateVacuumReading P (liftFamilyInput_reader P) (liftFamilyInput_point P)
      G.unit_mem) (hn := liftAlph_dim_pos P)).1

include hlabel in
/-- **The grades have the rank of the atoms** (Theorem 17.5 and Lemma 17.15). -/
theorem stateGrades_d : G.d = P.atoms.d :=
  (OpenedGrades.label_one_eq_vac (G := G) (hlabel := hlabel)
    (hd' := P.atoms.d_pos) (hv := stateVacuumReading P (liftFamilyInput_reader P) (liftFamilyInput_point P)
      G.unit_mem) (hn := liftAlph_dim_pos P)).2

include hlabel in
/-- **There are as many grades as atoms** (Lemma 17.19, `dim V = r d`). -/
theorem stateGrades_card : Fintype.card G.Γ = Fintype.card P.atoms.A := by
  have h := G.card_mul_d
  rw [stateGrades_d P words Kc hG char G hlabel] at h
  have hA : Fintype.card P.atoms.A * P.atoms.d = (liftAlph L P.hdiag P.frt).dim () := by
    rw [P.atoms.dim, Fintype.card_fin]
    rfl
  have h2 : Fintype.card G.Γ * P.atoms.d = Fintype.card P.atoms.A * P.atoms.d := by
    rw [hA]
    exact_mod_cast h
  exact Nat.eq_of_mul_eq_mul_right P.atoms.d_pos h2

/-- The scale `r d^10` of the centre projection against the twentieth power of `d^(-1/2)`. -/
theorem pzScale_mul_sqrt_inv_pow {a g d : ℕ} (hd : d ≠ 0) (hag : a = g) :
    (a : ℂ) * (d : ℂ) ^ 10 * ((((Real.sqrt d : ℝ) : ℂ))⁻¹) ^ 20 =
      (((Real.sqrt g : ℝ) : ℂ)) * star (((Real.sqrt g : ℝ) : ℂ)) := by
  have hsq : (((Real.sqrt d : ℝ) : ℂ)) ^ 2 = (d : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_cast
  have hg : (((Real.sqrt g : ℝ) : ℂ)) * star (((Real.sqrt g : ℝ) : ℂ)) = (g : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    norm_cast
  have hd' : (d : ℂ) ^ 10 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hd)
  rw [hg, inv_pow, show (20 : ℕ) = 2 * 10 from rfl, pow_mul, hsq, mul_assoc, mul_inv_cancel₀ hd', mul_one, hag]

include hlabel in
/-- **The normalization of the centre projection is the square of the norm of the scale of the coordinate algebra**
(Lemma 17.19): `r d^10 (d^(-1/2))^20 = |√s|²`, `s` the number of grades, `r` that of the atoms and `d` their rank. -/
theorem stateNeutral_pzScale :
    pzScale P * ((((Real.sqrt G.d : ℝ) : ℂ))⁻¹) ^ 20 =
      (((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ)) * star (((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ)) := by
  rw [pzScale, stateGrades_d P words Kc hG char G hlabel]
  exact pzScale_mul_sqrt_inv_pow P.atoms.d_pos.ne' (stateGrades_card P words Kc hG char G hlabel).symm

include hlabel in
/-- **The read vacuum is the opened point of the neutral grade** (Theorem 13.16 and Lemma 17.16). -/
theorem statePalette_vacuum_one :
    (statePaletteReading P words Kc hG char D₁).e₀.inv ≫
        (statePaletteReading P words Kc hG char D₁).G (stateCodeVacuum P words) =
      (statePalettePoints P words Kc hG char D₁ hK).pt
        (gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel)) :=
  (statePalettePoints_vacuum P words Kc hG char D₁ hK (liftFamilyInput_point P)).trans
    (congrArg (statePalettePoints P words Kc hG char D₁ hK).pt
      (gradeIdxOne_eq_vac P words Kc hG char G hlabel (stateGrades_label_one P words Kc hG char G hlabel)).symm)

end Grades

/-! ## The centre of the neutral part at the pointed cut category -/

section Link

variable {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}
  (Kc : CodeOpeningData Φ Kin)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra P words) (t := lineExtraMat P words)
    ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph L P.hdiag P.frt))

variable (G : Kc.OpenedGrades (stateDatum P words Kc hG char)) (hK : Kin.code = codePK P.atoms)
  [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion
attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted
attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear

variable {T' : G.paletteGrades.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : UnitPalette (stateDatum P words Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
  (Ssym : SymmetryInput G.paletteGrades T' monodromy)

attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

variable {J' : G.paletteGrades.Even T' ⥤ Center (UnitPalette₂ (stateDatum P words Kc hG char))} [J'.Braided]
  {dE : MonoidalDagger (G.paletteGrades.Even T')}
  (Kf : DaggerFibre dE (paletteDagger₂ (stateDatum P words Kc hG char)) (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum P words Kc hG char)),
    (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (centralPassage J' X Y).hom =
      (centralPassage J' X Y).inv)
  (τ : centralImage J' ≅ centralImage (G.paletteGrades.evenCenter T') ⋙
    paletteInclusion (stateDatum P words Kc hG char)) [NatTrans.IsMonoidal τ.hom]
  (hτ : ∀ X, (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (τ.hom.app X) = τ.inv.app X)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

variable (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label)
  (hvac : (statePaletteReading P words Kc hG char D₁).e₀.inv ≫
      (statePaletteReading P words Kc hG char D₁).G (stateCodeVacuum P words) =
    (statePalettePoints P words Kc hG char D₁ hK).pt (gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel)))
  (hscale : pzScale P * ((((Real.sqrt G.d : ℝ) : ℂ))⁻¹) ^ 20 =
    (((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ)) * star (((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ)))
  (hsa : (Kc.componentDagger (stateDatum P words Kc hG char)).adjoint ((G.grades.projection 1).app
      ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)) =
    (G.grades.projection 1).app ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand))
  (htw : T'.twist.app (stateNeutralObj P words Kc hG char G hsa) = 𝟙 _)
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (Ssym.fib.obj (stateNeutralEven hsa htw)))
  (hb : ∀ i j, fibreCap (F := Ssym.fib) (ε_ (stateNeutralEven hsa htw) ((stateNeutralEven hsa htw)ᘁ))
    (Kf.vectors.conjugate (stateNeutralEven hsa htw) (b i)) (b j) = if i = j then 1 else 0)
  (hC : cupCoord (sectorNeutralMulCoord Kf b (stateNeutralEvenMul hsa htw))
      (sectorNeutralUnitCoord Kf b (stateNeutralEvenUnit hsa htw)) *
    (cupCoord (sectorNeutralMulCoord Kf b (stateNeutralEvenMul hsa htw))
      (sectorNeutralUnitCoord Kf b (stateNeutralEvenUnit hsa htw)))ᴴ = 1)
  (Zb : (coordAlgebra (stateNeutralCut_specialDaggerFrobeniusMatrix P words Kc hG char D₁ G hK Ssym Kf passageUnitary
    τ hτ N S hr hlabel hsa htw b hb)
    (stateNeutralCut_unitNorm P words Kc hG char D₁ G hK Ssym Kf passageUnitary τ hτ N S
      hr hlabel hsa htw b hb hC)).EvenBlocks)

/-- The square root of the rank of the grades is a nonzero real number. -/
theorem sqrt_grades_d_ne_zero : (((Real.sqrt G.d : ℝ) : ℂ)) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr G.d_pos))

/-- The square root of the grade dimension `d` is real. -/
theorem star_sqrt_grades_d : star (((Real.sqrt G.d : ℝ) : ℂ)) = (((Real.sqrt G.d : ℝ) : ℂ)) := by
  rw [Complex.star_def, Complex.conj_ofReal]

set_option maxHeartbeats 400000 in
include hlabel hvac hscale hb hC in
/-- **The blocks of the coordinate algebra of the neutral part at the cut have one nonzero dimension** (Lemma 17.19),
for points of the neutral sector that exchange the factors of the read crossing. -/
theorem stateNeutralCut_blockDim
    (hcross : CrossFlips (stateCutReading P words Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
        (statePaletteReading_unitDetects P words Kc hG char D₁))
      (stateCutNeutralPt P words Ssym Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
        (statePaletteReading_unitDetects P words Kc hG char D₁) (stateNeutralι D₁ τ hsa htw) b)) :
    ∃ Dk : ℕ, Dk ≠ 0 ∧ ∀ l, Zb.k l = Dk :=
  stateCut_blockDim P words Ssym Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
    (statePaletteReading_unitDetects P words Kc hG char D₁) (statePalettePoints P words Kc hG char D₁ hK)
    (stateNeutralι D₁ τ hsa htw) b hb (stateNeutralι_comp_adjoint D₁ τ hτ hsa htw)
    hvac (sqrt_grades_d_ne_zero P words Kc hG char G)
    (star_sqrt_grades_d P words Kc hG char G)
    (stateNeutralι_adjoint_comp_pin (P := P) (words := words) (Kc := Kc) (hG := hG) (char := char) (D₁ := D₁)
      (G := G) (hK := hK) (τ := τ) (hτ := hτ) (hr := hr) (hlabel := hlabel) (hsa := hsa)
      (htw := htw))
    (stateNeutralEvenMul hsa htw) (stateNeutralι_mulReadA D₁ τ hτ hsa htw)
    (stateNeutralEvenUnit hsa htw) (stateNeutralι_unitReadA D₁ τ hτ hsa htw) (mul_eq_one_comm.mp hC)
    (stateNeutralCut_specialDaggerFrobeniusMatrix P words Kc hG char D₁ G hK Ssym Kf passageUnitary τ hτ N S
      hr hlabel hsa htw b hb)
    (stateNeutralCut_unitNorm P words Kc hG char D₁ G hK Ssym Kf passageUnitary τ hτ N S
      hr hlabel hsa htw b hb hC)
    Zb hscale hcross (sqrt_card_grades_ne_zero (G := G))

end Link

end SymPlGH.Evaluation.Ordinary.Palette
