module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQEdgeLaws
public import SymPlGH.Evaluation.Ordinary.Palette.StateVacuumGrade
public import SymPlGH.Evaluation.Symmetric.FermionQueerRange
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The range of the vacuum lies in the trivial tag grade at the fermionic cut

See Lemmas 17.27, 17.19 and 17.20.

The vacuum projection of the strand on the fibre over the pairs is the fibre of the strand read in the range of `A`
at the reading of the vacuum map (`cutVacF_eq_liftPair`), and the grade reader of the trivial grade on the fibre is
the fibre of the strand read in the range of `A` at the trivial grade reader `gradeOf gt tagTr₀ 1`
(`CutFieldsFP.tagGradeSum_one_eq_liftPair`). When the grade factor of the unit absorbs the reading of the vacuum map
(`R(Q₀) ≫ gt t₀ = R(Q₀)`), so does the trivial grade reader, and the range of the vacuum lies in the trivial tag
grade (`CutFieldsFP.vacRange_unitGrade_of`). At grade factors that are scaled pins of the grade reader, with the read
vacuum the opened point of the unit grade factor and the unit the only index of the trivial grade, the vacuum
projection is the grade reader of the trivial grade (`CutFieldsFP.cutVacUnitGrade_of_pin`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette stateZReading PLetter gradeOf statePinA)
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Matrix

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀}
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))}
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  {Mv : FermionMove Pl fo ε}
  {Dp : ℕ} {O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp}

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

open scoped Notation.PD_PW

/-- **A map of the strand read on the letter of `A` at the cut is the strand read in the range of `A`.** -/
theorem stateZReading_G_strandZ (ca : CompiledLetter Lf.period) (ha : ca = .even)
    (f : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))) :
    (stateZReading pd.Z R).G (strandZ pd ca ha f) = strandConjAt pd R ca ha (R.G f) := by
  subst ha
  rw [stateZReading_G_cutZMap, Palette.castMap_rfl, cutInclW_letter, cutOutW_letter]
  rfl

/-- **The vacuum projection on the fibre over the pairs** is the fibre of the strand read in the range of `A` at the
reading of the vacuum map. -/
theorem cutVacF_eq_liftPair
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (a : J₀) :
    cutVacF pd R Mv Q₀ a = (cutFermionFibre pd R Mv).liftPair
      (fun b c => (cutReadingB pd R).fibreMor Pl (strandConj pd R (R.G Q₀)) b c) a a := by
  unfold cutVacF
  rw [RegularFermionFibre.pairFibre_map]
  unfold RegularFermionFibre.liftPair
  congr 1
  funext s
  change (stateZReading pd.Z R).fibreMor Pl ((stateZReading pd.Z R).G (strandZ pd _ (cutL_eq .even) Q₀)) _ _ = _
  rw [stateZReading_G_strandZ]
  rfl

/-- **The grade reader of the trivial grade on the fibre over the pairs** is the fibre of the strand read in the range
of `A` at the trivial grade reader of the grade factors. -/
theorem CutFieldsFP.tagGradeSum_one_eq_liftPair (F : CutFieldsFP pd R Mv O) (a : J₀) :
    tagGradeSum (R := cutFibreF pd R Mv) (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g))
        (cutGrOfF F.gtag) (cutL .even) 1 a a =
      (cutFermionFibre pd R Mv).liftPair
        (fun b c => (cutReadingB pd R).fibreMor Pl (strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) b c) a a := by
  unfold tagGradeSum
  refine ((cutFermionFibre pd R Mv).liftPair_sum _
    (fun g => cutTagFibT pd R Pl F.tA (cutL .even) g) a a).symm.trans ?_
  congr 1
  funext b c
  rw [← F.hT2 1, ← strandConj_sum, GeneratedReading.fibreMor_sum]
  exact Finset.sum_congr rfl fun g _ => cutTagFibT_even pd R Pl F.tA g b c

/-- **The trivial grade reader is the grade factor of the unit** when the unit is the only index of the trivial
grade. -/
theorem CutFieldsFP.gradeOf_one_eq (F : CutFieldsFP pd R Mv O) (htr : ∀ t, F.tagTr₀ t = 1 → t = F.t₀) :
    gradeOf F.gt F.tagTr₀ 1 = F.gt F.t₀ := by
  unfold gradeOf
  refine Finset.sum_eq_single_of_mem F.t₀ (by simp [F.ht₀]) fun t ht hne => absurd (htr t ?_) hne
  simpa using ht

/-- **The vacuum projection is the grade reader of the trivial grade on the fibre over the pairs** when the reading
of the vacuum map is the trivial grade reader. -/
theorem CutFieldsFP.tagGradeSum_one_eq_cutVacF (F : CutFieldsFP pd R Mv O)
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQe : R.G Q₀ = gradeOf F.gt F.tagTr₀ 1) (a : J₀) :
    tagGradeSum (R := cutFibreF pd R Mv) (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g))
      (cutGrOfF F.gtag) (cutL .even) 1 a a = cutVacF pd R Mv Q₀ a := by
  rw [F.tagGradeSum_one_eq_liftPair, cutVacF_eq_liftPair, hQe]

/-- **The vacuum map reads as the trivial grade reader at scaled pins** (Lemma 17.27): when the grade factor of the
unit is a nonzero multiple of the pin of the grade reader at the read vacuum, the unit is the only index of the
trivial grade, and `Q₀` has the host matrix of the vacuum atom. -/
theorem CutFieldsFP.read_eq_gradeOf_one_of_pin (F : CutFieldsFP pd R Mv O)
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac) {D : ℕ}
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {t : Fin D} (hvac : R.e₀.inv ≫ R.G (Palette.stateCodeVacuum (PD) (PW)) = O₀.pt t) {cg : ℂ} (hcg : cg ≠ 0)
    (hgt : F.gt F.t₀ = cg • statePinA (PD) (PW) R O₀ t) (htr : ∀ t', F.tagTr₀ t' = 1 → t' = F.t₀) :
    R.G Q₀ = gradeOf F.gt F.tagTr₀ 1 := by
  have hidem := F.HG.idem F.t₀
  rw [hgt] at hidem
  rw [F.gradeOf_one_eq htr, hgt]
  exact Palette.read_eq_gradePin_of_host (PD) (PW) R Q₀ hQ O₀ hvac hcg hidem

/-- **The range of the vacuum is the trivial tag grade** (Lemma 17.27): at grade factors whose unit factor is a
nonzero multiple of the pin of the grade reader at the read vacuum, the unit the only index of the trivial grade, and
`Q₀` with the host matrix of the vacuum atom, the vacuum projection on the fibre over the pairs is the grade reader of
the trivial grade. -/
theorem CutFieldsFP.tagGradeSum_one_eq_cutVacF_of_pin (F : CutFieldsFP pd R Mv O)
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac) {D : ℕ}
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {t : Fin D} (hvac : R.e₀.inv ≫ R.G (Palette.stateCodeVacuum (PD) (PW)) = O₀.pt t) {cg : ℂ} (hcg : cg ≠ 0)
    (hgt : F.gt F.t₀ = cg • statePinA (PD) (PW) R O₀ t) (htr : ∀ t', F.tagTr₀ t' = 1 → t' = F.t₀) (a : J₀) :
    tagGradeSum (R := cutFibreF pd R Mv) (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g))
      (cutGrOfF F.gtag) (cutL .even) 1 a a = cutVacF pd R Mv Q₀ a :=
  F.tagGradeSum_one_eq_cutVacF Q₀ (F.read_eq_gradeOf_one_of_pin Q₀ hQ O₀ hvac hcg hgt htr) a

/-- **The vacuum projection is the grade reader of the trivial grade at scaled pins** (Lemma 17.27; decision form
`CutVacUnitGrade`), at every label. -/
theorem CutFieldsFP.cutVacUnitGrade_of_pin (F : CutFieldsFP pd R Mv O)
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac) {D : ℕ}
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {t : Fin D} (hvac : R.e₀.inv ≫ R.G (Palette.stateCodeVacuum (PD) (PW)) = O₀.pt t) {cg : ℂ} (hcg : cg ≠ 0)
    (hgt : F.gt F.t₀ = cg • statePinA (PD) (PW) R O₀ t) (htr : ∀ t', F.tagTr₀ t' = 1 → t' = F.t₀) :
    CutVacUnitGrade F Q₀ :=
  fun a => F.tagGradeSum_one_eq_cutVacF_of_pin Q₀ hQ O₀ hvac hcg hgt htr a

section Central

open SymPlGH.Algebra.SuperStar

variable (Lc : LeftFermion Mv) {m m' : ℕ}
  (U : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ (cutReadingB pd R).w (.letter qStrandL)))
  (V : Fin m' → (fo ⟶ (cutReadingB pd R).w (.letter qStrandL)))
  (μ : (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter qStrandL)) (.letter qStrandL))
  {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}
  (hee : ∀ i j, (λ_ _).inv ≫ (U i ⊗ₘ U j) ≫ (cutReadingB pd R).pointMul μ = ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
  (heo : ∀ i j, (λ_ fo).inv ≫ (U i ⊗ₘ V j) ≫ (cutReadingB pd R).pointMul μ = ∑ k, M (.inl i) (.inr j) (.inr k) • V k)
  (hoe : ∀ i j, (ρ_ fo).inv ≫ (V i ⊗ₘ U j) ≫ (cutReadingB pd R).pointMul μ = ∑ k, M (.inr i) (.inl j) (.inr k) • V k)
  (hoo : ∀ i j, ε.inv ≫ (V i ⊗ₘ V j) ≫ (cutReadingB pd R).pointMul μ = ∑ k, M (.inr i) (.inr j) (.inl k) • U k)
  (hshape : ∀ a b k, M a b k ≠ 0 → GeneratedReading.ptPar a + GeneratedReading.ptPar b = GeneratedReading.ptPar k)
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
  (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))

/-- **The component of a coordinate vector of points in the vacuum range lies in the vacuum range** at the cut. -/
theorem cutSuperComp_vac
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hU : ∀ i, U i ≫ strandConj pd R (R.G Q₀) = U i) (hV : ∀ j, V j ≫ strandConj pd R (R.G Q₀) = V j)
    (x : Fin A.N → ℂ) (a : J₀) :
    cutVacF pd R Mv Q₀ a *ᵥ (cutReadingB pd R).superComp Mv Lc U V eqv s x a =
      (cutReadingB pd R).superComp Mv Lc U V eqv s x a := by
  rw [cutVacF_eq_liftPair]
  exact (cutReadingB pd R).superComp_fix Mv Lc U V eqv s _ hU hV x a

/-- **The component of a coordinate vector is in the span of the components of the points** at the cut. -/
theorem cutSuperComp_pointSpan (x : Fin A.N → ℂ) (a : J₀) :
    (cutReadingB pd R).PointSpan Mv Lc U V a ((cutReadingB pd R).superComp Mv Lc U V eqv s x a) := by
  refine ⟨fun i => s * x (eqv (.inl i)), fun j => s * x (eqv (.inr j)), ?_⟩
  unfold GeneratedReading.superComp
  rw [Fintype.sum_sum_type]
  rfl

/-- **The components of coordinate vectors are onto the vacuum range** at the cut, when the projections of the points
add up to the vacuum projection read in the range of `A` (Lemma 17.16 on `N`). -/
theorem superComp_onto_vacRange (hs : s ≠ 0)
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hsum : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (U i) ≫ U i +
      ∑ j, (DaggerKaroubi.monoidalDagger d).adjoint (V j) ≫ V j = strandConj pd R (R.G Q₀))
    (a : J₀) (v : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ) (hv : cutVacF pd R Mv Q₀ a *ᵥ v = v) :
    ∃ x : Fin A.N → ℂ, v = (cutReadingB pd R).superComp Mv Lc U V eqv s x a :=
  (cutReadingB pd R).exists_superComp_range Mv Lc U V eqv s hs _
    ((cutReadingB pd R).htot_range_of_sum U V _ hsum) a v (by rw [← cutVacF_eq_liftPair]; exact hv)

end Central

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
