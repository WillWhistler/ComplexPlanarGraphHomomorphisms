module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreFibre
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZReadXAlg

/-!
# The algebraic entries and the scales of the controlled projectors at the cut

Theorem 17.23 (the reciprocal factor is kept if a different normalization is used), Lemma 17.29.

The controlled projectors of the compiled letters at refined tags have algebraic entries at a chart of the record code
letter with algebraic entries and algebraic normalizations (`cutRQc_mem_algNum`), so the controlled projectors of the
data at the cut do (`cutRQ_alg_field`: the field `hRQalg`). The scale of a letter is one on the strand and on the lines
and the scale of the components on a typed `X` and on its dual (`cutScaleOf`): nonzero, one on `A` and algebraic when
the two odd scales are (`cutScale_ne_zero`, `cutScale_even`, `cutScale_alg`: the fields `hScale`, `hScaleA`,
`hScaleAlg`), and a scale of the components in the record palette at refined tags is one at the cut
(`cutRQ_sq_hall`: the values at the odd letters of the field `hRQsq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum)
open SymPlGH.Evaluation.Ordinary.Palette (PaletteData ZChart)

section Letters

variable {q' : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q') (Fin q') K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P' : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

/-- **The controlled projectors of the compiled letters at refined tags have algebraic entries** (Lemma 17.26), at a
chart of the record code letter with algebraic entries and algebraic normalizations. -/
theorem cutRQc_mem_algNum (Z : ZChart P' words) (hZ : ∀ r a, IsAlgebraic ℚ (Z.iso r a)) {cA cX cV : ℂ}
    (hA : cA ∈ algNum) (hX : cX ∈ algNum) (hV : cV ∈ algNum) :
    ∀ c : CompiledLetter L.period, ∀ i j, cutRQc P' words Z cA cX cV c i j ∈ algNum
  | .even => Palette.recordZReadA_mem_algNum Z hZ hA
  | .odd o => Palette.recordZReadX_mem_algNum Z hZ o hX
  | .line r b => Palette.recordZReadVac_mem_algNum Z hZ (.line r b) hV

end Letters

/-- **The scale of a compiled letter**: one on the strand and on the lines, the scales of the components on a typed
`X` and on its dual. -/
def cutScaleOf {N : ℕ} (sT sF : ℂ) : CompiledLetter N → ℂ
  | .odd true => sT
  | .odd false => sF
  | _ => 1

/-- For nonzero scales `sT` and `sF`, the scale of every compiled letter at the cut is nonzero. -/
theorem cutScaleOf_ne_zero {N : ℕ} {sT sF : ℂ} (hT : sT ≠ 0) (hF : sF ≠ 0) :
    ∀ c : CompiledLetter N, cutScaleOf sT sF c ≠ 0
  | .even => one_ne_zero
  | .odd true => hT
  | .odd false => hF
  | .line _ _ => one_ne_zero

/-- For algebraic scales `sT` and `sF`, the scale of every compiled letter at the cut is algebraic. -/
theorem cutScaleOf_alg {N : ℕ} {sT sF : ℂ} (hT : IsAlgebraic ℚ sT) (hF : IsAlgebraic ℚ sF) :
    ∀ c : CompiledLetter N, IsAlgebraic ℚ (cutScaleOf sT sF c)
  | .even => isAlgebraic_one
  | .odd true => hT
  | .odd false => hF
  | .line _ _ => isAlgebraic_one

end SymPlGH.Evaluation.Ordinary.TypedRecord

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading cutReadProj statePalette
  recordZReadA recordZReadA_real recordZReadVac recordZReadVac_real readANorm recordZPointsA recordZPointsOf
  PointsOrth MulCoords UnitCoords GradeTagsA GradedMulR statePinA unitReadA productPoints
  stateCodeVacuum)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum)

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)

/-- **The controlled projectors of the data at the cut have algebraic entries** (Lemma 17.26) when they are those of the
compiled letters at algebraic normalizations: the field `hRQalg`. -/
theorem cutRQ_alg_field {cA cX cV : ℂ}
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z cA cX cV ((compiledLetterIdx Lf.period).symm x))
    (hA : cA ∈ algNum) (hX : cX ∈ algNum) (hV : cV ∈ algNum) (x : Fin (Fintype.card (CompiledLetter Lf.period)))
    (i j) : IsAlgebraic ℚ (pd.RQ x i j) := by
  rw [h_rq]
  exact mem_algNum.mp (cutRQc_mem_algNum pd.Z pd.hZalg hA hX hV _ i j)

omit [NeZero Lf.period] in
/-- **The scales of the data at the cut are nonzero** when they are those of the compiled letters: the field
`hScale`. -/
theorem cutScale_ne_zero {sT sF : ℂ} (hT : sT ≠ 0) (hF : sF ≠ 0)
    {rqScale : Fin (Fintype.card (CompiledLetter Lf.period)) → ℂ}
    (hsc : ∀ x, rqScale x = cutScaleOf sT sF ((compiledLetterIdx Lf.period).symm x)) (x) : rqScale x ≠ 0 := by
  rw [hsc]
  exact cutScaleOf_ne_zero hT hF _

omit [NeZero Lf.period] in
/-- **The scale of `A` at the cut is one**: the field `hScaleA`. -/
theorem cutScale_even {sT sF : ℂ} {rqScale : Fin (Fintype.card (CompiledLetter Lf.period)) → ℂ}
    (hsc : ∀ x, rqScale x = cutScaleOf sT sF ((compiledLetterIdx Lf.period).symm x)) :
    rqScale (compiledLetterIdx Lf.period .even) = 1 := by
  rw [hsc, Equiv.symm_apply_apply]
  rfl

omit [NeZero Lf.period] in
/-- **The scales at the cut are algebraic** when the two odd scales are: the field `hScaleAlg`. -/
theorem cutScale_alg {sT sF : ℂ} (hT : IsAlgebraic ℚ sT) (hF : IsAlgebraic ℚ sF)
    {rqScale : Fin (Fintype.card (CompiledLetter Lf.period)) → ℂ}
    (hsc : ∀ x, rqScale x = cutScaleOf sT sF ((compiledLetterIdx Lf.period).symm x)) (x) :
    IsAlgebraic ℚ (rqScale x) := by
  rw [hsc]
  exact cutScaleOf_alg hT hF _

/-- **The components at the cut of the controlled projector of a typed `X` or its dual are multiples of projections by
their scale** (Lemma 17.27) when they are in the record palette at refined tags: the values at the odd letters of the
field `hRQsq`, in the form `cutRQ_sq_field` reads them. -/
theorem cutRQ_sq_hall {Dp : ℕ}
    (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)
    {line neutral evenSort : PLetter Lf.period → Prop}
    {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (recordZPalette _ _ pd.Z).dim W W)}
    (PP : PlainPalette ((recordZReading pd.Z R).regularFibre Pl) line neutral evenSort reader) (cA cX cV sT sF : ℂ)
    (hs : ∀ o : Bool, ∀ t (a b : Lab),
      codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl O PP) (Palette.recordZReadXH _ _ pd.Z o cX) a b t *
          codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl O PP) (Palette.recordZReadXH _ _ pd.Z o cX) a b t =
        cutScaleOf sT sF (CompiledLetter.odd o : CompiledLetter Lf.period) •
          codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl O PP) (Palette.recordZReadXH _ _ pd.Z o cX) a b t) :
    ∀ (o : Bool) (c : CompiledLetter Lf.period), c = .odd o →
      ∀ (hB : cutRQc _ _ pd.Z cA cX cV c ∈ (cutPalB pd).homSpan (.letter (some c))
        (.tensor (.letter none) (.letter (some c)))) (t : Fin Dp) (a b : Lab),
      codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t * codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t =
        cutScaleOf sT sF c • codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t := by
  intro o c hc hB t a b
  subst hc
  exact cutCodeFibre_sq_of_record pd R Pl O PP _ hB (Palette.recordZReadX_real _ _ pd.Z o cX).mem _
    (fun t a b => hs o t a b) t a b

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
