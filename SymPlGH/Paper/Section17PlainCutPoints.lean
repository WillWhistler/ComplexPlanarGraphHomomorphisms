module

public import SymPlGH.Paper.EdgeMirrorCut
public import SymPlGH.Paper.EdgeCalculusCut
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionVacGrade
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerAt
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperCarry
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutZPointPasses
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreResolutions
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# Points of the strand at the cut in the plain case

Lemmas 17.18, 17.19 and 17.20 (plain case), Lemma 17.11.

Let orthonormal points `u_n` of the read strand span its neutral part, with the read product in coordinates `M` and
the read unit in coordinates `e`, let `s M` and `s⁻¹ e` form a special dagger Frobenius coordinate algebra `A` with a
unit of squared norm the number of points, and let the vacuum `Q₀` read as the projection onto the points. Followed
by the projection onto the range of `A`, the points `U_n = u_n ≫ cutOutEven` are points of the strand at the cut:

* `plainCutPoints_orth`: they are orthonormal;
* `plainCutPoints_proj`: the vacuum read in the palette of the record is the projection onto them;
* `plainCutPoints_mul`: the product of the strand at every record field multiplies the points `Σ s x_n U_n` as `A`;
* `plainCutPoints_unit`: the unit of the strand at every record field is the point `Σ s A.u_n U_n`;
* `plainCutPoints_passes`, `plainCutPoints_passesA`: they pass the crossings of the strand with the odd strands and
  with itself literally when the points of the read strand pass the crossings of the palette;
* `plainCutPoints_γ`: the parity of `A` is trivial.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity stateZReading)
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
open SymPlGH.Paper.EdgeMirrorCut SymPlGH.Paper.EdgeCut
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

open scoped Notation.Tu Notation.PD_PW SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

variable {k : ℕ} (u : Fin k → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA))

/-- **The points of the strand at the cut**: the points of the read strand followed by the projection onto the range
of `A`. -/
abbrev plainCutPts (i : Fin k) : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ (cutReadingB pd R).w (.letter (cutL .even)) :=
  u i ≫ cutOutEven pd R _ cutL_even_eq

/-- The point of coordinates `x` at the cut is the point of coordinates `x` of the read strand followed by the
projection onto the range of `A`. -/
theorem coordPt_plainCutPts (x : Fin k → ℂ) :
    coordPt (plainCutPts pd R u) x = coordPt u x ≫ cutOutEven pd R _ cutL_even_eq := by
  rw [coordPt_apply, coordPt_apply, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Linear.smul_comp]

variable {R u}

/-- **The points at the cut are orthonormal.** -/
theorem plainCutPoints_orth (horth : Palette.PointsOrth R u) (i j : Fin k) :
    plainCutPts pd R u j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (plainCutPts pd R u i) =
      if i = j then 𝟙 _ else 0 := by
  rw [plainCutPts, plainCutPts, (DaggerKaroubi.monoidalDagger d).adjoint_comp, adjoint_cutOutEven,
    Category.assoc, ← Category.assoc (cutOutEven pd R _ cutL_even_eq), cutOutEven_incl, Category.id_comp]
  exact horth i j

/-- **The vacuum read in the palette of the record is the projection onto the points at the cut**, when its reading
is the projection onto the points of the read strand. -/
theorem plainCutPoints_proj
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : R.G Q₀ = pointsProj (DaggerKaroubi.monoidalDagger d) u) :
    (stateZReading pd.Z R).G (strandZ pd _ (cutL_eq .even) Q₀) =
      pointsProj (DaggerKaroubi.monoidalDagger d) (plainCutPts pd R u) := by
  rw [stateZReading_G_strandZ, strandConjAt_eq, hQ, pointsProj, pointsProj, Preadditive.sum_comp,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [plainCutPts, (DaggerKaroubi.monoidalDagger d).adjoint_comp, adjoint_cutOutEven]
  simp only [Category.assoc]
  rfl

section Coords

variable {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ} {sN : ℂ}
  (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k)

/-- **The parity of the coordinate algebra is trivial.** -/
theorem plainCutPoints_γ : (coordAlgebra laws hn).γ = 1 := rfl

variable {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))

/-- **The product of the strand at the cut multiplies the points as the coordinate algebra**, at every record
field. -/
theorem plainCutPoints_mul (horth : Palette.PointsOrth R u) (hmul : Palette.MulCoords R u Mp)
    (hNmul : (pointsProj (DaggerKaroubi.monoidalDagger d) u ⊗ₘ pointsProj (DaggerKaroubi.monoidalDagger d) u) ≫
        Palette.mulReadA _ _ R ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u =
      (pointsProj (DaggerKaroubi.monoidalDagger d) u ⊗ₘ pointsProj (DaggerKaroubi.monoidalDagger d) u) ≫
        Palette.mulReadA _ _ R)
    (x y : Fin k → ℂ) :
    (λ_ _).inv ≫ (coordPt (plainCutPts pd R u) (sN • x) ⊗ₘ coordPt (plainCutPts pd R u) (sN • y)) ≫
        (cutReadingB pd R).pointMul (mulS pd Rf) =
      coordPt (plainCutPts pd R u) (sN • (coordAlgebra laws hn).mul x y) := by
  rw [show coordPt (plainCutPts pd R u) (sN • (coordAlgebra laws hn).mul x y) =
      coordPt (plainCutPts pd R u) (sN • ((sN • Mp) *ᵥ vecTensor x y)) from rfl]
  rw [cutPointMul_eq, show mulCut pd R = mulCutAt pd R _ cutL_even_eq from rfl, mulCutAt_eq, coordPt_plainCutPts,
    coordPt_plainCutPts, coordPt_plainCutPts, ← Category.assoc (_ ⊗ₘ _), MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
    cutOutEven_incl, Category.comp_id, Category.comp_id]
  have h := Palette.prodStates_coordPt horth hmul hNmul (sN • x) (sN • y)
  rw [Palette.prodStates] at h
  rw [← Category.assoc, ← Category.assoc, Category.assoc (λ_ _).inv, h]
  congr 2
  rw [vecTensor_smul_left, vecTensor_smul_right, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.smul_mulVec]

/-- **The unit of the strand at the cut is the point of the unit of the coordinate algebra**, at every record
field. -/
theorem plainCutPoints_unit (horth : Palette.PointsOrth R u) (hunit : Palette.UnitCoords R u ev)
    (hNunit : Palette.unitReadA _ _ R ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u = Palette.unitReadA _ _ R)
    (hsN : sN ≠ 0) :
    (cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G (unitS pd Rf) =
      coordPt (plainCutPts pd R u) (sN • (coordAlgebra laws hn).u) := by
  rw [show coordPt (plainCutPts pd R u) (sN • (coordAlgebra laws hn).u) =
      coordPt (plainCutPts pd R u) (sN • sN⁻¹ • ev) from rfl, smul_smul, mul_inv_cancel₀ hsN, one_smul]
  rw [cutUnitG_read, Iso.inv_hom_id_assoc, show unitCut pd R = unitCutAt pd R _ cutL_even_eq from rfl, unitCutAt_eq,
    coordPt_plainCutPts, Palette.unitReadA_eq_coordPt horth hunit hNunit]

end Coords

/-- **The points at the cut pass the crossings of the strand with the odd strands literally** when the points of the
read strand pass the crossings of the palette. -/
theorem plainCutPoints_passes (hpass : Palette.PointsPass R u) (o : Bool) (i : Fin k) :
    (stateZReading pd.Z R).PointPasses (plainCutPts pd R u i)
      ((stateZReading pd.Z R).G (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))) :=
  crossZ_pointsPass pd R hpass o i

/-- **The points at the cut pass the crossing of the strand with itself literally** when the points of the read
strand pass the crossings of the palette. -/
theorem plainCutPoints_passesA (hpass : Palette.PointsPass R u) (i : Fin k) :
    (stateZReading pd.Z R).PointPasses (plainCutPts pd R u i)
      ((stateZReading pd.Z R).G (crossAZ pd _ (cutL_eq .even))) :=
  crossAZ_pointPasses pd R _ cutL_even_eq (hpass _ i)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
