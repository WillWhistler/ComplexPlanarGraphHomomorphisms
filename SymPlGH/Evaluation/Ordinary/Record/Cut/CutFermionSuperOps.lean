module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFieldsSuper
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreLoop
public import SymPlGH.Evaluation.Ordinary.Palette.StateProductPoints
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The literal code maps and the loop average at the fermionic cut

Section 13, Lemmas 17.15, 17.16 and 17.19 and Theorem 17.23,
Theorems 17.1 and 17.23.

At the normalized graded block points of orthonormal even points the code maps of the record are literal at the
product points of the opened points of the code letter and the pairs of block points, with the copy normalized by the
inverse square of the coproduct constant and the counit by the inverse square of the counit constant
(`cutFermion_opsLiteral`, from `recordZ_opsLiteral_of_points`, `super_zc` and `superCentrePt_counit`). The readings of
a map of code legs at the opened points of the fermionic cut depend on the label through its pair when the closed
scalars do (`cutFermion_rval_dep`), and the loop weights of the record cup at the cut are its cup weights, so they
average through the pairs when the cup weights do (`cutFermion_loopWeight_avg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart statePalette PointsOrth MulCoords UnitCoords PointsPass
  evenBlockCoord)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

open scoped Notation.PD_PW Notation.dK SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

/-! ## The readings at the opened points through the pairs -/

/-- **The readings of a map of code legs at the opened points of the fermionic cut depend on the label through its
pair when the closed scalars do** (Lemma 17.19): if the scalar at every label of every closed scalar factors through
the map `b ↦ y b.1`, so does the reading at the points `w` of every map of code legs. -/
theorem cutFermion_rval_dep (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀) {J₀ : Type} [Fintype J₀]
    [DecidableEq J₀] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)) {Y : Type} (yL : J₀ → Y)
    (hY : ∀ E : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ 𝟙_ (DaggerKaroubi d.toComplexDagger), ∃ g : Y → ℂ, ∀ b,
      Pl.coeff b ((λ_ (Pl.obj b)).inv ≫ (E ▷ Pl.obj b) ≫ (λ_ (Pl.obj b)).hom) = g (yL b.1))
    {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)
    {X : Word (PLetter Lf.period)} (M : Mat (cutPalB pd).dim X .empty) (hM : M ∈ (cutPalB pd).homSpan X .empty)
    (w : PIdx Dp X) : ∃ g : Y → ℂ, ∀ b : J₀ × Bool, rval (cutCodeFibreR pd R Pl O) b M hM w = g (yL b.1) := by
  obtain ⟨g, hg⟩ := hY (Palette.pointState (cutReadingB pd R) O X w ≫ (cutReadingB pd R).G ⟨M, hM⟩ ≫
    (cutReadingB pd R).e₀.hom)
  exact ⟨fun z => star (g z), fun b =>
    (Palette.rval_opened Pl (cutReadingB pd R) O (cutPlainR pd R Pl) b M hM w).trans (congrArg star (hg b))⟩

/-! ## The code maps and the loop at the graded block points -/

section Super

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}

open scoped Notation.zpS_2 Notation.cbS_cCS_etc Notation.pdS

set_option linter.unusedVariables false in
/-- **The code maps of the record are literal at the opened points of the fermionic cut**
(Lemma 17.19 and Theorem 13.16;
Lemma 17.27): at the normalized graded block points of orthonormal even points passing the crossings
literally, with the copy normalized by `(c_Z²)⁻¹` for `c_Z = D^(-1/2) s̄⁻¹` and the counit `c` with
`c (c_U)² = 1` for `c_U = s̄ D^(-1/2) D`, at every scale of the controlled projectors. -/
theorem cutFermion_opsLiteral
    (Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
    (hZproj : Z.proj = Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    {D : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
      (R.w (Word.letter (none : PLetter Lf.period))) D)
    {m m' : ℕ} {U : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)}
    {Mp : Matrix (Fin m) (Fin m × Fin m) ℂ} (hmul : MulCoords R U Mp) {ev : Fin m → ℂ} (hunit : UnitCoords R U ev)
    {A : FinSuperStarAlgebra} (hsp : A.m * A.mᴴ = 1) (Zb : A.EvenBlocks) (e : Fin m ⊕ Fin m' ≃ Fin A.N)
    (hodd : ∀ l j, Zb.z l (e (.inr j)) = 0) {Dk : ℕ} (hk : ∀ l, Zb.k l = Dk) (hD : Dk ≠ 0) {s : ℂ} (hs : s ≠ 0)
    (hMp : ∀ n a b, s • Mp n (a, b) = A.m (e (.inl n)) (e (.inl a), e (.inl b)))
    (hev : ∀ n, s⁻¹ • ev n = A.u (e (.inl n)))
    (hPZ : R.G (Palette.statePZ (PD) (PW)) = pointsProj dK fun l => centrePt U (evenBlockCoord Zb e l) Dk)
    (hpu : PointsPass R U) (cg : ℂ) {c a : ℂ} (cCounit : ℂ)
    (hcCounit : cCounit * ((star s * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ))) *
      (star s * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ)))) = 1)
    (hKK : Palette.CodePassLiteral _ _ R O₀)
    (hlet : ∀ y, Palette.PassLiteral _ _ R O₀ (.letter (some y)) (Palette.stateCodePassage _ _ (.letter (some y))))
    (hcopy : Palette.CopyPassLiteral _ _ R O₀) (hcounit : Palette.CounitPassLiteral _ _ R O₀)
    (sT sF : ℂ) (zr : ∀ i, zpS i ≫ R.G Z.proj = zpS i)
    (zo : ∀ i j, zpS j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) = if i = j then 𝟙 _ else 0)
    (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) ≫ zpS i = R.G Z.proj) :
    OpsLiteral ((Palette.recordZReading Z R).openedCodeFibre Pl
        (cutFermionPoints (pdS (cutScaleOf sT sF)) R O₀ zpS zr zo zs)
        (barePlain ((Palette.recordZReading Z R).regularFibre Pl)))
      (Palette.recordZCodeOps _ _ Z (cCS * cCS)⁻¹ cCounit) := by
  have hsD : (((Real.sqrt Dk : ℝ) : ℂ)⁻¹) ≠ 0 := inv_ne_zero (by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast Nat.pos_of_ne_zero hD)
  have hcS : cCS ≠ 0 := mul_ne_zero hsD (inv_ne_zero (star_ne_zero.mpr hs))
  exact Palette.recordZ_opsLiteral_of_points (Z := Z) (R := R) (O := O₀) (z := zpS) Pl
    (barePlain ((Palette.recordZReading Z R).regularFibre Pl)) (inv_mul_cancel₀ (mul_ne_zero hcS hcS)) hcCounit
    hKK hlet hcopy hcounit zr zo zs (fun b i => Palette.coordPt_passes hpu _ b)
    (fun i => super_zc hsp Zb e hodd hk Z hZproj hPZ hmul hMp hs hD i)
    (fun i => Palette.superCentrePt_counit hsp Zb e hodd hk hunit hev hs i)

set_option linter.unusedVariables false in
/-- **The loop weights at the fermionic cut average through the pairs when the cup weights of the record cup do**
(Lemmas 17.19 and 17.26): the loop weights of the record cup at the cut are its cup weights. -/
theorem cutFermion_loopWeight_avg
    (Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
    (hZproj : Z.proj = Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    {A : FinSuperStarAlgebra} (Zb : A.EvenBlocks) {Dk : ℕ} {s : ℂ} (cg : ℂ) {c a : ℂ} (cCounit : ℂ)
    (x₀ : J₀) {Y : Type} (yL : J₀ → Y) {qw : ℂ}
    (hwtZ : ∀ g : Y → ℂ, ∑ b : J₀ × Bool,
        Palette.cupWeight Pl (Palette.recordZReading Z R) (Palette.recordZCupA Z) (x₀, false) b * g (yL b.1) =
      qw * ((Fintype.card (J₀ × Bool) : ℂ)⁻¹ * ∑ x : J₀ × Bool, g (yL x.1)))
    (sT sF : ℂ) (g : Y → ℂ) :
    ∑ b : J₀ × Bool,
        loopWeight (cutPlainR (pdS (cutScaleOf sT sF)) R Pl).fibre (pdS (cutScaleOf sT sF)).ω
          (pdS (cutScaleOf sT sF)).ω_memB (x₀, false) b * g (yL b.1) =
      qw * ((Fintype.card (J₀ × Bool) : ℂ)⁻¹ * ∑ x : J₀ × Bool, g (yL x.1)) :=
  hwtZ g

end Super

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
