module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordsPlain
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreConstants
public import SymPlGH.Evaluation.Ordinary.Palette.StateVacPin
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreChart
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreOps
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsX
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsCup
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutBlockLaw
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsBend
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreTagPartners
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutXActFrob
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutGateImpls
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CoordBasis
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgePlainSource
public import SymPlGH.Evaluation.Ordinary.Record.EdgeLetterField
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The inputs of the records assembly at the cut from the normalized block points of a neutral sector

See Lemmas 17.19 and 17.16. The
laws of the inputs of the records assembly at the cut in the plain case other than the code maps and the loop average
(`CutPlainRest`) are the implementers of the coupon maps and the unit laws of the edge, field, leaf and exchange maps;
with the literal code maps, the loop average and matrix units of the neutral algebra they give the laws `CutPlainLaws`
(`CutPlainRest.toLaws`). The coordinates of matrix units of the neutral algebra in orthonormal points are an invertible
square matrix (`matrixUnitCoords_inverse`), so the line implementers of the gates (`cutGateImpls`) exist, and
implementers of the edge with its unit laws (`CutEdgeLaws`) give the laws `CutPlainRest` (`cutPlainRest_of_edge`).

At a reading of the palette with orthonormal points of a neutral sector of the strand passing the crossings literally,
with a unitary matrix of cup coordinates, a coordinate algebra with even blocks of one nonzero dimension, a chart of the
record code letter at the centre projection with algebraic entries, matrix units of the blocks, scaled pins of the
palette grading the read product, and grade factors with label shifts by a bijective grading, the inputs of the
records assembly at the cut by their producers exist (`cutRecordAt_of_centre`) when the scalars of the closed
scalars at the labels factor through a map `y` and the cup weights of the record cup average every function of `y`:
the readings of maps of code legs then factor through `y` (`cutCode_rval_dep`), the edge has implementers with its
unit laws (`exists_cutPlain_edgeLaws`, `cutEdgeSourceP_of_coords`), the code maps of the record are literal at the
product points of the opened points of the code and the normalized block points (`recordZ_opsLiteral_of_centre`), the
controlled projectors have their fields (`cutRQ_fields_at_chart`), and the remaining fields are those of
`cutFields_plain`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- **The closed scalars act at the labels through a map** `y`: the scalar of every closed scalar at a label factors
through `y`. -/
def CutCoeffDep {Y : Type} (y : Lab → Y) : Prop :=
  ∀ E : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ 𝟙_ (DaggerKaroubi d.toComplexDagger), ∃ g : Y → ℂ, ∀ b,
    Pl.coeff b ((λ_ (Pl.obj b)).inv ≫ (E ▷ Pl.obj b) ≫ (λ_ (Pl.obj b)).hom) = g (y b)

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- **The cup weights of the record cup average through a map** `y`: at the base label `x₀` the weighted sum over the
labels of every function of `y` is `qw` times its average over the labels. -/
def CutCupAvg (Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (x₀ : Lab) {Y : Type} (y : Lab → Y) (qw : ℂ) : Prop :=
  ∀ g : Y → ℂ, ∑ b, Palette.cupWeight Pl (recordZReading Z R) (Palette.recordZCupA Z) x₀ b * g (y b) =
    qw * ((Fintype.card Lab : ℂ)⁻¹ * ∑ x, g (y x))

/-- **The readings of a map of code legs at the cut depend on the label through a map when the scalars of the closed
scalars do** (Lemma 17.19): if the scalar at every label of every closed scalar of the reading category factors through
`y`, then at the points `w` the reading of a map of code legs at the label factors through `y`. -/
theorem cutCode_rval_dep {Y : Type} {y : Lab → Y} (hY : CutCoeffDep Pl y)
    {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)
    {X : Word (PLetter Lf.period)} (M : Mat (cutPalB pd).dim X .empty) (hM : M ∈ (cutPalB pd).homSpan X .empty)
    (w : PIdx Dp X) : ∃ g : Y → ℂ, ∀ b, rval (cutCodeFibre pd R Pl O) b M hM w = g (y b) := by
  obtain ⟨g, hg⟩ := hY (Palette.pointState (cutReadingB pd R) O X w ≫ (cutReadingB pd R).G ⟨M, hM⟩ ≫
    (cutReadingB pd R).e₀.hom)
  exact ⟨fun z => star (g z), fun b =>
    (Palette.rval_opened Pl (cutReadingB pd R) O (cutPlain pd R Pl) b M hM w).trans (congrArg star (hg b))⟩

section Tags


variable {D : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
    (R.w (Word.letter (none : PLetter Lf.period))) D)
  {k : ℕ} {u : Fin k → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ}
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (Zb : (coordAlgebra laws hn).EvenBlocks) {cg : ℂ}
  (horth : PointsOrth R u) (hmul : MulCoords R u Mp) (hunit : UnitCoords R u ev)
  {shift : Fin D → Lab → Lab} (HG : GradeTagsA _ _ R Pl (fun t => cg • statePinA _ _ R O₀ t) shift)
  {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx)
  {t₀ : Fin D} (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
  (hP0 : pointsProj (DaggerKaroubi.monoidalDagger d) u = cg • statePinA _ _ R O₀ t₀)
  (hNunit : unitReadA _ _ R ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u = unitReadA _ _ R)
  {Dk : ℕ}
  (zr : ∀ i, centrePt u (Zb.z i) Dk ≫ R.G pd.Z.proj = centrePt u (Zb.z i) Dk)
  (zo : ∀ i j, centrePt u (Zb.z j) Dk ≫ (DaggerKaroubi.monoidalDagger d).adjoint (centrePt u (Zb.z i) Dk) =
    if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (centrePt u (Zb.z i) Dk) ≫ centrePt u (Zb.z i) Dk =
    R.G pd.Z.proj)
  (hpassZ : ∀ j, R.PointPasses (centrePt u (Zb.z j) Dk)
    (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some CompiledLetter.even))))


open scoped Notation.Tu Notation.Rg_Pp Notation.mL_mR SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq


open scoped Notation.Oz_Cf

open SymPlGH.Evaluation.Ordinary.Palette (RoleParity StateMatrixUnits)

/-- **The implementers and the unit laws of the edge, field, leaf and exchange maps at the cut in the plain case**
(Lemma 17.27): the fields of `CutPlainLaws` other than the code maps, the loop average, the cups sliding the tags,
the laws of the strand, of the actions of `X` and of the swaps, and the unit laws of the matrix units of the split,
cup, cap, block and bend maps. -/
structure CutPlainRest {B : ℕ} (f : Fin Zb.r → Fin B → Fin B → (𝟙_ _ ⟶ R.w αA)) : Type 1 where
  impl : GateImpls (Fin Zb.r) B Lf.period Lab
  hmEdge : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) i p q (a c : Lab),
    cutShape Tu Rf Pp (unitConjF (impl.edgeΨ o a c) mL) (cutSigOut Tu Rf (.edge o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.edge o) h a c =
      cutRoleF Tu Rf Pp (.edge o) h a c * cutShape Tu Rf Pp mR (cutSigIn Tu Rf (.edge o)) 0 i q p a c ∧
    cutShape Tu Rf Pp (unitConjF (impl.edgeΦ o a c) mR) (cutSigOut Tu Rf (.edge o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.edge o) h a c =
      cutRoleF Tu Rf Pp (.edge o) h a c * cutShape Tu Rf Pp mL (cutSigIn Tu Rf (.edge o)) 0 i q p a c
  hmEvenField : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (r : Fin Lf.period)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.evenField r)))) i p q (a c : Lab),
    cutShape Tu Rf Pp (unitConjF (impl.evenFieldL r a c) mL) (cutSigOut Tu Rf (.evenField r)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.evenField r) h a c =
      cutRoleF Tu Rf Pp (.evenField r) h a c * cutShape Tu Rf Pp mL (cutSigIn Tu Rf (.evenField r)) 1 i p q a c ∧
    cutShape Tu Rf Pp (unitConjF (impl.evenFieldR r a c) mR) (cutSigOut Tu Rf (.evenField r)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.evenField r) h a c =
      cutRoleF Tu Rf Pp (.evenField r) h a c * cutShape Tu Rf Pp mR (cutSigIn Tu Rf (.evenField r)) 1 i p q a c
  hmOddField : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.oddField r o)))) i p q (a c : Lab),
    cutShape Tu Rf Pp (unitConjF (impl.oddFieldL r o a c) mL) (cutSigOut Tu Rf (.oddField r o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.oddField r o) h a c =
      cutRoleF Tu Rf Pp (.oddField r o) h a c * cutShape Tu Rf Pp mL (cutSigIn Tu Rf (.oddField r o)) 1 i p q a c ∧
    cutShape Tu Rf Pp (unitConjF (impl.oddFieldR r o a c) mR) (cutSigOut Tu Rf (.oddField r o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.oddField r o) h a c =
      cutRoleF Tu Rf Pp (.oddField r o) h a c * cutShape Tu Rf Pp mR (cutSigIn Tu Rf (.oddField r o)) 1 i p q a c
  hmOddLeaf : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.oddLeaf r o)))) i p q (a c : Lab),
    cutRoleF Tu Rf Pp (.oddLeaf r o) h a c *
        cutShape Tu Rf Pp (unitConjF (impl.oddLeaf r o a c) mL) (cutSigIn Tu Rf (.oddLeaf r o)) 1 i p q a c =
      cutRoleF Tu Rf Pp (.oddLeaf r o) h a c * cutShape Tu Rf Pp mR (cutSigIn Tu Rf (.oddLeaf r o)) 1 i p q a c
  hmExch : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (ℓ : LineLetter Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.exch ℓ o)))) i p q (a c : Lab),
    cutShape Tu Rf Pp (unitConjF (impl.exchL ℓ o a c) mL) (cutSigOut Tu Rf (.exch ℓ o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.exch ℓ o) h a c =
      cutRoleF Tu Rf Pp (.exch ℓ o) h a c * cutShape Tu Rf Pp mL (cutSigIn Tu Rf (.exch ℓ o)) 1 i p q a c ∧
    cutShape Tu Rf Pp (unitConjF (impl.exchR ℓ o a c) mR) (cutSigOut Tu Rf (.exch ℓ o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.exch ℓ o) h a c =
      cutRoleF Tu Rf Pp (.exch ℓ o) h a c * cutShape Tu Rf Pp mR (cutSigIn Tu Rf (.exch ℓ o)) 1 i p q a c

/-- **The laws at the cut in the plain case** from the laws given by their producers, the cups sliding the tags, the
literal code maps and the loop average; the strand, action and swap laws hold at the cut (`cutStrandLaws_of`,
`cutXActLaws_of`, `cutSwapLaws_of`); the unit laws of the split, cup, cap, block and bend maps hold for matrix units of
the neutral algebra (`cutUnits_split`, `cutUnits_cup`, `cutUnits_cap`, `cutUnits_block`, `cutUnits_bend`). -/
def CutPlainRest.toLaws {B : ℕ} {f : Fin Zb.r → Fin B → Fin B → (𝟙_ _ ⟶ R.w αA)} {Gl : Type}
    [CommGroup Gl] [MulAction Gl Lab] {gtr : Fin D → Gl} {hgtr : Function.Bijective gtr}
    (L : CutPlainRest pd R Pl laws hn Zb f) (hf : StateMatrixUnits _ _ R f) (hAw : pd.Aw = αA)
    (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (hC3 : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
        (g : cutGy (D * (Zb.r * Zb.r)) (cutA Tu Rf))
        (l m : Lab),
      cutTagFib pd R Pl Oz (cutA Tu Rf) g l m *
          cupKBA (physRoles Tu Rf) (Pp).fibre (physLetterT Tu Rf) (cutLB Tu Rf) l m =
        cupKBA (physRoles Tu Rf) (Pp).fibre (physLetterT Tu Rf) (cutLB Tu Rf) l m *
          (cutTagFib pd R Pl Oz (cutA Tu Rf) (cutIotaA gtr hgtr Zb.r (cutA Tu Rf) g) m l)ᵀ)
      (hOps : OpsLiteral ((Palette.recordZReading pd.Z R).openedCodeFibre Pl Oz
      (barePlain ((Palette.recordZReading pd.Z R).regularFibre Pl)))
      (Palette.recordZCodeOps _ _ pd.Z pd.cCopy pd.cCounit))
    (x₀ : Lab) (Y : Type) (y : Lab → Y) (qw : ℂ) (hqw : qw ≠ 0)
    (hdep : ∀ (m : ℕ) (N : Mat (cutPalB pd).dim (kWord (ι := CompiledLetter Lf.period) m) .empty)
      (_ : RReal (F := cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ pd.Z) N)
      (hN : N ∈ (cutPalB pd).homSpan (kWord (ι := CompiledLetter Lf.period) m) .empty)
      (w : PIdx (D * (Zb.r * Zb.r)) (kWord (ι := CompiledLetter Lf.period) m)),
      ∃ g : Y → ℂ, ∀ b, rval Cf b N hN w = g (y b))
    (hwt : ∀ g : Y → ℂ, ∑ b, loopWeight (Pp).fibre pd.ω pd.ω_memB x₀ b * g (y b) =
      qw * ((Fintype.card Lab : ℂ)⁻¹ * ∑ x, g (y x))) :
    CutPlainLaws pd R Pl O₀ laws hn Zb zr zo zs f gtr hgtr where
  hAw := hAw
  impl := L.impl
  x₀ := x₀
  Y := Y
  y := y
  qw := qw
  hqw := hqw
  hOps := hOps
  hC3 := hC3
  hstrand := fun Rf hc hr hw₁ hw₂ hv₀ hv₁ => cutStrandLaws_of pd _ Rf R hc hr hw₁ hw₂ hv₀ hv₁
  hactX := fun Rf o hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ hc hr hw₁ hw₂ hv₀ hv₁ =>
    cutXActLaws_of pd R _ Rf hRP o hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ hc hr hw₁ hw₂ hv₀ hv₁
  hswap := fun Rf ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂ hc hr hw₁ hw₂ hv₀ hv₁ =>
    cutSwapLaws_of pd _ Rf R ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂ hc hr hw₁ hw₂ hv₀ hv₁
  hmSplit := cutUnits_split (pd := pd) (Rd := R) (T := _) (Pl := Pl) hf
  hmCup := cutUnits_cup (pd := pd) (Rd := R) (T := _) (Pl := Pl) hf
  hmCap := cutUnits_cap (pd := pd) (Rd := R) (T := _) (Pl := Pl) hf
  hmEdge := L.hmEdge
  hmEvenField := L.hmEvenField
  hmOddField := L.hmOddField
  hmOddLeaf := L.hmOddLeaf
  hmExch := L.hmExch
  hmBlock := cutUnits_block (pd := pd) (Rd := R) (T := _) (Pl := Pl) f
  hmBend := cutUnits_bend (pd := pd) (Rd := R) (T := _) (Pl := Pl) hf
  hdep := hdep
  hwt := hwt

/-- **The unit laws of the edge maps at the cut** for implementers `Ψ`, `Φ` of the edge (Section 17): the
output units of the edge conjugated by `Ψ` (by `Φ`) at its labels intertwine the edge map with the right (left) input
units, the field `hmEdge` of `CutPlainRest`. -/
def CutEdgeLaws {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} (f : Blk → Fin B → Fin B → (𝟙_ _ ⟶ R.w αA))
    (edgeΨ edgeΦ : Bool → Lab → Lab → UnitImpl Blk B) : Prop :=
  ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) (i : Blk) (p q : Fin B) (a c : Lab),
    cutShape Tu Rf Pp (unitConjF (edgeΨ o a c) mL) (cutSigOut Tu Rf (.edge o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.edge o) h a c =
      cutRoleF Tu Rf Pp (.edge o) h a c * cutShape Tu Rf Pp mR (cutSigIn Tu Rf (.edge o)) 0 i q p a c ∧
    cutShape Tu Rf Pp (unitConjF (edgeΦ o a c) mR) (cutSigOut Tu Rf (.edge o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.edge o) h a c =
      cutRoleF Tu Rf Pp (.edge o) h a c * cutShape Tu Rf Pp mL (cutSigIn Tu Rf (.edge o)) 0 i q p a c

include horth in
/-- **The coordinates of matrix units of the neutral algebra are an invertible square matrix**: matrix units `f` of the
blocks of size `B`, `B²` the dimension of every block, whose diagonal units of a block sum to its block state, with
`f_{lpq} = s Σ_n c_{lpq}(n) u_n` for orthonormal points `u`, have linearly independent coordinates `s c` (between two
diagonal units a combination of the units reads off one coefficient, and no unit vanishes since no block state does),
as many as the points (`card_matrixUnits`), so they have a two-sided inverse (`exists_inverse_coords`). -/
theorem matrixUnitCoords_inverse {B : ℕ} {f : Fin Zb.r → Fin B → Fin B → (𝟙_ _ ⟶ R.w αA)}
    (hf : StateMatrixUnits _ _ R f) (hkB : ∀ l, Zb.k l = B ^ 2)
    (hblk : ∀ l, ∑ p, f l p p = Palette.centreBlockState u laws hn Zb l) {cc : Fin Zb.r → Fin B → Fin B → Fin k → ℂ}
    (hfc : ∀ l p q, f l p q = sN • coordPt u (cc l p q)) (hsN : sN ≠ 0) :
    ∃ D : Fin k → Fin Zb.r × Fin B × Fin B → ℂ,
      (∀ t w, ∑ m, (sN • cc t.1 t.2.1 t.2.2) m * D m w = if t = w then 1 else 0) ∧
        ∀ l m, ∑ t, D l t * (sN • cc t.1 t.2.1 t.2.2) m = if l = m then 1 else 0 := by
  have h1 := Palette.reading_unit_ne_zero R
  have hne : ∀ i, ∑ p, f i p p ≠ 0 := fun i h0 => by
    rw [hblk i, Palette.centreBlockState] at h0
    have h := coordPt_injective horth h1 (h0.trans (map_zero (coordPt u)).symm)
    exact Zb.ne i ((smul_eq_zero.mp h).resolve_left hsN)
  have hli : LinearIndependent ℂ (fun t : Fin Zb.r × Fin B × Fin B => sN • cc t.1 t.2.1 t.2.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    obtain ⟨i, p, q⟩ := t
    have hs : ∑ x : Fin Zb.r × Fin B × Fin B, g x • f x.1 x.2.1 x.2.2 =
        coordPt u (∑ x : Fin Zb.r × Fin B × Fin B, g x • (sN • cc x.1 x.2.1 x.2.2)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, hfc, map_smul]
    have hz := hf.sandwich_sum g i p q
    rw [hs, hg, map_zero, Palette.prodStates_zero_left, Palette.prodStates_zero_right] at hz
    exact (smul_eq_zero.mp hz.symm).resolve_right (hf.ne_zero hne i p q)
  exact exists_inverse_coords _ hli (card_matrixUnits Zb hkB)

include horth in
/-- **The implementers and the unit laws of the field, leaf and exchange maps at the cut, from implementers of the
edge** (Section 17): for matrix units of the neutral algebra with coordinates in
orthonormal points `u` (an invertible square matrix, `matrixUnitCoords_inverse`) and a map of the palette reading as a
nonzero multiple of the projection onto the points, the line implementers of the gates (`cutGateImpls`) satisfy the
laws of the field, leaf and exchange maps (`cutUnits_evenFieldL`, `cutUnits_oddFieldL`, `cutUnits_exchL`,
`cutUnits_exchR`, `cutUnits_oddLeaf`; the right sides of the fields are trivial), so implementers of the edge with its
unit laws give the laws `CutPlainRest`. -/
theorem cutPlainRest_of_edge {B : ℕ} [NeZero B] {f : Fin Zb.r → Fin B → Fin B → (𝟙_ _ ⟶ R.w αA)}
    (hf : StateMatrixUnits _ _ R f) (hkB : ∀ l, Zb.k l = B ^ 2)
    (hblk : ∀ l, ∑ p, f l p p = Palette.centreBlockState u laws hn Zb l) {cc : Fin Zb.r → Fin B → Fin B → Fin k → ℂ}
    (hfc : ∀ l p q, f l p q = sN • coordPt u (cc l p q)) (hsN : sN ≠ 0)
    {x : (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).homSpan αA αA}
    {c₀ : ℂ} (hc : c₀ ≠ 0) (hx : ∀ a : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA,
      a ≫ R.G x = c₀ • (a ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u))
    {edgeΨ edgeΦ : Bool → Lab → Lab → UnitImpl (Fin Zb.r) B} (hE : CutEdgeLaws pd R Pl f edgeΨ edgeΦ) :
    Nonempty (CutPlainRest pd R Pl laws hn Zb f) := by
  obtain ⟨D, hMD, hDM⟩ := matrixUnitCoords_inverse R laws hn Zb horth hf hkB hblk hfc hsN
  have hfe : f = fun i p q => coordPt u ((fun t : Fin Zb.r × Fin B × Fin B => sN • cc t.1 t.2.1 t.2.2) (i, p, q)) :=
    funext fun i => funext fun p => funext fun q => (hfc i p q).trans (map_smul (coordPt u) sN (cc i p q)).symm
  subst hfe
  have hB : 0 < B := Nat.pos_of_ne_zero (NeZero.ne B)
  exact ⟨{
    impl := cutGateImpls R horth hMD hDM hf hc hx hB Pl edgeΨ edgeΦ
    hmEdge := hE
    hmEvenField := fun Rf r h i p q a c =>
      ⟨cutUnits_evenFieldL pd R horth hMD hDM hf hc hx hB Pl Tu Rf r h i p q a c,
        cutUnits_evenFieldR pd R Pl Tu _ Rf r h i p q a c⟩
    hmOddField := fun Rf r o h i p q a c =>
      ⟨cutUnits_oddFieldL pd R horth hMD hDM hf hc hx hB Pl Tu Rf r o h i p q a c,
        cutUnits_oddFieldR pd R Pl Tu _ Rf r o h i p q a c⟩
    hmOddLeaf := fun Rf r o h i p q a c => cutUnits_oddLeaf pd R horth hMD hDM hf hc hx hB Pl Tu Rf r o h i p q a c
    hmExch := fun Rf ℓ o h i p q a c =>
      ⟨cutUnits_exchL pd R horth hMD hDM hf hc hx hB Pl Tu Rf ℓ o h i p q a c,
        cutUnits_exchR pd R horth hMD hDM hf hc hx hB Pl Tu Rf ℓ o h i p q a c⟩ }⟩

end Tags

section Centre

open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open SymPlGH.Evaluation.Ordinary.Palette (StateMatrixUnits)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA Notation.dK
set_option hygiene false in
local notation "cZc" => ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star sN)⁻¹)
set_option hygiene false in
local notation "cUc" => (star sN * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ)))
set_option hygiene false in
local notation "pdc" => cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZ (cZc * cZc)⁻¹ (cUc * cUc)⁻¹ cA cX cV sc
set_option hygiene false in
local notation "pdz" => cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZ (cZc * cZc)⁻¹ (cUc * cUc)⁻¹
  (readANorm cg sN Dk) (Palette.readXNorm c cg⁻¹ (sN * ((Real.sqrt Dk : ℝ) : ℂ)))
  (star cUc * star cUc * ((Zb.r : ℂ) * Zb.r))⁻¹ (cutScaleOf sT sF)

/-- **The constants of the normalized block points are algebraic**: the copy constant `(c_Z²)⁻¹` for
`c_Z = D^(-1/2) s̄⁻¹` and the read unit constant `star c_U` for `c_U = s̄ D^(1/2)`, for `s` the square root of a natural
number. -/
theorem cutCentreConsts_mem_algNum {sN : ℂ} {m : ℕ} (hsNe : sN = ((Real.sqrt m : ℝ) : ℂ)) (Dk : ℕ) :
    ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹ * (star sN)⁻¹) * (((Real.sqrt Dk : ℝ) : ℂ)⁻¹ * (star sN)⁻¹))⁻¹ ∈ algNum ∧
      star (star sN * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ))) ∈ algNum := by
  subst hsNe
  have hs : star ((Real.sqrt m : ℝ) : ℂ) ∈ algNum :=
    SymPlGH.Evaluation.Odd.Overlap.ShiftClock.star_mem_algNum (Palette.sqrtNat_mem_algNum m)
  have hz : ((Real.sqrt Dk : ℝ) : ℂ)⁻¹ * (star ((Real.sqrt m : ℝ) : ℂ))⁻¹ ∈ algNum :=
    mul_mem (inv_mem (Palette.sqrtNat_mem_algNum Dk)) (inv_mem hs)
  exact ⟨inv_mem (mul_mem hz hz), Palette.centreConst_mem_algNum m Dk⟩

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- **The read vacuum and the neutral projection at the vacuum grade**: the read code vacuum is the opened point `t₀`
and the projection onto the points `u` is the scaled pin `cg P_{t₀}`. -/
def CutVacuumPin {D : ℕ} (O₀ : OpenedPoints dK (R.w (Word.letter (none : PLetter Lf.period))) D) {k : ℕ}
    (u : Fin k → (𝟙_ _ ⟶ R.w αA)) (cg : ℂ) (t₀ : Fin D) : Prop :=
  R.e₀.inv ≫ R.G (stateCodeVacuum _ _) = O₀.pt t₀ ∧ pointsProj dK u = cg • statePinA _ _ R O₀ t₀

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- **The scaled pins grade the read product along a commutative cancellative product of grades** with unit `t₀`,
and the scaled pin at `t₀` absorbs the read unit. -/
def CutPinMul {D : ℕ} (O₀ : OpenedPoints dK (R.w (Word.letter (none : PLetter Lf.period))) D) (cg : ℂ) (t₀ : Fin D)
    (mulIdx : Fin D → Fin D → Fin D) : Prop :=
  unitReadA _ _ R ≫ (cg • statePinA _ _ R O₀ t₀) = unitReadA _ _ R ∧
    GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx ∧ (∀ w, mulIdx t₀ w = w) ∧
    (∀ w, mulIdx w t₀ = w) ∧ (∀ g h, mulIdx g h = mulIdx h g) ∧
    (∀ g h k, mulIdx (mulIdx g h) k = mulIdx g (mulIdx h k)) ∧ (∀ g h k, mulIdx g k = mulIdx h k → g = h)

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- **The scaled pins are an orthogonal self-adjoint family adding up to the identity**, and the addition constant
`c` is a nonzero algebraic number. -/
def CutPinFamily {D : ℕ} (O₀ : OpenedPoints dK (R.w (Word.letter (none : PLetter Lf.period))) D) (cg c : ℂ) : Prop :=
  (∀ g g', (cg • statePinA _ _ R O₀ g) ≫ (cg • statePinA _ _ R O₀ g') =
      if g = g' then cg • statePinA _ _ R O₀ g else 0) ∧
    ∑ g, cg • statePinA _ _ R O₀ g = 𝟙 _ ∧
    (∀ g, (dK).adjoint (cg • statePinA _ _ R O₀ g) = cg • statePinA _ _ R O₀ g) ∧ c ≠ 0 ∧ c ∈ algNum

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- **The scaled pins are the grade tags of the labels** with label shifts the action of a grading `gtr`, and the
pinned read maps are supported on the shifts. -/
def CutPinTags {D : ℕ} (O₀ : OpenedPoints dK (R.w (Word.letter (none : PLetter Lf.period))) D) (cg : ℂ)
    {Gl : Type} [CommGroup Gl] [MulAction Gl Lab] (gtr : Fin D → Gl) (shift : Fin D → Lab → Lab) : Prop :=
  GradeTagsA _ _ R Pl (fun t => cg • statePinA _ _ R O₀ t) shift ∧ (∀ t a, shift t a = gtr t • a) ∧
    ∀ t, Pl.LabelSupport (R.pinned O₀ (Palette.stateReadA _ _) t) (shift t)

set_option linter.unusedVariables false in
/-- **The inputs of the records assembly at the cut from the normalized block points of a neutral
sector** Lemmas 17.19 and 17.16: at orthonormal points `u` of a neutral sector of the strand passing
the crossings literally, with
product and unit coordinates, pin scale `c'`, a unitary matrix of cup coordinates and a coordinate algebra with even
blocks of one nonzero dimension `D`, at a chart `Z` of the record code letter at the centre projection with algebraic
entries, with matrix units of the blocks of size `B`, the scaled pins `c_g P_t` of the palette at the opened points of
the code an orthogonal self-adjoint family adding up to the identity, grading the read product, absorbing the read
unit at the neutral point and with label supports their shifts by a bijective grading, the opened points of the code
passing the code maps and adding along the products of the grades, and a standard read cup of the strand, the inputs
at the cut by their producers (`CutRecordAt`) exist when the scalars of the closed scalars at the labels factor
through `y` and the cup weights of the record cup average every function of `y` over the labels. -/
theorem cutRecordAt_of_centre {D : ℕ} [NeZero D]
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {k : ℕ} {u : Fin k → (𝟙_ _ ⟶ R.w αA)} {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ}
    {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
    (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (Zb : (coordAlgebra laws hn).EvenBlocks)
    (horth : PointsOrth R u) (hmul : MulCoords R u Mp) (hunit : UnitCoords R u ev)
    {c' : ℂ} (hpin : Palette.PinScales R u c') (hc' : star c' = c') (hpass : Palette.PointsPass R u)
    (hC : (cupCoord Mp ev)ᴴ * cupCoord Mp ev = 1)
    (hscale : Palette.pzScale (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) * c' ^ 20 = sN * star sN)
    {mN : ℕ} (hsNe : sN = ((Real.sqrt mN : ℝ) : ℂ)) (hsN : sN ≠ 0) (hm : Zb.r ≠ 0)
    {Dk : ℕ} (hk : ∀ l, Zb.k l = Dk) (hD : Dk ≠ 0)
    (Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
    (hZ : Z.proj = Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    {cg : ℂ} (hcg : cg ≠ 0)
    (hcgd : cg = ((Real.sqrt (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).atoms.d : ℝ) : ℂ))
    {t₀ : Fin D} (hV : CutVacuumPin R O₀ u cg t₀) {mulIdx : Fin D → Fin D → Fin D}
    (hM : CutPinMul R O₀ cg t₀ mulIdx) {c : ℂ} (hF : CutPinFamily R O₀ cg c)
    (hadd : Palette.AddPassLiteral _ _ R O₀ c mulIdx)
    (hKK : Palette.CodePassLiteral _ _ R O₀)
    (hlet : ∀ y, Palette.PassLiteral _ _ R O₀ (.letter (some y)) (Palette.stateCodePassage _ _ (.letter (some y))))
    (hcopy : Palette.CopyPassLiteral _ _ R O₀) (hcounit : Palette.CounitPassLiteral _ _ R O₀)
    {B : ℕ} [NeZero B] (f : Fin Zb.r → Fin B → Fin B → (𝟙_ _ ⟶ R.w αA)) (hf : StateMatrixUnits _ _ R f)
    (hkB : ∀ l, Zb.k l = B ^ 2) (hblk : ∀ l, ∑ p, f l p p = Palette.centreBlockState u laws hn Zb l)
    (cc : Fin Zb.r → Fin B → Fin B → Fin k → ℂ) (hfc : ∀ l p q, f l p q = sN • coordPt u (cc l p q))
    {Gl : Type} [CommGroup Gl] [Fintype Gl] [DecidableEq Gl] [MulAction Gl Lab] (gtr : Fin D → Gl)
    (hgtr : Function.Bijective gtr) (htm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t) (ht₀ : gtr t₀ = 1)
    {shift : Fin D → Lab → Lab} (hT : CutPinTags R Pl O₀ cg gtr shift) (hdual : ∀ c, Pl.HasDual c)
    (hcup : CupStandard (R.regularFibre Pl) (Palette.stateCupA (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    (x₀ : Lab) (Y : Type) (y : Lab → Y) {qw : ℂ} (hqw : qw ≠ 0)
    (hdepY : CutCoeffDep Pl y) (hwtZ : CutCupAvg R Pl Z x₀ y qw) :
    Nonempty (CutRecordAt.{u, v} Lf hdiag scale frt hr₀ hrh₀ hW₀) := by
  unfold CutVacuumPin at hV
  unfold CutPinMul at hM
  unfold CutPinFamily at hF
  unfold CutPinTags at hT
  obtain ⟨hvac, hP0⟩ := hV
  obtain ⟨hNunit, hgm, hl, hr, hcomm, hassoc, hcancel⟩ := hM
  obtain ⟨hcomp, htot, hadj, hc, hca⟩ := hF
  obtain ⟨HG, hshift, hA⟩ := hT
  have hcross := Palette.crossFlips_of_pass hpass
  have zr := fun i => Palette.centre_zr Z R horth hpin hc' hmul hunit hcross hC laws hn Zb hk hscale hZ i
  have zo := Palette.centre_zo R horth laws hn Zb hk
  have zs := Palette.centre_zs Z R horth hpin hc' hmul hunit hcross hC laws hn Zb hk hscale hZ
  have hNunit' : unitReadA _ _ R ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u = unitReadA _ _ R :=
    (congrArg (unitReadA _ _ R ≫ ·) hP0).trans hNunit
  have hN0 := Palette.neutralPin_of_eq horth hgm hl hP0
  have hsD : ((Real.sqrt Dk : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast Nat.pos_of_ne_zero hD
  have hcZ' : cZc ≠ 0 := mul_ne_zero (inv_ne_zero hsD) (inv_ne_zero (star_ne_zero.mpr hsN))
  have hcU : star cUc ≠ 0 :=
    star_ne_zero.mpr (mul_ne_zero (star_ne_zero.mpr hsN) (mul_ne_zero (inv_ne_zero hsD) (Nat.cast_ne_zero.mpr hD)))
  obtain ⟨hcopyA, hcZa⟩ := cutCentreConsts_mem_algNum hsNe Dk
  have hcga : cg ∈ algNum := by rw [hcgd]; exact Palette.sqrtNat_mem_algNum _
  have hsNa : sN ∈ algNum := by rw [hsNe]; exact Palette.sqrtNat_mem_algNum _
  have hQ₀ : R.G (Palette.stateVacPin _ _) = cg • statePinA _ _ R O₀ t₀ := by
    rw [hcgd]; exact Palette.stateVacPin_read _ _ R O₀ hvac
  have hA' : ∀ t, Pl.LabelSupport (R.pinned O₀ (Palette.stateReadA _ _) t) (fun a => gtr t • a) :=
    fun t => (funext (hshift t)) ▸ hA t
  have hsA : ∀ g h, (fun a => gtr (mulIdx g h) • a) = (fun a => gtr h • a) ∘ (fun a : Lab => gtr g • a) :=
    fun g h => funext fun a => by
      change gtr (mulIdx g h) • a = gtr h • gtr g • a
      rw [htm, mul_comm, SemigroupAction.mul_smul]
  obtain ⟨sT, sF, -, -, -, -, rq⟩ := cutRQ_fields_at_chart R Pl Z hZalg hZ O₀ laws hn Zb horth hmul hunit HG hgm hl
    hr hN0 hNunit' zr zo zs hsN hD hpass hcomm hassoc hcancel (hlet .even) hc hadd (inv_ne_zero hcg)
    (fun g => Palette.pinned_eq_smul_pin R O₀ hcg g) htot hvac hcU
    (fun i => Palette.unitReadA_centrePt R hunit laws hn Zb hk hsN i) hm (Palette.stateVacPin _ _)
    (Palette.stateVacPin_host _ _) hQ₀ f (fun i p q => sN • cc i p q)
    (fun i p q => (hfc i p q).trans (map_smul (coordPt u) sN (cc i p q)).symm) hblk hsA hA' hcomp hadj
    (Palette.statePZ_mul_self_of_centre horth hpin hc' hmul hunit hcross hC laws hn Zb hk hscale)
    (cUc * cUc)⁻¹ (inv_mul_cancel₀ (mul_ne_zero hcZ' hcZ')) hcopyA hKK hlet hcopy
    (fun i => by
      rw [hZ]
      exact Palette.centrePt_coproduct horth hpin hc' hmul hunit hcross hC laws hn Zb hk hscale hsN hD i)
    hcga hsNa hca (inv_mem hcga) hcZa
  have hOps := Palette.recordZ_opsLiteral_of_centre Z R O₀ horth hpin hc' hmul hunit hC laws hn Zb hk hscale Pl
    (barePlain ((recordZReading Z R).regularFibre Pl)) hKK hlet hcopy hcounit hZ hpass hsN hD
  have hvp : ∀ a : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA,
      a ≫ R.G (Palette.stateVacPin _ _) = a ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u := fun a => by
    rw [hQ₀.trans hP0.symm]
  obtain ⟨Dc, -, hDM⟩ := matrixUnitCoords_inverse R laws hn Zb horth hf hkB hblk hfc hsN
  have hfc' : ∀ i p q, f i p q =
      coordPt u ((fun t : Fin Zb.r × Fin B × Fin B => sN • cc t.1 t.2.1 t.2.2) (i, p, q)) :=
    fun i p q => (hfc i p q).trans (map_smul (coordPt u) sN (cc i p q)).symm
  obtain ⟨eΨ, eΦ, hE⟩ := exists_cutPlain_edgeLaws (pd := pdz) (Pl := Pl)
    (T := PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) hf (fun _ => rfl) (Nat.pos_of_ne_zero (NeZero.ne B))
    (cutEdgeSourceP_of_coords (cc := fun t : Fin Zb.r × Fin B × Fin B => sN • cc t.1 t.2.1 t.2.2) horth hDM hpass
      hvp (fun _ => rfl) hfc')
    (edgeLetter_val_eq (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀))
  obtain ⟨Lr⟩ := cutPlainRest_of_edge pdz R Pl laws hn Zb horth hf hkB hblk hfc hsN one_ne_zero
    (fun a => (hvp a).trans (one_smul ℂ _).symm) hE
  have hinv := gradeIdxInv_iff gtr hgtr htm hl
  have L := CutPlainRest.toLaws _ _ _ _ _ _ _ zr zo zs Lr hf rfl (fun _ => rfl)
    (fun Rf g l m => cutCup_tagSlide _ R Pl _ Rf
      (cutTagFib _ R Pl (cutProductPoints _ R O₀ laws hn Zb zr zo zs) _)
      (cutIotaA gtr hgtr Zb.r _) (fun g => Palette.tagA R O₀ u laws hn Zb cg (cutGyA _ g))
      (fun g a b => (cutTagFib_even _ R Pl _ g a b).trans (cutTagA_fibre _ R Pl O₀ laws hn Zb horth hmul hunit HG hgm
        hl hr hN0 hNunit' zr zo zs (fun j => Palette.centrePt_passes laws hn Zb hpass _ j) hsN hD (fun _ => rfl) _ a b))
      (fun g => Palette.tagA_cup_slide laws hn Zb horth hmul hunit HG hgm hl hr hN0 hNunit' hsN
        (Palette.gradeIdxInv hgtr) hinv (gradeIdxInv_involutive gtr hgtr) (cutGyA _ g)
        (cutGyA _ (cutIotaA gtr hgtr Zb.r _ g))
        ((congrArg (fun w => (finProdFinEquiv.symm w).1) ((congrArg (cutGyA _) (cutIotaA_even gtr hgtr Zb.r g)).trans
          (Equiv.apply_symm_apply _ _))).trans (tagSwap_fst gtr hgtr Zb.r _))
        ((congrArg (fun w => finProdFinEquiv.symm (finProdFinEquiv.symm w).2)
          ((congrArg (cutGyA _) (cutIotaA_even gtr hgtr Zb.r g)).trans (Equiv.apply_symm_apply _ _))).trans
          (tagSwap_blocks gtr hgtr Zb.r _)))
      g l m)
    hOps x₀ Y y qw hqw
    (fun m N _ hN w => cutCode_rval_dep _ R Pl hdepY (cutProductPoints _ R O₀ laws hn Zb zr zo zs) N hN w)
    (fun g => (Finset.sum_congr rfl fun b _ => congrArg (· * g (y b))
      (cutLoopWeight_record _ R Pl _ _ (Palette.recordZCupA Z).2 x₀ b)).trans (hwtZ g))
  obtain ⟨F⟩ := cutFields_plain _ R Pl O₀ laws hn Zb horth hmul hunit HG hgm hl hr hP0 hNunit' zr zo zs
    (fun j => Palette.centrePt_passes laws hn Zb hpass _ j) hsN hD hm
    (cX := Palette.readXNorm c cg⁻¹ (sN * ((Real.sqrt Dk : ℝ) : ℂ)))
    (cV := (star cUc * star cUc * ((Zb.r : ℂ) * Zb.r))⁻¹) (sc := cutScaleOf sT sF) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)
    gtr hgtr hshift htm ht₀ f hf hblk (fun l p q => ⟨_, (hfc l p q).trans (map_smul (coordPt u) sN _).symm⟩) hkB
    hdual hcup rq L
  exact ⟨{
    pd := _
    Q := Q
    d := d
    R := R
    Lab := Lab
    Pl := Pl
    Dp := D * (Zb.r * Zb.r)
    O := cutProductPoints _ R O₀ laws hn Zb zr zo zs
    Blk := Fin Zb.r
    B := B
    f := f
    F := F }⟩

end Centre

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
