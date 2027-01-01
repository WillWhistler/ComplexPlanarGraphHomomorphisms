module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutVecUnitLawsB
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutBends

@[expose] public section

attribute [local simp] Function.swap

/-!
# The unit law of the pure bends for matrix units multiplying the letters

Lemma 17.27 (a pure cup has entry `[J(a) = rev c]`), Section 17 (the bends carry the units of their first leg to the
transposed units of their second).

A cup of a word `y x` central for the strand has its vector multiplied alike by a left unit on `y` and the right unit
on `x` (`RegularFibre.cup_outer`); a cup balanced in the middle has it multiplied alike by a right unit on `y` and the
left unit on `x` (`balance_out_adj`, through the reversed units, so no unit need be self-adjoint). Read on the blocks
of the cup these are the slides of the units of the first leg to the transposed units of the second (`vecUnit_bend`,
`hmBend`), at the cut for the units of the pair fibre (`cutF_unitBend`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette)
open Matrix
open scoped Kronecker

universe u v

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

section Generic

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB pd).dim W W)} {Rg : RegularFibre (cutPalB pd) J₀}
  (Pp : PlainPalette Rg line neutral evenSort reader)
  {carrier : PLetter Lf.period → Prop} [DecidablePred carrier]
  {actL : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y)}
  {actR : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y)}
  {Blk : Type} {B : ℕ} {x : Blk → Fin B → Fin B → ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ}

/-- **The unit law of the pure bends for matrix-unit vectors** (`hmBend`). -/
theorem vecUnit_bend (hcA : carrier (cutL .even)) (hcX : ∀ o, carrier (cutL (.odd o)))
    (hadjL : ∀ y, carrier y → ∀ i p q (a b : J₀),
      (Rg.leftMulMat (actL y) (x i p q a) b)ᴴ = Rg.leftMulMat (actL y) (x i q p a) b)
    (hadjR : ∀ y, carrier y → ∀ i p q (a b : J₀),
      (Rg.rightMulMat (actR y) (x i p q b) a)ᴴ = Rg.rightMulMat (actR y) (x i q p b) a)
    (hO : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) c, ActsOn c → QBendOuter T actL actR R c)
    (hM : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) c, ActsOn c → QBendMid T actL actR R c) :
    UnitLawBend T Pp (vecUnitL carrier actL x) (vecUnitR carrier actR x) := by
  intro extra R c hc i p q l m
  have hcc : carrier (someL (physLetterT T R) ((physRoles T R).letter (CompiledLetter.dualL c))) ∧
      carrier (someL (physLetterT T R) ((physRoles T R).letter c)) := by
    rcases hc with rfl | ⟨o, rfl⟩
    · exact ⟨hcA, hcA⟩
    · exact ⟨hcX (!o), hcX o⟩
  set σ := someL (physLetterT T R)
  set ω : (cutPalB pd).homSpan .empty (ofList σ [(physRoles T R).letter (CompiledLetter.dualL c),
      (physRoles T R).letter c]) := ⟨(cutLB T R).cupF c, ((cutLB T R).cupF_real c).mem⟩
  have hO1 := oneIso_conjTranspose_mul Pp.fibre σ ((physRoles T R).letter c) m l
  have hO2 := oneIso_mul_conjTranspose Pp.fibre σ ((physRoles T R).letter c) m l
  rw [cupKB_eq_cupComp (physRoles T R) Pp (cutLB T R) c l m]
  set HL : ∀ z : Fin (physTables T R).letters, ∀ a b : J₀, Matrix (Rg.Idx (.letter (σ z)) a b)
      (Rg.Idx (.letter (σ z)) a b) ℂ := fun z a b => vecUnitL (Rg := Rg) carrier actL x (σ z) i p q a b with hHL
  set HR : ∀ z : Fin (physTables T R).letters, ∀ a b : J₀, Matrix (Rg.Idx (.letter (σ z)) a b)
      (Rg.Idx (.letter (σ z)) a b) ℂ := fun z a b => vecUnitR (Rg := Rg) carrier actR x (σ z) i p q a b with hHR
  constructor
  · have hv := RegularFibre.cup_outer Rg σ Pp (fun z => actL (σ z)) (fun z => actR (σ z)) (x i p q) HL HR _ _ ω
      (hO R c hc) (vecUnitL_carrier hcc.1 i p q) (vecUnitR_carrier hcc.2 i p q) l
    have hb := RegularFibre.cup_blocks Rg σ Pp HL HR _ _ ω l hv m
    have hs := RegularFibre.shapeAt_single_unitRInv Rg σ Pp HR ((physRoles T R).letter c) m l
    rw [← oneIso_eq_unitRInv] at hs
    rw [← Matrix.mul_assoc, hb, Matrix.mul_assoc, RegularFibre.slide_transpose hO1 hO2 hs, ← Matrix.mul_assoc]
  · have hm := RegularFibre.balance_out_adj Rg σ Pp HR (fun z => actR (σ z)) (fun z => actL (σ z)) (x i q p) ω
      (hM R c hc) HL _ _ [] rfl
      (fun a b => (congrArg conjTranspose (vecUnitR_carrier hcc.1 i p q a b)).trans (hadjR _ hcc.1 i p q a b))
      (fun a b => (congrArg conjTranspose (vecUnitL_carrier hcc.2 i p q a b)).trans (hadjL _ hcc.2 i p q a b)) l l
    have hv := congrArg (fun M => M *ᵥ Pi.single (Rg.unitPt l) 1) hm
    simp only [← mulVec_mulVec] at hv
    have hb := RegularFibre.cup_blocks Rg σ Pp HR HL _ _ ω l hv m
    have hs := RegularFibre.shapeAt_single_unitRInv Rg σ Pp HL ((physRoles T R).letter c) m l
    rw [← oneIso_eq_unitRInv] at hs
    rw [← Matrix.mul_assoc, hb, Matrix.mul_assoc, RegularFibre.slide_transpose hO1 hO2 hs, ← Matrix.mul_assoc]

end Generic

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))}
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  {Mv : FermionMove Pl fo ε} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ}

/-- **The unit law of the pure bends for the units at the cut** (`hmBend`). -/
theorem cutF_unitBend (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (hx : RegularFibre.VecUnits ((cutFibreF pd R Mv).mulFam (mulF pd)) ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd))
      ((cutFibreF pd R Mv).unitVec (unitF pd)) x) :
    UnitLawBend T (cutPlainF pd R Mv) (cutUnitLF pd R Mv x) (cutUnitRF pd R Mv x) :=
  vecUnit_bend T (cutPlainF pd R Mv) cutCarrier_even cutCarrier_odd (cutF_adjL hRP hx) (cutF_adjR hRP hx)
    (fun Rf c hc => cut_bendOuter pd R T Rf (qActL pd) (qActR pd) (qActL_even pd) (qActR_even pd) (qActL_odd pd)
      (qActR_odd pd) c hc)
    (fun Rf c hc => cut_bendMid pd R T Rf (qActL pd) (qActR pd) (qActL_even pd) (qActR_even pd) (qActL_odd pd)
      (qActR_odd pd) c hc)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
