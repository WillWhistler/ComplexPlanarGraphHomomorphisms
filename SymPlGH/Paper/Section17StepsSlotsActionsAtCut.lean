module

public import SymPlGH.Paper.Section17StepsUnitsAtCutAt
public import SymPlGH.Paper.Section17SlotsOddWire

/-!
# Lemma 17.21 (i), the two actions, and (iv), the slots of the odd wire, at every fermionic cut (type M)

In the coordinates of the algebra of grade zero given by matrix-unit vectors `x_{ipq}` in the fibre over the pairs at
the cut (`UnitsSharedM`): on the coordinate space of the colour wire between any two face labels the left
multiplications by the `x_{ipq}(a)` and the right multiplications by the `x_{ipq}(b)` are actions of matrix units that
commute and respect adjoints (Lemma 17.21 (i), first sentence); on the coordinate space of the odd wire and of its
reverse between any two face labels the two actions commute, respect adjoints and give a row slot, a multiplicity slot
and a column slot (Lemma 17.21 (iv)). Both hold at every fermionic cut (`slots_actions_at`).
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
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart statePalette PointsOrth GradeFactorsA GradedMulR statePinA
  unitReadA PointsPass superBlockState evenBlockCoord stateCodeVacuum StateMatrixUnits RoleParity)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open SymPlGH.CopyPartition (SpecialDaggerFrobeniusMatrix)
open SymPlGH.Algebra.Super (sgn gradingOp)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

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

set_option hygiene false in
local notation "PD" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "PW" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "dK" => DaggerKaroubi.monoidalDagger d
set_option hygiene false in
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))
set_option hygiene false in
local notation "Tu" => PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀


section Fields

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option hygiene false in
local notation "Ec" => SuperPoints.coordEquiv hP eqv s laws hn
set_option hygiene false in
local notation "cbS" => (s * ((Real.sqrt Dk : ℝ) : ℂ))
set_option hygiene false in
local notation "cCS" => ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star s)⁻¹)
set_option hygiene false in
local notation "cZS" => star (star s * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ)))
set_option hygiene false in
local notation "pdM" => cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZproj (cCS * cCS)⁻¹ sh.cCounit
  (Palette.readBNorm cg cbS) (Palette.readXNorm c cg⁻¹ cbS) (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹

/-- The clause of Lemma 17.21 (i) on the two actions on the colour wire between `a` and `b`, at matrix-unit vectors
`x` of the algebra of grade zero. -/
def ColourActs (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀) {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
    {x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ}
    (hx : RegularFibre.VecUnits ((cutFibreF pd R Mv).mulFam (mulF pd)) ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd))
      ((cutFibreF pd R Mv).unitVec (unitF pd)) x) (a b : J₀) : Prop :=
  (∀ s t s' t' v, (SymPlGH.Paper.Section17.actsUnitsL (cutF_matrixUnitActsA pd R Mv hx) a b).E s t
      ((SymPlGH.Paper.Section17.actsUnitsR (cutF_matrixUnitActsA pd R Mv hx) a b).E s' t' v) =
    (SymPlGH.Paper.Section17.actsUnitsR (cutF_matrixUnitActsA pd R Mv hx) a b).E s' t'
      ((SymPlGH.Paper.Section17.actsUnitsL (cutF_matrixUnitActsA pd R Mv hx) a b).E s t v)) ∧
  (SymPlGH.Paper.Section17.actsUnitsL (cutF_matrixUnitActsA pd R Mv hx) a b).RespectsAdjoints ∧
  (SymPlGH.Paper.Section17.actsUnitsR (cutF_matrixUnitActsA pd R Mv hx) a b).RespectsAdjoints

/-- The clause of Lemma 17.21 (iv) on the odd wire (`o = false`) and its reverse (`o = true`) between `a` and `b`, at
matrix-unit vectors `x` of the algebra of grade zero, at palette data whose read projections are those of its chart. -/
def OddSlots (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀) {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
    [NeZero B] {x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ}
    (hx : RegularFibre.VecUnits ((cutFibreF pd R Mv).mulFam (mulF pd)) ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd))
      ((cutFibreF pd R Mv).unitVec (unitF pd)) x)
    (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x)) (o : Bool) (a b : J₀) :
    Prop :=
  SymPlGH.Paper.Section17.ProjSlots _ (cutF_matrixUnitActsX pd R Mv hx hRP o) a b

/-- The clauses of Lemma 17.21 (i), the two actions, and (iv) at the shared data `sh`, type M. -/
def SlotsProp {D : ℕ} [NeZero D]
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R) M eu)
    {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ}
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1)
    (hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n)
    (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks) {Dk : ℕ} (cg : ℂ) {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} (Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    (sh : FermionCutShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)) : Prop :=
  ∀ (B : ℕ) [NeZero B], Dk = B ^ 2 →
    ∃ (Z : ZChart (PD) (PW)) (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
      (hZproj : Z.proj = Palette.statePZ (PD) (PW)) (upar : Fin Zb.r → Fin B → ZMod 2)
      (cu : Fin Zb.r → Fin B → Fin B → Fin (hP.coordAlgebra eqv s laws hn).N → ℂ),
      StarMatrixUnits (hP.coordAlgebra eqv s laws hn) cu ∧ (∀ l, ∑ p, cu l p p = Zb.z l) ∧
      ∃ (sT sF : ℂ)
        (hx : RegularFibre.VecUnits ((cutFibreF (pdM (cutScaleOf sT sF)) R Mv).mulFam (mulF (pdM (cutScaleOf sT sF))))
          ((cutFibreF (pdM (cutScaleOf sT sF)) R Mv).cupVec (mulF (pdM (cutScaleOf sT sF)))
            (unitF (pdM (cutScaleOf sT sF))))
          ((cutFibreF (pdM (cutScaleOf sT sF)) R Mv).unitVec (unitF (pdM (cutScaleOf sT sF))))
          (fun l p q b => (cutReadingB (pdM (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (cu l p q) b)),
      (∀ l p q b, gradingOp ((cutFermionFibre (pdM (cutScaleOf sT sF)) R Mv).pairPar (.letter qStrandL) b b) *ᵥ
          (cutReadingB (pdM (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (cu l p q) b =
        sgn (upar l p + upar l q) • (cutReadingB (pdM (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (cu l p q) b) ∧
      (∀ a b : J₀, ColourActs R Mv (pdM (cutScaleOf sT sF)) hx a b) ∧
      ∀ (o : Bool) (a b : J₀), OddSlots R Mv (pdM (cutScaleOf sT sF)) hx (fun _ => rfl) o a b

/-- **The shared data with Lemma 17.21 (i), the two actions, and (iv)**: `UnitsSharedM` with, at the matrix-unit
vectors, the two actions on the colour wire and the three slots of the odd wire and its reverse between any two face
labels. -/
def SlotsActionsM {D : ℕ} [NeZero D]
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R) M eu)
    {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ}
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1)
    (hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n)
    (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks) {Dk : ℕ} (cg : ℂ) {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} (Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε) : Type 1 :=
  (sh : FermionCutShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)) ×
    PLift (SlotsProp R Mv O₀ hP eqv laws hn Zb cg Bf sh)

set_option maxHeartbeats 4000000 in
/-- Lemma 17.21 (i), the two actions, and (iv) from the matrix-unit vectors of `UnitsSharedM`. -/
theorem slotsProp_of {D : ℕ} [NeZero D]
    {O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D}
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    {hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R) M eu}
    {n : ℕ} {eqv : Fin m ⊕ Fin m' ≃ Fin n} {s : ℂ}
    {laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1}
    {hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n}
    {Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks} {Dk : ℕ} {cg : ℂ} {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} {Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε}
    (us : UnitsSharedM R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)) :
    SlotsProp R Mv O₀ hP eqv laws hn Zb cg Bf us.1 := by
  intro B _ hDk
  rcases us.2.down B hDk with ⟨Z, hZalg, hZproj, upar, cu, hcu, hcz, sT, sF, hx, hpar, _⟩
  refine ⟨Z, hZalg, hZproj, upar, cu, hcu, hcz, sT, sF, hx, hpar, fun a b => ?_, fun o a b => ?_⟩
  · exact SymPlGH.Paper.Section17.cutF_colourWire_actions _ R Mv hx a b
  · exact SymPlGH.Paper.Section17.cutF_oddWire_slots _ R Mv hx (fun _ => rfl) o a b

/-- Lemma 17.21 (i), the two actions, and (iv) from the matrix-unit vectors of `UnitsSharedM`, as data. -/
def slotsActions_of {D : ℕ} [NeZero D]
    {O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D}
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    {hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R) M eu}
    {n : ℕ} {eqv : Fin m ⊕ Fin m' ≃ Fin n} {s : ℂ}
    {laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1}
    {hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n}
    {Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks} {Dk : ℕ} {cg : ℂ} {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} {Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε}
    (us : UnitsSharedM R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)) :
    SlotsActionsM R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c) :=
  ⟨us.1, ⟨slotsProp_of R Mv us⟩⟩

end Fields

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
