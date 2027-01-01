module

public import SymPlGH.Paper.Section17StepsClosuresAtPairs
public import SymPlGH.Paper.Section17StepsUnitsAtCutShared

/-!
# Lemma 17.21 (ii) and (iii) on the shared data of the records at the fermionic cut

On the shared data of the records assembly at the cut (`FermionCutShared`), whose COPY cup of the strand is standard,
at every palette data of the cut the closures of the rows of letters are partial traces in the fibre over the pairs,
and every moment line has, for each face label `a`, a coordinate space of dimension one between `a` and one face label
and zero between `a` and the others (`ClosuresShared`, `closuresShared_of`).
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

/-- The clauses of Lemma 17.21 (ii) and (iii) at every palette data of the cut, in the fibre over the pairs. -/
def ClosuresProp : Prop :=
  ∀ pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀,
    SymPlGH.Paper.Section17.RowClosuresF pd R Mv ∧
    ∀ (ℓ : LineLetter Lf.period) (a : J₀),
      ∃! b : J₀, Module.finrank ℂ ((cutFibreF pd R Mv).Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) a b → ℂ) = 1 ∧
        ∀ c, c ≠ b →
          Module.finrank ℂ ((cutFibreF pd R Mv).Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) a c → ℂ) = 0

/-- **The shared data of the records at the cut with Lemma 17.21 (ii) and (iii) in the fibre over the pairs.** -/
def ClosuresShared {D : ℕ} [NeZero D]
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
    PLift (ClosuresProp R Mv)

/-- Lemma 17.21 (ii) and (iii) on the shared data, from the standard COPY cup of the strand. -/
def closuresShared_of {D : ℕ} [NeZero D]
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
    (sh : FermionCutShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)) :
    ClosuresShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c) :=
  ⟨sh, ⟨fun pd => ⟨SymPlGH.Paper.Section17.rowClosuresF pd R Mv sh.hA,
    fun ℓ a => SymPlGH.Paper.Section17.momentLine_unique pd R Mv ℓ a⟩⟩⟩

end Fields

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
