module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutXActLaws
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutVecUnitLaws
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFibre
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairNeutralUnits

/-!
# The matrix units of the neutral fibre on the letters at the cut, over the pairs

See Lemmas 17.27 and 17.16.

On the fibre over the pairs at the cut let `x_{ipq}` be matrix-unit vectors of the fibre of `A` for the product `mulF`,
the cup and the unit `unitF` (`VecUnits`), homogeneous of the degrees `π_p + π_q`. Their left and right multiplications
through the actions `qActL`, `qActR` of the strand on the letters carrying matrix units (`cutUnitLF`, `cutUnitRF`) are
matrix units resolving the identity on `A` (`cutF_matrixUnitActsA`, the field `hmActA`) and resolving the read
projection on the typed `X` and its dual (`cutF_matrixUnitActsX`, the field `hmActX`), of the degrees `π_p + π_q`
(`cutF_unitPar`, the field `hmPar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter)
open SymPlGH.Algebra.Super (gradingOp sgn)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix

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
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

/-- The letters carrying matrix units at the cut: `A`, the typed `X` and its dual. -/
def CutCarrier (y : PLetter Lf.period) : Prop := y = cutL .even ∨ ∃ o, y = cutL (.odd o)

instance : DecidablePred (CutCarrier (Lf := Lf)) := fun y => by unfold CutCarrier; infer_instance

/-- The strand letter is a carrier letter at the cut. -/
theorem cutCarrier_even : CutCarrier (Lf := Lf) (cutL .even) := Or.inl rfl

/-- Every odd letter is a carrier letter at the cut. -/
theorem cutCarrier_odd (o : Bool) : CutCarrier (Lf := Lf) (cutL (.odd o)) := Or.inr ⟨o, rfl⟩

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)

/-- **The left units at the cut on the fibre over the pairs**: the left multiplications by `x_{ipq}` through the
actions of the strand on the letters carrying matrix units. -/
abbrev cutUnitLF := vecUnitL (Rg := cutFibreF pd R Mv) CutCarrier (qActL pd) x

/-- **The right units at the cut on the fibre over the pairs.** -/
abbrev cutUnitRF := vecUnitR (Rg := cutFibreF pd R Mv) CutCarrier (qActR pd) x

/-- The left units at the strand are left multiplications by the matrix units. -/
theorem cutUnitLF_even (i : Blk) (p q : Fin B) (a b : J₀) :
    cutUnitLF pd R Mv x (cutL .even) i p q a b =
      (cutFibreF pd R Mv).vecL ((cutFibreF pd R Mv).mulFam (mulF pd)) (x i p q a) b := by
  rw [cutUnitLF, vecUnitL_carrier cutCarrier_even, qActL_even, ← RegularFibre.vecL_mulFam]

/-- The right units at the strand are right multiplications by the matrix units. -/
theorem cutUnitRF_even (i : Blk) (p q : Fin B) (a b : J₀) :
    cutUnitRF pd R Mv x (cutL .even) i p q a b =
      (cutFibreF pd R Mv).vecR ((cutFibreF pd R Mv).mulFam (mulF pd)) (x i p q b) a := by
  rw [cutUnitRF, vecUnitR_carrier cutCarrier_even, qActR_even, ← RegularFibre.vecR_actFam]

/-- The left units at an odd letter are left actions by the matrix units. -/
theorem cutUnitLF_odd (o : Bool) (i : Blk) (p q : Fin B) (a b : J₀) :
    cutUnitLF pd R Mv x (cutL (.odd o)) i p q a b =
      (cutFibreF pd R Mv).vecL (fun a c => (cutFibreF pd R Mv).map (actLX pd o) a c) (x i p q a) b := by
  rw [cutUnitLF, vecUnitL_carrier (cutCarrier_odd o), qActL_odd, ← RegularFibre.vecL_actFam]

/-- The right units at an odd letter are right actions by the matrix units. -/
theorem cutUnitRF_odd (o : Bool) (i : Blk) (p q : Fin B) (a b : J₀) :
    cutUnitRF pd R Mv x (cutL (.odd o)) i p q a b =
      (cutFibreF pd R Mv).vecR (fun a c => (cutFibreF pd R Mv).map (actRX pd o) a c) (x i p q b) a := by
  rw [cutUnitRF, vecUnitR_carrier (cutCarrier_odd o), qActR_odd, ← RegularFibre.vecR_actFam]

variable {x}
  (hx : RegularFibre.VecUnits ((cutFibreF pd R Mv).mulFam (mulF pd)) ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd))
    ((cutFibreF pd R Mv).unitVec (unitF pd)) x)

include hx in
/-- **The units on `A` at the cut are matrix units resolving the identity** (the field `hmActA`). -/
theorem cutF_matrixUnitActsA : MatrixUnitActs (cutUnitLF pd R Mv x) (cutUnitRF pd R Mv x) (cutL .even) :=
  have hS := cut_strandLawsF pd R
  RegularFibre.vecUnits_matrixUnitActs hx ((cutFibreF pd R Mv).actLaws_strand hS.1 hS.2.1 hS.2.2.1 hS.2.2.2) _ _
    (fun i p q l m => cutUnitLF_even pd R Mv x i p q l m)
    (fun i p q l m => cutUnitRF_even pd R Mv x i p q l m)

include hx in
/-- **The units on the typed `X` and its dual at the cut are matrix units resolving the read projection** (the field
`hmActX`; Lemma 17.27), when the read projections of the palette are those of the
record palette. -/
theorem cutF_matrixUnitActsX (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (o : Bool) :
    MatrixUnitActsP (cutUnitLF pd R Mv x) (cutUnitRF pd R Mv x) (cutL (.odd o))
      (fun l m => (cutFibreF pd R Mv).map ⟨pd.RP (compiledLetterIdx Lf.period (.odd o)), pd.RP_memB _⟩ l m) :=
  RegularFibre.vecUnits_matrixUnitActsP hx (cutXActLaws pd R hRP (cutFibreF pd R Mv) o) _ _
    (fun i p q l m => cutUnitLF_odd pd R Mv x o i p q l m) (fun i p q l m => cutUnitRF_odd pd R Mv x o i p q l m)

/-- **The units at the cut have the degrees `π_p + π_q`** (the field `hmPar`), for homogeneous matrix-unit
vectors. -/
theorem cutF_unitPar (upar : Blk → Fin B → ZMod 2)
    (hxpar : ∀ i p q a, gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter qStrandL) a a) *ᵥ x i p q a =
      sgn (upar i p + upar i q) • x i p q a) :
    ∀ c : CompiledLetter Lf.period, ActsOn c → ∀ i p q (a b : J₀),
      gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL c)) a b) * cutUnitLF pd R Mv x (cutL c) i p q a b *
          gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL c)) a b) =
        sgn (upar i p + upar i q) • cutUnitLF pd R Mv x (cutL c) i p q a b ∧
      gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL c)) a b) * cutUnitRF pd R Mv x (cutL c) i p q a b *
          gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL c)) a b) =
        sgn (upar i p + upar i q) • cutUnitRF pd R Mv x (cutL c) i p q a b := by
  intro c hc i p q a b
  rcases hc with rfl | ⟨o, rfl⟩
  · rw [cutUnitLF_even, cutUnitRF_even]
    exact RegularFibre.vecUnits_grading (R := cutFibreF pd R Mv) (x := fun _ => x i)
      (cutFermionFibre pd R Mv).pairPar
      (cutFermionFibre pd R Mv).pair_hparJ (upar i) (fun _ p q b => hxpar i p q b)
      (fun a c => (cutFermionFibre pd R Mv).pair_hparMap _ a c)
      (fun a c => (cutFermionFibre pd R Mv).pair_hparMap _ a c) i p q a b
  · rw [cutUnitLF_odd, cutUnitRF_odd]
    exact RegularFibre.vecUnits_grading (R := cutFibreF pd R Mv) (x := fun _ => x i)
      (cutFermionFibre pd R Mv).pairPar
      (cutFermionFibre pd R Mv).pair_hparJ (upar i) (fun _ p q b => hxpar i p q b)
      (fun a c => (cutFermionFibre pd R Mv).pair_hparMap _ a c)
      (fun a c => (cutFermionFibre pd R Mv).pair_hparMap _ a c) i p q a b

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
