module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgeSourceFields
public import SymPlGH.Evaluation.Symmetric.ReadingSubFibre
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The source facts of the edge at the cut on the fibre over the pairs at the cut

Lemma 17.20, the edge identities. The fibre over the pairs at the cut and the fibre over the
pairs of the palette of the record have the same maps, the same tensor structure (`cutF_J_eq`) and so the same
multiplications by vectors (`cutF_rightMulMat_eq`, `cutF_leftMulMat_eq`). So the source facts of the edge hold on the
fibre over the pairs at the cut: the edge identities in their Ψ-family form (`cutFC_edge_right`,
`cutFC_edge_left`) and the
unitarity of the edge (`cutFC_source_unitary`).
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
open SymPlGH.Evaluation.Ordinary.Palette (statePalette stateZPalette stateZReading recordZReading PLetter stateGenH
  codeFree RoleParity)
open SymPlGH.Algebra.Super (gradingOp)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped Matrix Kronecker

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

open scoped Notation.PD_PW

/-- The fibre over the pairs of the record palette at refined tags. -/
abbrev fibreRZ : RegularFibre (Palette.recordZPalette (PD) (PW) pd.Z) J₀ :=
  ((recordZReading pd.Z R).fermionFibre Mv).pairFibre
/-- The tensor isometry of the fermionic cut fibre is that of the refined record fibre. -/
theorem cutF_J_eq₁ (X Y : Word (PLetter Lf.period)) (a c : J₀) :
    (cutFibreF pd R Mv).J X Y a c = (fibreRZ pd R Mv).J X Y a c :=
  GeneratedReading.toSub_pair_J (recordZReading pd.Z R) (CutGen pd) (cutGen pd) Mv X Y a c

/-- The tensor isometry of the refined record fibre is that of the refined fibre. -/
theorem cutF_J_eq₂ (X Y : Word (PLetter Lf.period)) (a c : J₀) :
    (fibreRZ pd R Mv).J X Y a c = (fibreZ pd R Mv).J X Y a c := by
  unfold fibreRZ Palette.recordZReading
  exact GeneratedReading.toSub_pair_J (stateZReading pd.Z R) _ _ Mv X Y a c

/-- The tensor isometry of the fermionic cut fibre is that of the refined fibre. -/
theorem cutF_J_eq (X Y : Word (PLetter Lf.period)) (a c : J₀) :
    (cutFibreF pd R Mv).J X Y a c = (fibreZ pd R Mv).J X Y a c :=
  (cutF_J_eq₁ pd R Mv X Y a c).trans (cutF_J_eq₂ pd R Mv X Y a c)


/-- Right multiplication in the fermionic cut fibre is that of the refined record fibre. -/
theorem cutF_rightMulMat_eq₁ {X N : Word (PLetter Lf.period)} (ν : (cutPalB pd).homSpan (.tensor X N) X) {b : J₀}
    (u : (cutFibreF pd R Mv).Idx N b b → ℂ) (a : J₀) :
    (cutFibreF pd R Mv).rightMulMat ν u a =
      (fibreRZ pd R Mv).rightMulMat (subMap _ (CutGen pd) (cutGen pd) ν) u a :=
  GeneratedReading.toSub_pair_rightMulMat (recordZReading pd.Z R) (CutGen pd) (cutGen pd) Mv ν u a

/-- Right multiplication in the refined record fibre is that of the refined fibre. -/
theorem cutF_rightMulMat_eq₂ {X N : Word (PLetter Lf.period)}
    (ν : (Palette.recordZPalette (PD) (PW) pd.Z).homSpan (.tensor X N) X) {b : J₀}
    (u : (fibreRZ pd R Mv).Idx N b b → ℂ) (a : J₀) :
    (fibreRZ pd R Mv).rightMulMat ν u a =
      (fibreZ pd R Mv).rightMulMat ⟨ν.1, subPalette_homSpan_le _ _ _ _ _ ν.2⟩ u a := by
  unfold fibreRZ Palette.recordZReading
  exact GeneratedReading.toSub_pair_rightMulMat (stateZReading pd.Z R) _ _ Mv ν u a

/-- Left multiplication in the fermionic cut fibre is that of the refined record fibre. -/
theorem cutF_leftMulMat_eq₁ {N X : Word (PLetter Lf.period)} (μ : (cutPalB pd).homSpan (.tensor N X) X) {a : J₀}
    (u : (cutFibreF pd R Mv).Idx N a a → ℂ) (b : J₀) :
    (cutFibreF pd R Mv).leftMulMat μ u b =
      (fibreRZ pd R Mv).leftMulMat (subMap _ (CutGen pd) (cutGen pd) μ) u b :=
  GeneratedReading.toSub_pair_leftMulMat (recordZReading pd.Z R) (CutGen pd) (cutGen pd) Mv μ u b

/-- Left multiplication in the refined record fibre is that of the refined fibre. -/
theorem cutF_leftMulMat_eq₂ {N X : Word (PLetter Lf.period)}
    (μ : (Palette.recordZPalette (PD) (PW) pd.Z).homSpan (.tensor N X) X) {a : J₀}
    (u : (fibreRZ pd R Mv).Idx N a a → ℂ) (b : J₀) :
    (fibreRZ pd R Mv).leftMulMat μ u b =
      (fibreZ pd R Mv).leftMulMat ⟨μ.1, subPalette_homSpan_le _ _ _ _ _ μ.2⟩ u b := by
  unfold fibreRZ Palette.recordZReading
  exact GeneratedReading.toSub_pair_leftMulMat (stateZReading pd.Z R) _ _ Mv μ u b

variable (o : Bool) (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
  (Rf : PhysRecordField P (physCover T extra)) (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o))))
  (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
  (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)

include hQ in
/-- The fibre of the edge carries right units passing the odd strand to the other side. -/
theorem cutFC_edge_right (t : ZMod 2) (y : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)
    (hy : ∀ a, cutVacF pd R Mv Q₀ a *ᵥ y a = y a) (hpass : CutPassesX pd R Mv o t y) (a e : J₀) :
    (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a e *
        (cutFibreF pd R Mv).rightMulMat (actRX pd o) (y e) a =
      (cutFibreF pd R Mv).leftMulMat (actLX pd o) (cutPsiF pd R Mv o a *ᵥ y a) e * cutParPowX pd R Mv o t a e *
        (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a e := by
  rw [cutF_rightMulMat_eq₁, cutF_leftMulMat_eq₁]
  erw [cutF_rightMulMat_eq₂, cutF_leftMulMat_eq₂]
  exact cutF_edge_right pd R Mv o T Rf h Q₀ hQ t y hy hpass a e

include hQ in
/-- The fibre of the edge carries left units passing the odd strand to the other side. -/
theorem cutFC_edge_left (t : ZMod 2) (y : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)
    (hy : ∀ a, cutVacF pd R Mv Q₀ a *ᵥ y a = y a) (hpass : CutPassesX pd R Mv o t y) (a e : J₀) :
    (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a e *
        (cutFibreF pd R Mv).leftMulMat (actLX pd o) (y a) e =
      (cutFibreF pd R Mv).rightMulMat (actRX pd o) (cutPhiF pd R Mv o e *ᵥ y e) a * cutParPowX pd R Mv o t a e *
        (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a e := by
  rw [cutF_rightMulMat_eq₁, cutF_leftMulMat_eq₁]
  erw [cutF_rightMulMat_eq₂, cutF_leftMulMat_eq₂]
  exact cutF_edge_left pd R Mv o T Rf h Q₀ hQ t y hy hpass a e

/-- The fibre of the edge letter at the cut is unitary. -/
theorem cutFC_source_unitary
    (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x)) (a c : J₀) :
    (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a c = 0 ∨ ∃ κ : ℂ,
      ((cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a c)ᴴ *
          (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a c =
        κ • (cutFibreF pd R Mv).map (cutRPX pd o) a c ∧
      (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a c *
          ((cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a c)ᴴ =
        κ • (cutFibreF pd R Mv).map (cutRPX pd o) a c ∧ κ ≠ 0 ∧ star κ = κ :=
  cutF_source_unitary pd R Mv o T Rf h hRP a c

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
