module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFibre

/-!
# Operators at positions of record words on the fermionic fibre at the cut

See Lemmas 17.16 and 17.27.

The fibres of the morphisms between readings of words commute with the move of the fermion
(`GeneratedReading.fibreMor_fermionMoveMat`), in particular the matrix units of the neutral algebra on the letters
(`cutUnitL_moveEquivariant`, `cutUnitR_moveEquivariant`). For families on the letters commuting with the move, read
block by block on the fermionic fibre, a matrix unit at a position of a record word (`cutShape`) and a grade reader at
a position (`cutGrade`) are those of the regular fibre read block by block (`cutShapeF_eq`, `cutGradeF_eq`), and so is
the fibre of a coupon map (`cutRoleF_pair`). So every identity of products of these operators at all labels of the
regular fibre holds at all pairs (`liftPair_mul_eq`).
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
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity)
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
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

/-- **The left matrix units of the neutral algebra commute with the move of the fermion.** -/
theorem cutUnitL_moveEquivariant {Blk : Type} {B : ℕ}
    (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (y : PLetter Lf.period) (i : Blk) (p q : Fin B) :
    (cutFermionFibre pd R Mv).MoveEquivariant (cutUnitL pd R Pl f y i p q) := fun a c =>
  (cutReadingB pd R).fibreMor_fermionMoveMat Mv _ a c

/-- **The right matrix units of the neutral algebra commute with the move of the fermion.** -/
theorem cutUnitR_moveEquivariant {Blk : Type} {B : ℕ}
    (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (y : PLetter Lf.period) (i : Blk) (p q : Fin B) :
    (cutFermionFibre pd R Mv).MoveEquivariant (cutUnitR pd R Pl f y i p q) := fun a c =>
  (cutReadingB pd R).fibreMor_fermionMoveMat Mv _ a c

variable {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))

/-- **A matrix unit at a position of a record word on the fermionic fibre is the one on the regular fibre, block by
block**, for families on the letters commuting with the move. -/
theorem cutShapeF_eq {Blk : Type} {B : ℕ}
    (mF : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀ × Bool,
      Matrix ((cutFibreR pd R Pl).Idx (.letter y) a b) ((cutFibreR pd R Pl).Idx (.letter y) a b) ℂ)
    (hmv : ∀ y i p q, (cutFermionFibre pd R Mv).MoveEquivariant (mF y i p q))
    (w : List (Fin (physTables T Rf).letters)) (k : ℕ) (i : Blk) (p q : Fin B) (a c : J₀) :
    cutShape T Rf (cutPlainF pd R Mv) (fun y i p q => (cutFermionFibre pd R Mv).liftPair (mF y i p q)) w k i p q a c =
      (cutFermionFibre pd R Mv).liftPair (cutShape T Rf (cutPlainR pd R Pl) mF w k i p q) a c :=
  RegularFermionFibre.shapeAt_pair (cutFermionFibre pd R Mv) (cutPlainF pd R Mv) (cutPlainR pd R Pl)
    (someL (physLetterT T Rf)) (fun x a b => mF (someL (physLetterT T Rf) x) i p q a b)
    (fun _ => hmv _ i p q) w k a c

/-- **A grade reader at a position of a record word on the fermionic fibre is the one on the regular fibre, block
by block**, for tags commuting with the move. -/
theorem cutGradeF_eq {Gy : PLetter Lf.period → Type} [∀ y, Fintype (Gy y)] {G : Type} [DecidableEq G]
    (Tf : ∀ y, Gy y → ∀ a b : J₀ × Bool,
      Matrix ((cutFibreR pd R Pl).Idx (.letter y) a b) ((cutFibreR pd R Pl).Idx (.letter y) a b) ℂ)
    (hmv : ∀ y g, (cutFermionFibre pd R Mv).MoveEquivariant (Tf y g)) (grOf : ∀ y, Gy y → G) (h : G)
    (w : List (Fin (physTables T Rf).letters)) (k : ℕ) (a c : J₀) :
    cutGrade T Rf (cutPlainF pd R Mv) (fun y g => (cutFermionFibre pd R Mv).liftPair (Tf y g)) grOf h w k a c =
      (cutFermionFibre pd R Mv).liftPair (cutGrade T Rf (cutPlainR pd R Pl) Tf grOf h w k) a c := by
  have e : ∀ (y : PLetter Lf.period) (a c : J₀),
      tagGradeSum (R := cutFibreF pd R Mv) (fun y g => (cutFermionFibre pd R Mv).liftPair (Tf y g)) grOf y h a c =
        (cutFermionFibre pd R Mv).liftPair (tagGradeSum (R := cutFibreR pd R Pl) Tf grOf y h) a c := fun y a c => by
    unfold tagGradeSum
    exact ((cutFermionFibre pd R Mv).liftPair_sum _ _ a c).symm
  have hmv' : ∀ y, (cutFermionFibre pd R Mv).MoveEquivariant (tagGradeSum (R := cutFibreR pd R Pl) Tf grOf y h) :=
      fun y => (cutFermionFibre pd R Mv).moveEquivariant_sum _ (fun g => Tf y g) (fun g => hmv y g)
  simp only [cutGrade, e]
  exact RegularFermionFibre.shapeAt_pair (cutFermionFibre pd R Mv) (cutPlainF pd R Mv) (cutPlainR pd R Pl)
    (someL (physLetterT T Rf)) (fun x a b => tagGradeSum Tf grOf (someL (physLetterT T Rf) x) h a b)
    (fun _ => hmv' _) w k a c

/-- **The fibre of a coupon map on the fermionic fibre is the one on the regular fibre, block by block.** -/
theorem cutRoleF_pair (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon k))) (a c : J₀) :
    cutRoleF (pd := pd) T Rf (cutPlainF pd R Mv) k h a c =
      (cutFermionFibre pd R Mv).liftPair (cutRoleF (pd := pd) T Rf (cutPlainR pd R Pl) k h) a c :=
  rfl

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
