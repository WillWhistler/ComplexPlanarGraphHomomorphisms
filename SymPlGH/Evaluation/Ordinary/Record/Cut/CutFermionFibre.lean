module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutMatrixUnits
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainEmpty
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairFields
public import SymPlGH.Evaluation.Symmetric.OpenedPointsMove

/-!
# The fermionic fibre of the records assembly at the cut

Theorem 17.23 (the structural opening, the fixed finite orbit and the fermionic fibre), Lemma 17.16 (the fermion
at the selected cut), Lemma 17.19.

Let the labels of a pointed dagger category be pairs `(c, s)` with moves of a fermion (`FermionMove`). The palette of
the records assembly at the cut, read in the regular fibre with the move of the fermion (`cutFermionFibre`), has the
fermionic fibre with its grading forgotten, a regular fibre over the pairs (`cutFibreF`), with the plain palette read
through its fibre (`cutPlainF`). The opened points of the code letter at the first labels of the pairs are its opened
points there (`cutCodeFibreF`); the move of the fermion carries the opened points (`cutCodeFibre_pointsMove`), so the
code maps literal on the regular fibre are literal on the fibre over the pairs (`cutOpsF_literal`). The fields of the
controlled projectors and read projections of the records assembly at all labels of the regular fibre hold at all
pairs (`cutRQF_sum_field`, `cutRQF_projR_field`, `cutRQF_sq_field`, `cutReadProjF_idem`).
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
open SymPlGH.Evaluation.Ordinary.Palette (statePalette)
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
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)

variable (Pl) in
/-- **The regular fibre of the palette of the assembly at the cut** over the labels of the pairs Lemma 17.16. -/
abbrev cutFibreR : RegularFibre (cutPalB pd) (J₀ × Bool) := (cutReadingB pd R).regularFibre Pl

variable (Pl) in
/-- **The plain palette of the assembly on the regular fibre**, read only through its fibre. -/
abbrev cutPlainR :
    PlainPalette (cutFibreR pd R Pl) (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => ∅) :=
  PlainPalette.empty (cutFibreR pd R Pl)

variable (Pl) in
/-- **The code fibre of the regular fibre at the opened points** of the code letter at the cut Theorem 13.16,
on the palette data without lines, neutral letters, even sorts and readers. -/
abbrev cutCodeFibreR : CodeFibre (cutPlainR pd R Pl).fibre Dp :=
  (cutReadingB pd R).openedCodeFibre Pl O (cutPlainR pd R Pl)

/-- **The regular fibre with the move of the fermion of the palette of the assembly at the cut** (Lemma 17.16). -/
abbrev cutFermionFibre : RegularFermionFibre (cutPalB pd) J₀ := (cutReadingB pd R).fermionFibre Mv

/-- **The fermionic fibre of the palette of the assembly at the cut**, its grading forgotten: a regular fibre over
the pairs Lemma 17.16. -/
abbrev cutFibreF : RegularFibre (cutPalB pd) J₀ := (cutFermionFibre pd R Mv).pairFibre

/-- **The plain palette of the assembly on the fermionic fibre**, read only through its fibre. -/
abbrev cutPlainF :
    PlainPalette (cutFibreF pd R Mv) (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => ∅) :=
  PlainPalette.empty (cutFibreF pd R Mv)

/-- **The code fibre at the opened points on the fermionic fibre**: the opened points at the first labels of the
pairs (Lemma 17.16). -/
def cutCodeFibreF : CodeFibre (cutPlainF pd R Mv).fibre Dp :=
  pairCodeFibre (cutFermionFibre pd R Mv) (cutPlainF pd R Mv) (cutPlainR pd R Pl) (cutCodeFibreR pd R Pl O)

/-- **The move of the fermion carries the opened points of the code at the cut.** -/
theorem cutCodeFibre_pointsMove :
    PointsMove (cutFermionFibre pd R Mv) (cutPlainR pd R Pl) (cutCodeFibreR pd R Pl O) := fun c i =>
  (cutReadingB pd R).fermionMoveMat_pointVec Mv O (c, false) i

/-- **The code maps literal on the regular fibre are literal on the fermionic fibre.** -/
theorem cutOpsF_literal (hO : OpsLiteral (cutCodeFibreR pd R Pl O) (cutOpsB pd)) :
    OpsLiteral (cutCodeFibreF pd R Mv O) (cutOpsB pd) :=
  pair_ops_literal _ _ _ _ (cutCodeFibre_pointsMove pd R Mv O) hO

/-- **The components of the controlled projectors sum to the read projections on the fermionic fibre.** -/
theorem cutRQF_sum_field
    (h : ∀ (x : Fin (Fintype.card (CompiledLetter Lf.period))) (a b : J₀ × Bool),
      ∑ v, codeCompOf (cutCodeFibreR pd R Pl O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v) =
        (cutFibreR pd R Pl).map ⟨pd.RP x, pd.RP_memB x⟩ a b)
    (x : Fin (Fintype.card (CompiledLetter Lf.period))) (a b : J₀) :
    ∑ v, codeCompOf (cutCodeFibreF pd R Mv O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v) =
      (cutFibreF pd R Mv).map ⟨pd.RP x, pd.RP_memB x⟩ a b :=
  pair_codeCompOf_sum (cutFermionFibre pd R Mv) (cutPlainF pd R Mv) (cutPlainR pd R Pl) (cutCodeFibreR pd R Pl O)
    _ _ (fun a b => h x a b) a b

/-- **The components of the controlled projectors are absorbed by the read projections on the fermionic fibre.** -/
theorem cutRQF_projR_field
    (h : ∀ (x : Fin (Fintype.card (CompiledLetter Lf.period))) (v : Fin Dp) (a b : J₀ × Bool),
      codeCompOf (cutCodeFibreR pd R Pl O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v) *
          (cutFibreR pd R Pl).map ⟨pd.RP x, pd.RP_memB x⟩ a b =
        codeCompOf (cutCodeFibreR pd R Pl O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v) ∧
      (cutFibreR pd R Pl).map ⟨pd.RP x, pd.RP_memB x⟩ a b *
          codeCompOf (cutCodeFibreR pd R Pl O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v) =
        codeCompOf (cutCodeFibreR pd R Pl O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v))
    (x : Fin (Fintype.card (CompiledLetter Lf.period))) (v : Fin Dp) (a b : J₀) :
    codeCompOf (cutCodeFibreF pd R Mv O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v) *
        (cutFibreF pd R Mv).map ⟨pd.RP x, pd.RP_memB x⟩ a b =
      codeCompOf (cutCodeFibreF pd R Mv O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v) ∧
    (cutFibreF pd R Mv).map ⟨pd.RP x, pd.RP_memB x⟩ a b *
        codeCompOf (cutCodeFibreF pd R Mv O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v) =
      codeCompOf (cutCodeFibreF pd R Mv O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v) :=
  ⟨pair_codeCompOf_mul_map (cutFermionFibre pd R Mv) (cutPlainF pd R Mv) (cutPlainR pd R Pl)
      (cutCodeFibreR pd R Pl O) _ _ v (fun a b => (h x v a b).1) a b,
    pair_map_mul_codeCompOf (cutFermionFibre pd R Mv) (cutPlainF pd R Mv) (cutPlainR pd R Pl)
      (cutCodeFibreR pd R Pl O) _ _ v (fun a b => (h x v a b).2) a b⟩

/-- **The components of the controlled projectors on a typed `X` are scaled idempotents on the fermionic fibre.** -/
theorem cutRQF_sq_field
    (h : ∀ (o : Bool) (v : Fin Dp) (a b : J₀ × Bool),
      codeCompOf (cutCodeFibreR pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
          (Equiv.refl (Fin Dp) v) *
        codeCompOf (cutCodeFibreR pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
          (Equiv.refl (Fin Dp) v) =
      pd.rqScale (compiledLetterIdx Lf.period (.odd o)) •
        codeCompOf (cutCodeFibreR pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
          (Equiv.refl (Fin Dp) v))
    (o : Bool) (v : Fin Dp) (a b : J₀) :
    codeCompOf (cutCodeFibreF pd R Mv O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
        (Equiv.refl (Fin Dp) v) *
      codeCompOf (cutCodeFibreF pd R Mv O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
        (Equiv.refl (Fin Dp) v) =
    pd.rqScale (compiledLetterIdx Lf.period (.odd o)) •
      codeCompOf (cutCodeFibreF pd R Mv O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
        (Equiv.refl (Fin Dp) v) :=
  pair_codeCompOf_sq (cutFermionFibre pd R Mv) (cutPlainF pd R Mv) (cutPlainR pd R Pl) (cutCodeFibreR pd R Pl O)
    _ v _ (fun a b => h o v a b) a b

/-- **The read projections are idempotent on the fermionic fibre.** -/
theorem cutReadProjF_idem
    (h : ∀ (x : Fin (Fintype.card (CompiledLetter Lf.period))) (a b : J₀ × Bool),
      (cutFibreR pd R Pl).map ⟨pd.RP x, pd.RP_memB x⟩ a b * (cutFibreR pd R Pl).map ⟨pd.RP x, pd.RP_memB x⟩ a b =
        (cutFibreR pd R Pl).map ⟨pd.RP x, pd.RP_memB x⟩ a b)
    (x : Fin (Fintype.card (CompiledLetter Lf.period))) (a b : J₀) :
    (cutFibreF pd R Mv).map ⟨pd.RP x, pd.RP_memB x⟩ a b * (cutFibreF pd R Mv).map ⟨pd.RP x, pd.RP_memB x⟩ a b =
      (cutFibreF pd R Mv).map ⟨pd.RP x, pd.RP_memB x⟩ a b :=
  pair_map_idem (cutFermionFibre pd R Mv) (cutPlainF pd R Mv) (cutPlainR pd R Pl) _ (fun a b => h x a b) a b

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
