module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreFibre

/-!
# Lemma 17.17 (CR2) when the odd generator is not present

In the regular fibre of a reading of generated maps over pointed labels, the map `J` of (CR2) is the join
`t ⊗ t' ↦ (1 ⊗ t') t`:

* `plain_coords_juxtaposition`: for words `Y`, `Y'` and face labels `a`, `c`, `J` is a unitary from
  `⊕_b C_{a,b}(Y) ⊗ C_{b,c}(Y')` onto `C_{a,c}(Y Y')`; on the coordinates of `t : a → Y ⊗ b` and `t' : b → Y' ⊗ c` it
  gives the coordinates of `(1 ⊗ t') t` (read on the tensor word); it carries the tensor product of the coordinates of
  `f` and `f'` to the coordinates of `f ⊗ f'`; and the two ways of reading a string of three wires agree;
* `cut_coords_juxtaposition_plain`: the same at the regular fibre of the palette of the assembly at the cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix Word Matrix
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.GeneratedReading
open SymPlGH.Evaluation.Ordinary (relTensorVec)
open scoped Kronecker

section Reading

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (P : PointedLabels d Lab)
  {L : Type} {F : Alphabet L} (R : GeneratedReading d F)

/-- **Lemma 17.17 (CR2), the odd generator not present**: in the regular fibre of a reading over pointed labels, `J`
is a unitary from `⊕_b C_{a,b}(Y) ⊗ C_{b,c}(Y')` onto `C_{a,c}(Y Y')`; it is the map `t ⊗ t' ↦ (1 ⊗ t') t`; it carries
the tensor product of the coordinates of `f` and `f'` to the coordinates of `f ⊗ f'`; and the two ways of reading a
string of three wires agree. -/
theorem plain_coords_juxtaposition :
    (∀ (X Y : Word L) (a c : Lab),
      ((R.regularFibre P).J X Y a c)ᴴ * (R.regularFibre P).J X Y a c = 1 ∧
        (R.regularFibre P).J X Y a c * ((R.regularFibre P).J X Y a c)ᴴ = 1) ∧
    (∀ (X Y : Word L) (a b c : Lab) (t : P.obj a ⟶ R.w X ⊗ P.obj b) (t' : P.obj b ⟶ R.w Y ⊗ P.obj c),
      (R.regularFibre P).J X Y a c *ᵥ
          relTensorVec b (coord (R.basis P X a b) ((P.rowState a).vector _ t))
            (coord (R.basis P Y b c) ((P.rowState b).vector _ t')) =
        coord (R.basis P (.tensor X Y) a c)
          ((P.rowState a).vector _ ((t ≫ (R.w X ◁ t') ≫ (α_ (R.w X) (R.w Y) (P.obj c)).inv) ≫
            ((R.e X Y).inv ▷ P.obj c)))) ∧
    (∀ {X X' Y Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y') (a c b : Lab)
      (x : (R.regularFibre P).Idx X a b → ℂ) (y : (R.regularFibre P).Idx Y b c → ℂ),
      (R.regularFibre P).map ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩ a c *ᵥ
          ((R.regularFibre P).J X Y a c *ᵥ relTensorVec b x y) =
        (R.regularFibre P).J X' Y' a c *ᵥ
          relTensorVec b ((R.regularFibre P).map f a b *ᵥ x) ((R.regularFibre P).map g b c *ᵥ y)) ∧
    (∀ (X Y Z : Word L) (a b c e : Lab) (x : (R.regularFibre P).Idx X a b → ℂ)
      (y : (R.regularFibre P).Idx Y b c → ℂ) (z : (R.regularFibre P).Idx Z c e → ℂ),
      (R.regularFibre P).map ⟨ofEquiv (Equiv.prodAssoc (Word.Index F.dim X) (Word.Index F.dim Y)
          (Word.Index F.dim Z)), F.read_mem (.assoc X Y Z)⟩ a e *ᵥ
        ((R.regularFibre P).J (.tensor X Y) Z a e *ᵥ
          relTensorVec c ((R.regularFibre P).J X Y a c *ᵥ relTensorVec b x y) z) =
      (R.regularFibre P).J X (.tensor Y Z) a e *ᵥ
        relTensorVec b x ((R.regularFibre P).J Y Z b e *ᵥ relTensorVec c y z)) := by
  refine ⟨fun X Y a c => R.fibreJ_unitary P X Y a c, fun X Y a b c t t' => ?_,
    fun f g a c b x y => R.fibreJ_natural P f g a c b x y,
    fun X Y Z a b c e x y z => R.fibreJ_assoc P X Y Z a b c e x y z⟩
  exact (R.fibreJ_mulVec P X Y a c b _ _).trans (congrArg (coord (R.basis P (.tensor X Y) a c))
    ((congrArg₂ (fun u v => R.joinV P X Y a b c u v) (decode_coord _ _) (decode_coord _ _)).trans
      (R.joinV_apply P X Y a b c t t')))

end Reading

section Cut

open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

universe u v

/-- **Lemma 17.17 (CR2) at the cut, the odd generator not present**: in the regular fibre of the palette of the
assembly at the cut over pointed labels, `J` is unitary, it is the map `t ⊗ t' ↦ (1 ⊗ t') t`, it carries tensor
products of coordinates to the coordinates of tensor products, and the two readings of three wires agree. -/
theorem cut_coords_juxtaposition_plain {q : ℕ} {P : Presentation q}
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
    {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab) :
    (∀ (X Y : Word (PLetter Lf.period)) (a c : Lab),
      ((cutFibre pd R Pl).J X Y a c)ᴴ * (cutFibre pd R Pl).J X Y a c = 1 ∧
        (cutFibre pd R Pl).J X Y a c * ((cutFibre pd R Pl).J X Y a c)ᴴ = 1) ∧
    (∀ (X Y : Word (PLetter Lf.period)) (a b c : Lab) (t : Pl.obj a ⟶ (cutReadingB pd R).w X ⊗ Pl.obj b)
      (t' : Pl.obj b ⟶ (cutReadingB pd R).w Y ⊗ Pl.obj c),
      (cutFibre pd R Pl).J X Y a c *ᵥ
          relTensorVec b (coord ((cutReadingB pd R).basis Pl X a b) ((Pl.rowState a).vector _ t))
            (coord ((cutReadingB pd R).basis Pl Y b c) ((Pl.rowState b).vector _ t')) =
        coord ((cutReadingB pd R).basis Pl (.tensor X Y) a c)
          ((Pl.rowState a).vector _ ((t ≫ ((cutReadingB pd R).w X ◁ t') ≫
            (α_ ((cutReadingB pd R).w X) ((cutReadingB pd R).w Y) (Pl.obj c)).inv) ≫
              (((cutReadingB pd R).e X Y).inv ▷ Pl.obj c)))) ∧
    (∀ {X X' Y Y' : Word (PLetter Lf.period)} (f : (cutPalB pd).homSpan X X') (g : (cutPalB pd).homSpan Y Y')
      (a c b : Lab) (x : (cutFibre pd R Pl).Idx X a b → ℂ) (y : (cutFibre pd R Pl).Idx Y b c → ℂ),
      (cutFibre pd R Pl).map ⟨f.1 ⊗ₖ g.1, (cutPalB pd).tensor_mem f.2 g.2⟩ a c *ᵥ
          ((cutFibre pd R Pl).J X Y a c *ᵥ relTensorVec b x y) =
        (cutFibre pd R Pl).J X' Y' a c *ᵥ
          relTensorVec b ((cutFibre pd R Pl).map f a b *ᵥ x) ((cutFibre pd R Pl).map g b c *ᵥ y)) ∧
    (∀ (X Y Z : Word (PLetter Lf.period)) (a b c e : Lab) (x : (cutFibre pd R Pl).Idx X a b → ℂ)
      (y : (cutFibre pd R Pl).Idx Y b c → ℂ) (z : (cutFibre pd R Pl).Idx Z c e → ℂ),
      (cutFibre pd R Pl).map ⟨ofEquiv (Equiv.prodAssoc (Word.Index (cutPalB pd).dim X)
          (Word.Index (cutPalB pd).dim Y) (Word.Index (cutPalB pd).dim Z)), (cutPalB pd).read_mem (.assoc X Y Z)⟩ a e *ᵥ
        ((cutFibre pd R Pl).J (.tensor X Y) Z a e *ᵥ
          relTensorVec c ((cutFibre pd R Pl).J X Y a c *ᵥ relTensorVec b x y) z) =
      (cutFibre pd R Pl).J X (.tensor Y Z) a e *ᵥ
        relTensorVec b x ((cutFibre pd R Pl).J Y Z b e *ᵥ relTensorVec c y z)) :=
  plain_coords_juxtaposition Pl (cutReadingB pd R)

end Cut

end SymPlGH.Paper.Section17
