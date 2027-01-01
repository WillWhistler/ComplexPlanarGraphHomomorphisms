module

public import SymPlGH.Evaluation.Ordinary.FermionJ0Fibre
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFibre

/-!
# Lemma 17.17 (CR2) when the odd generator is present

On a regular fibre with the move of the fermion (the odd generator), the coordinate space of a word between the face
labels `a`, `b` is the sum of its even part and its odd part (`fermionIdx`, the exponent `s` of the fermion, with the
parity `fermionParity`). Two words side by side are read by the map `J = fermionJ`: for `t` of parity `s` and `t'`,
the vector `t ⊗ t'` goes to `(1 ⊗ t') t` after the move of the wire `f^s` of `t` through the second word
(`moveBy`), the two wires `f` of `t` and `t'` contracted by the square of the fermion when both are odd (the labels
`(b, s)` of the fibre).

`fermion_coords_juxtaposition`: **(CR2) with the odd generator**: `J` is a unitary from
`⊕_b C_{a,b}(Y) ⊗ C_{b,c}(Y')` onto `C_{a,c}(Y Y')`; it is given on pure tensors by the move of the fermion of the
first factor through the second; it carries the tensor product of the coordinates of `f` and `f'` to the coordinates
of `f ⊗ f'`; the product of vectors of parities `s` and `s'` has parity `s s'`; and the two ways of reading a string of
three words agree. `cut_coords_juxtaposition` is the same statement at the fibre over the pairs at the cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section17

open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Ordinary Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

section Fibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFermionFibre F J₀)

/-- **Lemma 17.17 (CR2) when the odd generator is present.** -/
theorem fermion_coords_juxtaposition :
    -- `J` is unitary
    (∀ (X Y : Word L) (a c : J₀),
      (R.fermionJ X Y a c)ᴴ * R.fermionJ X Y a c = 1 ∧ R.fermionJ X Y a c * (R.fermionJ X Y a c)ᴴ = 1) ∧
    -- on pure tensors: the move of the fermion of the first factor through the second
    (∀ (X Y : Word L) (a b c : J₀) (x : R.fermionIdx X a b → ℂ) (y : R.fermionIdx Y b c → ℂ) (u : Bool),
      (fun o => (R.fermionJ X Y a c *ᵥ relTensorVec b x y) ⟨u, o⟩) =
        ∑ s : Bool, R.J X Y (a, false) (c, u) *ᵥ
          relTensorVec (I₁ := fun bs => R.Idx X (a, false) bs) (I₂ := fun bs => R.Idx Y bs (c, u))
            (b, s) (fun i => x ⟨s, i⟩) (fun j => (R.moveBy Y c (b, s) *ᵥ y) ⟨u, j⟩)) ∧
    -- tensor products of coordinates
    (∀ {X X' Y Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y') (a c b : J₀)
      (x : R.fermionIdx X a b → ℂ) (y : R.fermionIdx Y b c → ℂ),
      R.fermionMap ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩ a c *ᵥ (R.fermionJ X Y a c *ᵥ relTensorVec b x y) =
        R.fermionJ X' Y' a c *ᵥ relTensorVec b (R.fermionMap f a b *ᵥ x) (R.fermionMap g b c *ᵥ y)) ∧
    -- parities multiply
    (∀ (X Y : Word L) (a c b : J₀) (x : R.fermionIdx X a b → ℂ) (y : R.fermionIdx Y b c → ℂ) (s t : ℂ),
      R.fermionParity X a b *ᵥ x = s • x → R.fermionParity Y b c *ᵥ y = t • y →
      R.fermionParity (.tensor X Y) a c *ᵥ (R.fermionJ X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.fermionJ X Y a c *ᵥ relTensorVec b x y)) ∧
    -- strings of three words
    (∀ (X Y Z : Word L) (a b c d : J₀) (x : R.fermionIdx X a b → ℂ) (y : R.fermionIdx Y b c → ℂ)
      (z : R.fermionIdx Z c d → ℂ),
      R.fermionMap ⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)),
          F.read_mem (.assoc X Y Z)⟩ a d *ᵥ
        (R.fermionJ (.tensor X Y) Z a d *ᵥ relTensorVec c (R.fermionJ X Y a c *ᵥ relTensorVec b x y) z) =
        R.fermionJ X (.tensor Y Z) a d *ᵥ relTensorVec b x (R.fermionJ Y Z b d *ᵥ relTensorVec c y z)) :=
  ⟨fun X Y a c => ⟨R.fermionJ_isometry X Y a c, R.fermionJ_coisometry X Y a c⟩,
    fun X Y a b c x y u => R.fermionJ_mulVec' X Y a b c x y u,
    fun f g a c b x y => R.fermionJ_natural f g a c b x y,
    fun X Y a c b x y s t hx hy => R.fermionJ_even X Y a c b x y s t hx hy,
    fun X Y Z a b c d x y z => R.fermionJ_assoc X Y Z a b c d x y z⟩

end Fibre

section Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] IdempotentCompletion.monoidal karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

/-- **Lemma 17.17 (CR2) with the odd generator at the fibre over the pairs at the cut**: the map `J` of the fibre
over the pairs (`cutFibreF`) is that of `fermion_coords_juxtaposition` for the fibre with the move of the fermion of
the cut. -/
theorem cut_coords_juxtaposition :
    (cutFibreF pd R Mv).J = (cutFermionFibre pd R Mv).fermionJ ∧
      ∀ {X Y : Word (PLetter Lf.period)} (f : (cutPalB pd).homSpan X Y),
        (cutFibreF pd R Mv).map f = (cutFermionFibre pd R Mv).fermionMap f :=
  ⟨rfl, fun _ => rfl⟩

end Cut

end SymPlGH.Paper.Section17
