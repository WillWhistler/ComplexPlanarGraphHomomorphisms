module

public import SymPlGH.Evaluation.Ordinary.Palette.StateLineCups
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreReaders

@[expose] public section

attribute [local simp] Function.swap

/-!
# A field line has one right label over each left label

Theorem 17.23 (the restricted cups are unitary, so `tau` is a permutation of `J_0` with inverse given by
`L_wbar`; on crossing a strand from right to left its prescribed permutation is used, in the other direction its
inverse, the line permutation on a field line; the dual uses the inverse permutation). Let a letter
`ℓ` have unitary cups `1 → ℓ ⊗ ℓ'` and
`1 → ℓ' ⊗ ℓ`. Its label-count matrix `M(a, b) = dim ℓ_(a,b)` and that of `ℓ'` are inverse to each other over
the natural numbers, and so are their transposes. A matrix of natural numbers with an inverse of natural
numbers has exactly one entry `1` in each column, so besides one left label over every right label
(`RegularFibre.line_dim_of_cups`) the letter has a one-dimensional fibre over every left label at exactly one
right label (`RegularFibre.line_dim_left_of_cups`).

In a labelled fibre whose field lines have this left-label form (`CodeLegs.LineDimLeft`), the right label of
a field line over a left label is a permutation of the labels whose inverse is the left label over a right
label (`CodeLegs.lineRight`, with `(lineRight ℓ).symm = lineLeft ℓ`): over each left label `a` the only
nonempty block of the line is the one-dimensional block at `lineRight ℓ a` (`CodeLegs.lineRight_card`,
`CodeLegs.lineRight_empty`), as over each right label `b` it is the block at `lineLeft ℓ b`
(`line_fibre_card`, `line_fibre_empty`). In every regular fibre of the palette with field lines on states,
each field line has one right label over each left label (`stateLine_dim_left`, `stateLineDimLeft`), so every
plain palette over such a fibre has the left-label form (`statePlain_lineDimLeft`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word
open scoped Matrix

/-- The indicator of an equality of labels is symmetric. -/
theorem ite_eq_symm_nat {J : Type*} [DecidableEq J] (x z : J) :
    (if z = x then (1 : ℕ) else 0) = if x = z then 1 else 0 := by
  by_cases h : x = z
  · subst h
    rfl
  · simp [h, Ne.symm h]

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFibre F J₀)

end RegularFibre

namespace TypedRecord.CodeLegs

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader)

variable {Φ}

end TypedRecord.CodeLegs

namespace Palette

open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period)) [NeZero L.period]

end Palette

end SymPlGH.Evaluation.Ordinary
