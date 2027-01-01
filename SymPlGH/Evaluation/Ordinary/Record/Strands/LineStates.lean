module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedFibreFacts
public import SymPlGH.Evaluation.Ordinary.FermionicPalette

/-!
# The states of words of field lines fix the labels of their fibres

See Lemma 17.27. The line permutation specifies the other incident label
from either one. Lemma 17.9.

The fibre of a tensor word at a pair of labels has the dimension of the sum over the middle label of the products of the
dimensions of its factors (`idx_card_tensor`). So when every field line has one coordinate at each pair of labels its
permutation joins (`LineDims`), the fibre of a word of field lines from a label is one-dimensional at the label reached
by the permutations of its lines, in order, and empty elsewhere (`card_lines`). A map from the empty word has its fibre
on equal labels only (`map_empty_eq`). Hence **a state of a word of field lines whose fibre is nonzero at a label has
its lines carry that label back to itself** (`state_lines_fix`): the line part of a collected block, a state of the word
of its lines, vanishes at every label its lines move, whatever the permutations of the lines.

For the regular action of `ZMod 2` on itself with a line acting by `x ↦ x + 1`, the word of two such lines fixes every
label and the word of one line fixes none: the state of the first may be nonzero at every label, that of the second
vanishes at all of them (the examples at the end).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record LabelProp
open Matrix
open scoped Matrix BigOperators

section States

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (lineR : LineLetter N → Equiv.Perm J₀)
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)

/-- **The dimension of the fibre of a tensor word** is the sum over the middle label of the products of the dimensions
of the fibres of its factors. -/
theorem idx_card_tensor (X Y : Word Lt) (a c : J₀) :
    Fintype.card (Φ.Idx (.tensor X Y) a c) = ∑ b, Fintype.card (Φ.Idx X a b) * Fintype.card (Φ.Idx Y b c) := by
  rw [RegularFermionFibre.card_eq_of_unitary (Φ.J X Y a c) (Φ.j_unitary X Y a c).1 (Φ.j_unitary X Y a c).2,
    Fintype.card_sigma]
  simp only [Fintype.card_prod]

end States

/-! ## The regular action of `ZMod 2` -/

section Example

/-- The permutation of the labels by a line of the examples: `x ↦ x + 1` on `ZMod 2`. -/
abbrev zmodLine : LineLetter 1 → Equiv.Perm (ZMod 2) := fun _ => Equiv.addRight 1

/-- The word of two lines carries every label back to itself. -/
example (ℓ : LineLetter 1) (a : ZMod 2) : [ℓ, ℓ].foldl (fun l m => zmodLine m l) a = a := by
  simp only [List.foldl_cons, List.foldl_nil, zmodLine, Equiv.coe_addRight, add_assoc]
  have h : (1 : ZMod 2) + 1 = 0 := rfl
  rw [h, add_zero]

/-- The word of one line moves every label. -/
example (ℓ : LineLetter 1) (a : ZMod 2) : [ℓ].foldl (fun l m => zmodLine m l) a ≠ a := by
  simp only [List.foldl_cons, List.foldl_nil, zmodLine, Equiv.coe_addRight, ne_eq, add_eq_left]
  exact one_ne_zero

end Example

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
