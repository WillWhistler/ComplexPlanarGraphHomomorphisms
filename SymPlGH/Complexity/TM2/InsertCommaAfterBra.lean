module

public import SymPlGH.Complexity.TM2.InsertBraAfterComma
public import SymPlGH.Complexity.TM2.SymbolMap
public import SymPlGH.Complexity.TM2.OutputSize

/-!
# Inserting a separator after an opening bracket

Swapping opening brackets with separators conjugates the proved fixed-symbol
expansion machine into one that inserts a separator after each opening
bracket. The two alphabet permutations are linear-time standard machines.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2InsertCommaAfterBra

open PlanarCounting.Statement

/-- Exchange the opening bracket and the comma. -/
def swapBraComma : Alphabet → Alphabet
  | .bra => .comma
  | .comma => .bra
  | symbol => symbol

/-- Exchanging opening brackets and separators is an involution. -/
@[simp] theorem swapBraComma_involutive (symbol : Alphabet) :
    swapBraComma (swapBraComma symbol) = symbol := by
  cases symbol <;> rfl

/-- Insert a comma after every opening bracket of a word. -/
def insertCommaAfterBra (word : List Alphabet) : List Alphabet :=
  (SymPlGH.Complexity.TM2InsertBraAfterComma.insertBraAfterComma
    (word.map swapBraComma)).map swapBraComma

/-- Three concrete polynomial-time standard TM2s implement the fixed
symbol insertion. -/
noncomputable def insertCommaAfterBraPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (id : List Alphabet → List Alphabet)
      (id : List Alphabet → List Alphabet)
      insertCommaAfterBra := by
  have hfirst :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      ⟨SymPlGH.Complexity.TM2SymbolMap.mapWordPolytimeWitness
        swapBraComma⟩
      ⟨SymPlGH.Complexity.TM2InsertBraAfterComma.insertBraAfterCommaPolytimeWitness⟩
  have hsecond :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      hfirst
      ⟨SymPlGH.Complexity.TM2SymbolMap.mapWordPolytimeWitness
        swapBraComma⟩
  have h : Nonempty
      (Turing.TM2ComputableInPolyTime
        (id : List Alphabet → List Alphabet)
        (id : List Alphabet → List Alphabet)
        insertCommaAfterBra) := by
    have hf : insertCommaAfterBra =
        (fun word => word.map swapBraComma) ∘
          SymPlGH.Complexity.TM2InsertBraAfterComma.insertBraAfterComma ∘
          (fun word => word.map swapBraComma) := by
      funext word
      rfl
    rw [hf]
    exact hsecond
  exact Classical.choice h

end SymPlGH.Complexity.TM2InsertCommaAfterBra
