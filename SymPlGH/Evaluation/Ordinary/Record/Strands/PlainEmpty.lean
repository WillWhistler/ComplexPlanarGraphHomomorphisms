module

public import SymPlGH.Evaluation.Ordinary.FermionicPalette

/-!
# Palette data without lines, neutral letters, even sorts and readers

See Lemma 17.26. A regular fibre is the fibre of palette data without field
lines, neutral letters, even sorts and grade readers: every condition of the palette data is about such letters or
readers, so none applies (`PlainPalette.empty`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word

/-- **The palette data without lines, neutral letters, even sorts and readers** on a regular fibre. -/
def PlainPalette.empty {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFibre F J₀) :
    PlainPalette R (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => ∅) where
  lineDim _ h := h.elim
  gradeLabel _ _ hp := (Set.notMem_empty _ hp).elim
  neutralDiagonal _ h := h.elim
  leftAct _ h := h.elim
  rightAct _ h := h.elim
  neutralMul _ h := h.elim
  evenCommutant _ h := h.elim
  passage _ h := h.elim
  passageNatural _ h := h.elim
  passageFlip _ h := h.elim

end SymPlGH.Evaluation.Ordinary
