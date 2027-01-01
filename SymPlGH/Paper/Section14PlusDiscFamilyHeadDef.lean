module

public import SymPlGH.Paper.Section14PlusDiscFamilyFrontMid
public import SymPlGH.Paper.Section14PlusDiscFamilySyncBases

/-! # Paths to the initial maps and cups before the middle child -/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} (K : Kinds W A) (G : Disc W A) (u : ℕ) (q : List Step)

/-- A map or a cup at the start of an enclosing disc whose front starts at or before position u. -/
def FrontHead : Prop :=
  ∃ p i, i ≤ u ∧
    ((∃ w l a t, FrontSeg K G p (.local w (some l) (.disc a .nil)) i ∧ q = p ++ (.compL :: t)) ∨
     (∃ w Y l a, FrontSeg K G p (.wrap w Y l a) i ∧ q = p ++ [.compL,.tens_r]))

def PairHead : Prop := ∃ p, q = .compL :: p ∧ FrontHead K G u p

end SymPlGH.Paper.Section14Composite
