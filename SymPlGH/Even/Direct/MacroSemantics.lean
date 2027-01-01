module

public import SymPlGH.Even.Direct.Skeleton
public import SymPlGH.Even.Direct.Network

/-!
# The value of a macro state and the semantics of the direct replay on it

Lemmas 14.23 and 14.34: the state program of the replay is the macro
drawing `Macro` (word program, ribbons, nodes with owner recipes); its value `Z_prog` is the
contraction `netValue` with the ribbon words read from the word program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The word of a ribbon of a macro state (the empty word for an unknown name). -/
def macroWord (m : Macro) (e : ℕ) : Word := m.1.word ((m.2.1.lookup e).getD 0)

/-- `Z_prog` of a macro state (Section 14): the contraction of all its nodes over all its
ribbons. -/
def macroDenote {K : Type} [CommRing K] (A : Alphabet K) (m : Macro) : K :=
  netValue A m.1 (macroWord m) (m.2.1.map Prod.fst) m.2.2

variable {q d : ℕ} {P : SymPlGH.TwoSorted.Presentation q q} {R : SymPlGH.TwoSorted.ResiduePalette P}
  {D : SymPlGH.TwoSorted.FramedProductData P R}

end SymPlGH.Record.Direct
