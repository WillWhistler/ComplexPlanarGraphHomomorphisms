module

public import SymPlGH.Core.Finite.FiniteGroupCopyRouting
public import SymPlGH.Core.Finite.FiniteHadamardPowers

/-!
# Centralizer feedback in a finite group-copy core

The diagonal function produced by partially tracing controlled
conjugation has entry `|C_G(g)|`. If this *actual* operator belongs to a
vertically closed family with finitely many projective rays, the group
must be abelian: a noncentral element yields a positive entry ratio
strictly below one, while finite projective powers force that ratio to
be torsion.

The membership of the diagonal function in the actual operator family
is an explicit hypothesis here.
-/

@[expose] public section

namespace SymPlGH.Core

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- Number of elements commuting with one group element. -/
def groupCentralizerCount (g : G) : ℕ :=
  (Finset.univ.filter fun h : G => g * h = h * g).card

/-- The centralizer of the identity is the whole group. -/
@[simp] theorem groupCentralizerCount_one :
    groupCentralizerCount (1 : G) = Fintype.card G := by
  simp [groupCentralizerCount]

end SymPlGH.Core
