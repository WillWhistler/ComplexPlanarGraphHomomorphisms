module

public import SymPlGH.Core.MalTsevFrameGeneration

/-!
# Mal'tsev transport of common prefixes

Pairwise common-prefix witnesses suffice to build the shared-prefix
rows needed by a normalized witness table when the relation is
preserved by a Mal'tsev operation. The finite root and pair selection
and its encoded implementation are separate.
-/

@[expose] public section

namespace SymPlGH.Core

variable {D : Type*} {n : ℕ}

/-- Two values occur at one coordinate in related tuples with the
same earlier prefix. -/
def CoPrefixAt (relation : (Fin n → D) → Prop)
    (index : Fin n) (left right : D) : Prop :=
  ∃ first second : Fin n → D,
    relation first ∧ relation second ∧
    first index = left ∧ second index = right ∧
    ∀ earlier : Fin n, earlier < index →
      first earlier = second earlier

/-- Every tuple of the relation witnesses that its value at a position has a common prefix with
    itself. -/
theorem coPrefixAt_refl
    {relation : (Fin n → D) → Prop}
    {index : Fin n} {value : D}
    (tuple : Fin n → D)
    (htuple : relation tuple) (hvalue : tuple index = value) :
    CoPrefixAt relation index value value := by
  exact ⟨tuple, tuple, htuple, htuple, hvalue, hvalue,
    by intro earlier _; rfl⟩

/-- The common-prefix relation at a position is symmetric. -/
theorem coPrefixAt_symm
    {relation : (Fin n → D) → Prop}
    {index : Fin n} {left right : D}
    (h : CoPrefixAt relation index left right) :
    CoPrefixAt relation index right left := by
  obtain ⟨first, second, hfirst, hsecond,
    hleft, hright, hprefix⟩ := h
  exact ⟨second, first, hsecond, hfirst, hright, hleft,
    by intro earlier hearier; exact (hprefix earlier hearier).symm⟩

/-- Mal'tsev closure makes the co-prefix relation transitive on
observed coordinate values. -/
theorem coPrefixAt_trans
    (operation : D → D → D → D)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → D) → Prop)
    (hpreserves : SymPlGH.PreservesRelation operation relation)
    {index : Fin n} {left middle right : D}
    (hlm : CoPrefixAt relation index left middle)
    (hmr : CoPrefixAt relation index middle right) :
    CoPrefixAt relation index left right := by
  obtain ⟨first, second, hfirst, hsecond,
    hleft, hmiddle, hp⟩ := hlm
  obtain ⟨third, fourth, hthird, hfourth,
    hmiddle', hright, hq⟩ := hmr
  let transported : Fin n → D :=
    fun slot => operation (first slot) (second slot) (third slot)
  have htransported : relation transported :=
    hpreserves first second third hfirst hsecond hthird
  have hvalue : transported index = left := by
    dsimp [transported]
    rw [hleft, hmiddle, hmiddle']
    exact hmalTsev.2 left middle
  have hprefix : ∀ earlier : Fin n, earlier < index →
      transported earlier = fourth earlier := by
    intro earlier hearier
    dsimp [transported]
    rw [hp earlier hearier, hmalTsev.1]
    exact hq earlier hearier
  exact ⟨transported, fourth, htransported, hfourth,
    hvalue, hright, hprefix⟩

/-- Transport a value along a co-prefix pair while preserving the
chosen anchor row's earlier prefix. This is the algebraic step used
by the proposed finite normalization procedure. -/
theorem coPrefixAt_transport
    (operation : D → D → D → D)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → D) → Prop)
    (hpreserves : SymPlGH.PreservesRelation operation relation)
    (index : Fin n) (root value : D)
    (anchor : Fin n → D)
    (hanchor : relation anchor)
    (hroot : anchor index = root)
    (hpair : CoPrefixAt relation index root value) :
    ∃ transported : Fin n → D,
      relation transported ∧ transported index = value ∧
      ∀ earlier : Fin n, earlier < index →
        transported earlier = anchor earlier := by
  obtain ⟨first, second, hfirst, hsecond,
    hfirstValue, hsecondValue, hprefix⟩ := hpair
  let transported : Fin n → D :=
    fun slot => operation (anchor slot) (first slot) (second slot)
  refine ⟨transported,
    hpreserves anchor first second hanchor hfirst hsecond,
    ?_, ?_⟩
  · dsimp [transported]
    rw [hroot, hfirstValue, hsecondValue]
    exact hmalTsev.1 root value
  · intro earlier hearier
    dsimp [transported]
    rw [hprefix earlier hearier]
    exact hmalTsev.2 (anchor earlier) (second earlier)

end SymPlGH.Core
