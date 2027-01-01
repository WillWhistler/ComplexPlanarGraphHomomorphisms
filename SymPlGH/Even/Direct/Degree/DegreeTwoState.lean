module

public import SymPlGH.Even.Direct.Degree.DegreeTwoTag
public import SymPlGH.Even.Direct.FreshBase

/-!
# The degree-two move on a state that writes the live map

See Section 14. A state with no detached vertex that writes a
coloured live map with coherent shores gives the data of `WrittenData` (`Shape.writtenData`): the physical
clause of `Shape` without grafts, when no host passage is among the physical nodes. On it the writer of tag 0 keeps the value and writes a
well-formed drawing (`Shape.tag0Write_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K]

/-- **A written state gives the data of the physical material** (for Lemma 14.13): with no detached vertex there are
no grafts, and with no host passage node the host paths pass the fringe leaves alone. -/
theorem Shape.writtenData {T : ReplayTable K} {entrance : MacroState} {M : LiveMap} {m : MacroState}
    {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
    (shape : Shape T entrance M m hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (noPass : ∀ v ∈ physical, v.1 ≠ .inl T.hostPass) :
    ∃ (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf),
      WrittenData T M m.1 hostIn legs physical old root stem fringe := by
  obtain ⟨root,stem,fringe,_,grafts,_,D,hPath,hphys⟩ := shape.plainClause noPass
  have hg := (List.Perm.nil_eq D.roots).symm
  simp only [List.map_eq_nil_iff] at hg
  rw [hg] at hphys
  simp only [List.flatMap_nil,List.append_nil] at hphys
  exact ⟨root,stem,fringe,{
    wf := shape.wellFormed
    coloured := col
    shored := sh
    nodes := shape.nodes
    phys := hphys
    ends := D.ends
    copyLegs := D.copyLegs
    copy_rot := D.copy_rot
    paths := hPath
    chains := D.chains
    leaves := D.leaves
    hostWord := shape.hostWord
    hostOutWord := D.hostOutWord
    stemOld := D.stemOld
    stemYs := D.stemYs
    stemsApart := D.stemsApart
    leafOlds := D.leafOlds }⟩

end SymPlGH.Record.Direct
