module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryDetKeysP

/-! The tree component of a child produced by the detached key traversal. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-- The new readout address is copied from a node of the word program.
No hypothesis on its dependencies is needed for this size bound. -/
private theorem readoutSplit_z_cost (ws : WordProgram) (p : ℕ) (xz : ℕ × ℕ)
    (hs : readoutSplit ws p = some xz) : NB.size xz.2 ≤ programBits.size ws + 50 := by
  rw [readoutSplit_eq] at hs
  split at hs
  · have h := lsize_getD_elem_le wordNodeBits ws
      (SymPlGH.Record.Direct.wordNodeCode (ws.getD p .empty)).2.1 .empty
    rw [wordNodeBits_size] at h
    have h0 : wordNodeBits.size .empty ≤ 50 := by
      rw [wordNodeBits_size]
      simp only [SymPlGH.Record.Direct.wordNodeCode, NB, natBitEncoding_size_eq_natSize]
      decide
    simp only [← Option.some.inj hs, sz_prog]
    omega
  · contradiction

/-- Equality and crossing steps retain a subtree. The only address replacement
occurs at a readout, whose remaining depth decreases. -/
theorem dChild_tree {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
    (i : ℕ) (s : Bool) (t : RTree) (a : DAttr) (v : DItem)
    (hv : v ∈ (Record.dStepItem Cat K r i s t a).2) :
    rtreeBits.size v.1 ≤ rtreeBits.size t + 100 * (programBits.size r.program + 1) := by
  rcases t with cs | ⟨key, p, inv, ch⟩ | ⟨key, k, p, d⟩ | x
  · rcases cs with _ | ⟨t, _ | ⟨u, more⟩⟩
    · simp [Record.dStepItem, RTree.code, RForest.length] at hv
    · simp [Record.dStepItem, RTree.code, RForest.length, eqFirst] at hv
      subst v
      simp only [rtreeBits, injBits_size, RTree.code, RForest.code, List.append_nil, LNB,
        listBitEncoding_size_cons']
      omega
    · have h1 : (RTree.equality (.cons t (.cons u more))).code.headD 4 = 0 := by simp [RTree.code]
      have h2 : (RTree.equality (.cons t (.cons u more))).code.getD 1 0 = more.length + 2 := by
        simp [RTree.code, RForest.length]
      simp only [Record.dStepItem, h1, h2, ite_true, show more.length + 2 ≠ 0 by omega,
        show more.length + 2 ≠ 1 by omega, ite_false, List.mem_cons, List.not_mem_nil,
        or_false, eqFirst, eqRest] at hv
      have ha := listBitEncoding_size_append natBitEncoding t.code (u.code ++ more.code)
      have hn := natBitEncoding_size_mono (show more.length + 1 ≤ more.length + 1 + 1 by omega)
      rcases hv with rfl | rfl <;>
        simp only [rtreeBits, injBits_size, RTree.code, RForest.code, RForest.length, LNB,
          listBitEncoding_size_cons'] <;> omega
  · simp [Record.dStepItem, RTree.code, crossChild] at hv
    subst v
    simp only [rtreeBits, injBits_size, RTree.code, LNB, listBitEncoding_size_cons']
    omega
  · cases d with
    | zero => simp [Record.dStepItem, RTree.code] at hv
    | succ d =>
      cases hs : readoutSplit r.program p with
      | none => simp [Record.dStepItem, RTree.code, hs] at hv
      | some xz =>
        simp [Record.dStepItem, RTree.code, hs] at hv
        subst v
        have hz := readoutSplit_z_cost r.program p xz hs
        have hd := natBitEncoding_size_mono (show d ≤ d + 1 by omega)
        simp only [rtreeBits, injBits_size, RTree.code, LNB, listBitEncoding_size_cons', NB] at hz ⊢
        omega
  · simp [Record.dStepItem, RTree.code] at hv


end SymPlGH.Paper.Section14Composite
