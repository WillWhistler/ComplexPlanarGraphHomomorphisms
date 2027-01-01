module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryDetKeysP
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLinFold

/-! Charging the bit length of the counter in a detached subtree (Lemma 14.36). -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P)

section Counter

variable (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool)

/- Reserve three bits on each successful subtree. Joining a forest spends one on the
increment and two on dropping the duplicated end marker in the concatenated code. -/
mutual
private theorem dTree_counter : ∀ (t : RTree) (j : ℕ) (u : CExpr P.R.signature × ℕ),
    Cat.treeMap ws leg i s t j = some u →
    natBitEncoding.size u.2 + 3 ≤ natBitEncoding.size j + LNB.size t.code
  | .equality cs, j, u, h => by
    rw [PlusCatalogue.treeMap] at h
    have h₁ := dForest_counter cs j u h
    simp only [RTree.code, LNB, listBitEncoding_size_cons'] at h₁ ⊢
    omega
  | .crossing _ _ _ t, j, u, h => by
    rw [PlusCatalogue.treeMap] at h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    have h₁ := dTree_counter t j v hv
    simp only [RTree.code, LNB, listBitEncoding_size_cons'] at h₁ ⊢
    omega
  | .readout _ _ _ d, j, u, h => by
    rw [PlusCatalogue.treeMap] at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    have h₁ := natBitEncoding_size_add_le j d
    have h₂ := natBitEncoding_size_succ_le (j + d)
    simp only [RTree.code, LNB, listBitEncoding_size_cons']
    omega
  | .corner _, _, _, h => by cases h

private theorem dForest_counter : ∀ (cs : RForest) (j : ℕ) (u : CExpr P.R.signature × ℕ),
    Cat.forestMap ws leg i s cs j = some u →
    natBitEncoding.size u.2 + 3 ≤ natBitEncoding.size j + LNB.size cs.code
  | .nil, _, _, h => by cases h
  | .cons t .nil, j, u, h => by
    rw [PlusCatalogue.forestMap] at h
    rw [RForest.code, RForest.code, List.append_nil]
    exact dTree_counter t j u h
  | .cons t (.cons t' more), j, u, h => by
    simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, v, hv, w, hw, rfl⟩ := h
    have h₁ := dTree_counter t (j + 1) v hv
    have h₂ := dForest_counter (.cons t' more) v.2 w hw
    have h₃ := natBitEncoding_size_succ_le j
    have h₄ := listBitEncoding_size_append natBitEncoding t.code (RForest.cons t' more).code
    rw [RForest.code]
    simp only [LNB] at h₁ h₂ ⊢
    omega
end

end Counter

variable (K : RecordKit) (r : Record) (i : ℕ) (s : Bool)

/-- At a split only the first subtree can increase the counter beyond the initial increment. -/
theorem dCnt_eqFirst_size (t : RTree) (j : ℕ) :
    NB.size (Record.dCnt Cat K r i s (eqFirst t) (j + 1)) ≤ NB.size j + rtreeBits.size t := by
  unfold Record.dCnt
  cases h : Cat.treeMap r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r))
      i s (eqFirst t) (j + 1) with
  | none => exact Nat.zero_le _
  | some u =>
    have hc := dTree_counter Cat _ _ i s (eqFirst t) (j + 1) u h
    have hs := natBitEncoding_size_succ_le j
    have hsize : LNB.size (eqFirst t).code ≤ rtreeBits.size t := by
      rcases t with _ | _ | _ | _
      · rename_i cs
        cases cs with
        | nil => cases h
        | cons v cs =>
          have ha := listBitEncoding_size_append_le natBitEncoding v.code cs.code
          simp only [eqFirst, rtreeBits, injBits_size, RTree.code, RForest.code, LNB, listBitEncoding_size_cons']
          omega
      all_goals cases h
    simp only [Option.map_some, Option.getD_some, NB]
    omega

theorem dChild_j (t : RTree) (a : DAttr) (v : DItem) (hv : v ∈ (Record.dStepItem Cat K r i s t a).2) :
    NB.size v.2.2.2.2 ≤ NB.size a.2.2.2 + 100 * (rtreeBits.size t + 1) := by
  have h₁ := dCnt_eqFirst_size Cat K r i s t a.2.2.2
  have h₂ : NB.size (a.2.2.2 + 1) ≤ NB.size a.2.2.2 + 1 := natBitEncoding_size_succ_le _
  unfold Record.dStepItem at hv
  dsimp only at hv
  split_ifs at hv <;> try simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  · subst v; exact Nat.le_add_right _ _
  · rcases hv with rfl | rfl <;> dsimp only <;> omega
  · subst v; exact Nat.le_add_right _ _
  · split at hv
    · simp only [List.mem_singleton] at hv
      subst v; exact Nat.le_add_right _ _
    · cases hv


end SymPlGH.Paper.Section14Composite
