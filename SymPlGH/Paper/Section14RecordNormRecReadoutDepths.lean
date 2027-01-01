module

public import SymPlGH.Paper.Section14RecordNormRec
public import SymPlGH.Paper.Section14RecordNormReadoutDepths
public import SymPlGH.Paper.Section14RecordReadoutDepthsBase

/-!
# The depths of the readout leaves under the normal form of a record (proof of Lemma 14.23, `Trees`)

The normal form of the trees of a record (`normRec`) brings its trees to normal form one after the other, each on the
program left by the earlier ones. Each keeps the depths of its readout leaves below the program
(`RTree.norm_readoutDepths`), and the program only grows; so the normal form keeps the readout depths below the
program (`normRec_readoutDepths`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The normal forms of a list of trees append nodes to the program. -/
theorem normList_grow_depths : ∀ (ts : List RTree) (s : WordProgram × ℕ),
    ∃ more, (normList ts s).2.1.1 = s.1 ++ more
  | [], s => ⟨[], by simp [normList]⟩
  | t :: ts, s => by
    obtain ⟨m₁, h₁⟩ := RTree.norm_grow t s
    obtain ⟨m₂, h₂⟩ := normList_grow_depths ts (t.norm s).2.1
    exact ⟨m₁ ++ m₂, by simp only [normList]; rw [h₂, h₁, List.append_assoc]⟩

/-- **The normal forms of a list of trees keep the readout depths below the program.** -/
theorem normList_readoutDepths : ∀ (ts : List RTree) (s : WordProgram × ℕ),
    (∀ t ∈ ts, ∀ y ∈ t.readoutLeaves, y.2.2.2 ≤ s.1.length) →
    ∀ t ∈ (normList ts s).1, ∀ y ∈ t.readoutLeaves, y.2.2.2 ≤ (normList ts s).2.1.1.length
  | [], s, _ => by simp [normList]
  | t :: ts, s, h => by
    obtain ⟨m₁, h₁⟩ := RTree.norm_grow t s
    obtain ⟨m₂, h₂⟩ := normList_grow_depths ts (t.norm s).2.1
    intro u hu y hy
    simp only [normList, List.mem_cons] at hu ⊢
    rcases hu with rfl | hu
    · have := RTree.norm_readoutDepths t s (h t (List.mem_cons_self ..)) y hy
      rw [h₂, List.length_append]
      omega
    · refine normList_readoutDepths ts (t.norm s).2.1 (fun v hv z hz => ?_) u hu y hy
      have := h v (List.mem_cons_of_mem _ hv) z hz
      rw [h₁, List.length_append]
      omega

/-- **The normal form of the trees of a record keeps the readout depths below the program.** -/
theorem normRec_readoutDepths {r : Record} (hD : r.ReadoutDepths) : (normRec r).ReadoutDepths := by
  have hF : List.Forall₂ (fun _ _ => True) r.trees (normRun r).1 := by
    have hl : r.trees.length = (normRun r).1.length := by unfold normRun; rw [normList_length]
    clear hD
    generalize r.trees = A at hl
    generalize (normRun r).1 = B at hl
    induction A generalizing B with
    | nil => cases B with
      | nil => exact .nil
      | cons _ _ => simp at hl
    | cons a A ih => cases B with
      | nil => simp at hl
      | cons b B => exact .cons trivial (ih B (by simpa using hl))
  obtain ⟨-, -, ht⟩ := normRec_fill r hF
  intro t htt y hy
  rw [ht] at htt
  exact normList_readoutDepths r.trees (r.program, r.normKey) hD t htt y hy

end SymPlGH.Paper.Section14Record
