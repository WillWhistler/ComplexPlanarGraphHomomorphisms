module

public import SymPlGH.Paper.Section14RecordProgramOpsM2TokensOld

/-!
# The numbers of the merged tree in normal form (proof of Lemma 14.23)

On a record of numbers at most `Y`, with `T` nodes of trees and a program of at most `Lr` nodes, the string of the
pieces of the moved interval writes nodes of numbers at most `m2Q₁` (`m2Wy_bounds`), the merged tree has its numbers
at most `m2Pm` (`m2Merge_payload`), and its normal form keeps the bounds of the fold (`m2Nf_bounds`): the tree has its
numbers at most `m2NP`, the steps fields at most `m2NP` or `2 ^ m2Lf`, and the program at most `m2Lf` nodes of
numbers at most `m2NP + m2Q₁ + 3`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

section Bounds

variable (Y T Lr : ℕ)

/-- The bound of the nodes of the string of the pieces. -/
def m2Q₁ : ℕ := 2 * Y + 18 * T + 10
/-- The bound of the numbers of the merged tree. -/
def m2Pm : ℕ := 2 * Y + 2 + m2Q₁ Y T
/-- The bound of the tokens of the merged tree. -/
def m2M : ℕ := m2Pm Y T + 10 * T + 33
/-- The bound of the rules of the normal form. -/
def m2nb : ℕ := 30 * T + 90
/-- The bound of the nodes of the program after the normal form. -/
def m2Lf : ℕ := Lr + 18 * T + 6 + 3 * m2nb T
/-- The bound of the numbers of the normal form. -/
def m2NP : ℕ := m2M Y T + 2 * Y + 3 + (Lr + 18 * T + 6) + 3 + 3 * m2nb T

end Bounds

theorem m2Merge_payload {P : ℕ} (ps : List (ℕ × Bool)) (K₀ y : ℕ) (tx tx' : RTree) (h₀ : K₀ ≤ P) (hy : y ≤ P)
    (h₁ : tx.Payload P) (h₂ : tx'.Payload P) : (m2Merge ps K₀ y tx tx').Payload P := by
  unfold m2Merge m2Raw
  split_ifs
  · exact ⟨h₁, h₂, trivial⟩
  · exact ⟨⟨h₀, hy, h₁⟩, h₂, trivial⟩

theorem m2Merge_nodes (ps : List (ℕ × Bool)) (K₀ y : ℕ) (tx tx' : RTree) :
    (m2Merge ps K₀ y tx tx').nodes ≤ tx.nodes + tx'.nodes + 2 := by
  unfold m2Merge m2Raw
  split_ifs <;> simp [RTree.nodes, RForest.nodes] <;> omega

theorem nodeOK_allLe {X : ℕ} {w : WordNode ℕ ℕ} (h : NodeOK X w) : AllLe (X + 3) (wordNodeCode w) := by
  intro y hy
  rcases w with _ | ⟨a, _ | _⟩ | ⟨a, b⟩ | a <;>
    simp [NodeOK, SymPlGH.Record.Direct.wordNodeCode] at h <;>
    simp [wordNodeCode, wordNodeFields, pairCode, natCode] at hy <;> omega

namespace Record.Old

variable {Y : ℕ} {r : Record} (h : r.Old Y) {T Lr : ℕ} (hT : r.treeNodes ≤ T) (hLr : r.program.length ≤ Lr)
include h hT

theorem m2Pieces_bounds (d : ℕ) : (∀ x ∈ intervalPieces (r.m2Fz d), x.1 ≤ Y) ∧
    (intervalPieces (r.m2Fz d)).length ≤ 9 * T + 3 := by
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    exact pieces_payload f.2 (payload_of_code _ ((h.m2Interval_trees (r.m2z d)).2 f hf)) x hx
  · have := r.m2Interval_pieces_le (r.m2z d)
    unfold Record.m2Fz; omega

/-- **The string of the pieces**: nodes of numbers at most `m2Q₁`, at most `2 (9 T + 3)` of them. -/
theorem m2Wy_bounds (d : ℕ) : (∀ n ∈ (r.m2Wy d).1, AllLe (m2Q₁ Y T) (wordNodeCode n)) ∧ (r.m2Wy d).2 ≤ m2Q₁ Y T ∧
    (r.m2Wy d).1.length ≤ r.program.length + 18 * T + 6 := by
  obtain ⟨hp, hl⟩ := h.m2Pieces_bounds hT d
  unfold Record.m2Wy
  have := m2Write_nums (P := Y) (Q := m2Q₁ Y T) r.program (intervalPieces (r.m2Fz d)) hp
    (by unfold m2Q₁; have := h.plen; omega) (fun n hn => (h.prog n hn).mono (by unfold m2Q₁; omega))
  exact ⟨this.1, this.2.1, by have := this.2.2; omega⟩

theorem m2Merged_payload (d : ℕ) : (m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d)
    (r.m2Tx' d)).Payload (m2Pm Y T) := by
  have hB := h.keyBound_le
  obtain ⟨-, hy, -⟩ := h.m2Wy_bounds hT d
  exact m2Merge_payload _ _ _ _ _ (by unfold m2Pm; omega) (by unfold m2Pm; omega)
    ((h.rerootAt_payload _).mono (by unfold m2Pm; omega)) ((h.rerootAt_payload _).mono (by unfold m2Pm; omega))

theorem m2Merged_code (d : ℕ) : AllLe (m2M Y T) (m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2
    (r.m2Tx d) (r.m2Tx' d)).code ∧ (m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2
    (r.m2Tx d) (r.m2Tx' d)).code.length ≤ 10 * T + 30 := by
  have hn := m2Merge_nodes (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d)
  have h1 : (r.m2Tx d).nodes ≤ r.treeNodes + 2 := rerootAt_nodes_le r _
  have h2 : (r.m2Tx' d).nodes ≤ r.treeNodes + 2 := rerootAt_nodes_le r _
  have hc := RTree.code_length_le (m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d)
    (r.m2Tx' d))
  refine ⟨(allLe_code_of_payload (h.m2Merged_payload hT d)).mono ?_, by omega⟩
  unfold m2M; omega

include hLr in
/-- **The normal form of the merged tree keeps the bounds.** -/
theorem m2Nf_bounds (d : ℕ) : (r.m2Nf d).1.Payload (m2NP Y T Lr) ∧
    (∀ st ∈ (r.m2Nf d).2.2, ∀ y ∈ st.fields.2, y ≤ m2NP Y T Lr ∨ y ≤ 2 ^ m2Lf T Lr) ∧
    (∀ n ∈ (r.m2Nf d).2.1.1, AllLe (m2NP Y T Lr + m2Q₁ Y T + 3) (wordNodeCode n)) ∧
    (r.m2Nf d).2.1.1.length ≤ m2Lf T Lr := by
  obtain ⟨hmc, hml⟩ := h.m2Merged_code hT d
  obtain ⟨hwn, -, hwl⟩ := h.m2Wy_bounds hT d
  have hB := h.keyBound_le
  obtain ⟨hV, hS⟩ := norm_bounds _ (r.m2Wy d).1 (2 * r.keyBound + 1) (m2M Y T) (by unfold m2M; omega) hmc
  set t := m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d) with ht
  have hnf : r.m2Nf d = t.norm ((r.m2Wy d).1, 2 * r.keyBound + 1) := rfl
  have hn3 : 3 * t.code.length ≤ m2nb T := by unfold m2nb; omega
  have hP : normP (r.m2Wy d).1 (2 * r.keyBound + 1) (m2M Y T) (3 * t.code.length) ≤ m2NP Y T Lr := by
    unfold normP m2NP; omega
  obtain ⟨hT1, -, -, hst⟩ := hV
  obtain ⟨more, hws, hml', hmo, -⟩ := hS
  rw [hnf]
  refine ⟨hT1.mono hP, fun st hst' y hy => ?_, fun n hn => ?_, ?_⟩
  · rcases hst st hst' y hy with h' | h'
    · exact Or.inl (h'.trans hP)
    · refine Or.inr (h'.trans (Nat.pow_le_pow_right (by norm_num) ?_))
      unfold m2Lf; omega
  · rw [hws] at hn
    rcases List.mem_append.1 hn with hn | hn
    · exact (hwn n hn).mono (by omega)
    · exact (nodeOK_allLe (hmo n hn)).mono (by have := hP; omega)
  · rw [hws, List.length_append]; unfold m2Lf; omega

end Record.Old

end SymPlGH.Paper.Section14Record
