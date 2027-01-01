module

public import Mathlib

/-!
# The leaves read by the legs of the boxes at a vertex of the entrance

At a vertex of half-degree `m` with program nodes from `o`, the sector `k` writes boxes whose legs read, together with
the leg of the box of the edge on its wire `W_{s,1}`, the leaves `secBases m o k`; with the readout `o`, every leaf is
read at most twice over the sectors of the vertex (`secBases_count`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

/-- **The leaves read by the boxes of the sector `k`** and the leg of the edge box on its wire. -/
def secBases (m o k : ℕ) : List ℕ :=
  if m = 1 then [o + 1, o + 1, o]
  else if k = 0 then [o + 1]
  else if k + 1 < m then [o + 2 * m + k, o + k + 1, o + 2 * m + k, o + k]
  else [o + 3 * m - 1, o + m, o + 3 * m - 1, o + m - 1, o + m, o]

/-- A first half of the leaves read in a sector, all distinct across the sectors. -/
def secA (m o k : ℕ) : List ℕ :=
  if m = 1 then [o + 1, o]
  else if k = 0 then [o + 1]
  else if k + 1 < m then [o + 2 * m + k, o + k + 1]
  else [o + 3 * m - 1, o + m, o]

/-- The second half. -/
def secB (m o k : ℕ) : List ℕ :=
  if m = 1 then [o + 1]
  else if k = 0 then []
  else if k + 1 < m then [o + 2 * m + k, o + k]
  else [o + 3 * m - 1, o + m - 1, o + m]

theorem count_secBases (m o k ℓ : ℕ) : (secBases m o k).count ℓ = (secA m o k).count ℓ + (secB m o k).count ℓ := by
  unfold secBases secA secB
  split_ifs <;> simp only [List.count_cons, List.count_nil, beq_iff_eq] <;> split_ifs <;> omega

theorem mem_secA {m o k y : ℕ} (h : y ∈ secA m o k) :
    (m = 1 ∧ (y = o + 1 ∨ y = o)) ∨ (m ≠ 1 ∧ k = 0 ∧ y = o + 1) ∨
      (m ≠ 1 ∧ k ≠ 0 ∧ k + 1 < m ∧ (y = o + 2 * m + k ∨ y = o + k + 1)) ∨
      (m ≠ 1 ∧ k ≠ 0 ∧ ¬ k + 1 < m ∧ (y = o + 3 * m - 1 ∨ y = o + m ∨ y = o)) := by
  unfold secA at h
  split_ifs at h <;> simp at h <;> omega

theorem mem_secB {m o k y : ℕ} (h : y ∈ secB m o k) :
    (m = 1 ∧ y = o + 1) ∨ (m ≠ 1 ∧ k ≠ 0 ∧ k + 1 < m ∧ (y = o + 2 * m + k ∨ y = o + k)) ∨
      (m ≠ 1 ∧ k ≠ 0 ∧ ¬ k + 1 < m ∧ (y = o + 3 * m - 1 ∨ y = o + m - 1 ∨ y = o + m)) := by
  unfold secB at h
  split_ifs at h <;> simp at h <;> omega

theorem nodup_secA (m o : ℕ) (hm : 1 ≤ m) : ((List.range m).flatMap (secA m o)).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun k hk => ?_, List.nodup_range.pairwise_of_forall_ne fun a ha b hb hab => ?_⟩
  · have := List.mem_range.mp hk
    unfold secA; split_ifs <;> simp <;> omega
  · have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    intro y h1 h2
    have e1 := mem_secA h1
    have e2 := mem_secA h2
    omega

theorem nodup_secB (m o : ℕ) (hm : 1 ≤ m) : ((List.range m).flatMap (secB m o) ++ [o]).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_flatMap.mpr ⟨fun k hk => ?_,
    List.nodup_range.pairwise_of_forall_ne fun a ha b hb hab => ?_⟩, List.nodup_singleton o, ?_⟩
  · have := List.mem_range.mp hk
    unfold secB; split_ifs <;> simp <;> omega
  · have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    intro y h1 h2
    have e1 := mem_secB h1
    have e2 := mem_secB h2
    omega
  · intro y hy z hz
    simp only [List.mem_singleton] at hz
    subst hz
    obtain ⟨k, hk, hy⟩ := List.mem_flatMap.mp hy
    have := List.mem_range.mp hk
    have e := mem_secB hy
    omega

/-- **Every leaf of a vertex is read at most twice** by the legs of its boxes and its readout. -/
theorem secBases_count (m o ℓ : ℕ) (hm : 1 ≤ m) :
    ((List.range m).map fun k => (secBases m o k).count ℓ).sum + (if ℓ = o then 1 else 0) ≤ 2 := by
  have hA := List.nodup_iff_count_le_one.mp (nodup_secA m o hm) ℓ
  have hB := List.nodup_iff_count_le_one.mp (nodup_secB m o hm) ℓ
  rw [List.count_flatMap] at hA
  rw [List.count_append, List.count_flatMap, List.count_singleton] at hB
  have e : ((List.range m).map fun k => (secBases m o k).count ℓ).sum =
      ((List.range m).map fun k => (secA m o k).count ℓ).sum + ((List.range m).map fun k => (secB m o k).count ℓ).sum := by
    rw [← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro k _
    exact count_secBases m o k ℓ
  rw [e]
  simp only [Function.comp_def] at hA hB
  by_cases h : ℓ = o
  · subst h; simp at hB ⊢; omega
  · have h' : (o == ℓ) = false := by simp [Ne.symm h]
    simp only [h', Bool.false_eq_true, if_false, if_neg h] at hB ⊢
    omega

end SymPlGH.Paper.Section14Record
