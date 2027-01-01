module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKKCost

/-! Comparing the cost of a row of keys to its encoded length (Lemma 14.36). -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

private theorem kk_pair_size (m n : ℕ) :
    NB.size (Nat.pair m n) ≤ (NB.size m + NB.size n) * 2 := by
  simp only [NB, natBitEncoding_size_eq_natSize]
  apply Nat.size_le.mpr
  have h : max m n + 1 ≤ 2 ^ (m.size + n.size) := by
    apply Nat.succ_le_of_lt
    exact max_lt
      ((Nat.lt_size_self m).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
      ((Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))
  rw [pow_mul]
  exact (Nat.pair_lt_max_add_one_sq m n).trans_le (Nat.pow_le_pow_left h 2)

private theorem kk_steps_size (p : List Step) :
    p.length ≤ stepsBits.size p ∧ stepsBits.size p ≤ 6 * p.length + 2 := by
  unfold stepsBits
  induction p with
  | nil => rw [lsize_nil]; simp
  | cons s p ih =>
    have hs : stepBits.size s ≤ 2 := by
      cases s <;> simp only [stepBits, injBits_size, stepCode, NB, natBitEncoding_size_eq_natSize] <;> decide
    rw [listBitEncoding_size_cons', List.length_cons]
    omega

private theorem kk_cell_size (v : List Step × OccKey) :
    kCell v ≤ 2 * (prodBitEncoding stepsBits wrapKeyBits).size v ∧
      (prodBitEncoding stepsBits wrapKeyBits).size v ≤ 12 * (kCell v + 1) := by
  have h₁ := kk_steps_size v.1
  have h₂ : NB.size (Nat.unpair v.2.2.2).1 ≤ NB.size v.2.2.2 :=
    natBitEncoding_size_mono (Nat.unpair_left_le _)
  have h₃ : NB.size (Nat.unpair v.2.2.2).2 ≤ NB.size v.2.2.2 :=
    natBitEncoding_size_mono (Nat.unpair_right_le _)
  have h₄ := kk_pair_size (Nat.unpair v.2.2.2).1 (Nat.unpair v.2.2.2).2
  rw [Nat.pair_unpair] at h₄
  simp only [kCell, wrapKeyBits, prodBitEncoding_size]
  omega

private theorem kk_list_cost (ks : KeyList) : kCost ks ≤ geomKeysBits.size ks := by
  unfold geomKeysBits
  induction ks with
  | nil => simp
  | cons v ks ih =>
    obtain ⟨hl, hm⟩ := kCost_le.mp ih
    have hv := (kk_cell_size v).1
    rw [kCost_le, listBitEncoding_size_cons', List.length_cons, List.forall_mem_cons]
    exact ⟨by omega, by omega, fun u hu => (hm u hu).trans (Nat.le_add_right _ _)⟩

private theorem kk_list_size (ks : KeyList) (n : ℕ) (h : kCost ks ≤ n) :
    geomKeysBits.size ks ≤ 2 + n * (24 * (n + 1) + 2) := by
  obtain ⟨hl, hm⟩ := kCost_le.mp h
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)
  unfold geomKeysBits
  clear hl h
  induction ks with
  | nil => rw [lsize_nil]; simp
  | cons v ks ih =>
    obtain ⟨hv, ht⟩ := List.forall_mem_cons.mp hm
    have hc := (kk_cell_size v).2
    have hs := ih ht
    rw [listBitEncoding_size_cons', List.length_cons, Nat.succ_mul ks.length]
    omega

/-- The row encoding pays for its path lengths and both unpaired counter coordinates. -/
theorem kkCost_le_size (d : KK) : kkCost d ≤ 100 * (kkB.size d + 1) := by
  have h₁ := kk_list_cost d.1
  have h₂ := kk_list_cost d.2
  rw [kkCost, kkB, prodBitEncoding_size]
  omega

/-- Each list has at most the row cost many entries, each of linear size in that cost. -/
theorem kkB_size_le (d : KK) : kkB.size d ≤ 10000 * (kkCost d + 1)^2 := by
  have h₁ := kk_list_size d.1 (kkCost d) (kkCost_fst d)
  have h₂ := kk_list_size d.2 (kkCost d) (kkCost_snd d)
  rw [kkB, prodBitEncoding_size]
  nlinarith


end SymPlGH.Paper.Section14Composite
