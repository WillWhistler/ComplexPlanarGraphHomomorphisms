module

public import SymPlGH.Decision.Even.CertFill

/-!
# The rule values of the interval calculation read only old slots and list slots

See Section 42 and Theorem 42.2. Every rule value of the augmented shape of a certificate with valid
structure (`preIds`) is a token list over the old slots (piece tensors, decomposition blocks), the slots
of the lists of reached types and identities (`preIds_reads`): it reads no coefficient slot and no unit
column.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal

variable {s : Shape} {lay : EvenLayout} (hok : LayOK s lay)
  (heb : ∀ c l, ∀ x ∈ s.eblk c l, x.2.2 < s.mats.length)
include hok heb

/-- The node identities read only slots below the second base index. -/
theorem idsNode_reads : ∀ x ∈ idsNode s lay, ReadsBelow (base2 s lay) x.1 := by
  intro x hx
  unfold idsNode at hx
  obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
  split_ifs at hx with h0
  · simp at hx
  obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
  have hf := mem_fills_piece hp
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    exact readsBelow_bin (by decide) (readsBelow_listSlot (mem_keys1 hf hi) hv) (readsBelow_pslot hok hp)
  · obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    exact readsBelow_bin (by decide) (readsBelow_listSlot (mem_keys3 hf hi hj) hv) (readsBelow_pslot hok hp)

/-- The old letter identities read only slots below the second base index. -/
theorem idsOld_reads {o : ℕ} {l : List ℕ} (hl : l ∈ lay.fills) :
    ∀ x ∈ idsOld s lay o l, ReadsBelow (base2 s lay) x.1 := by
  intro x hx
  simp only [idsOld] at hx
  obtain ⟨b, -, hx⟩ := List.mem_flatMap.1 hx
  have hB := readsBelow_getD (odecToks_reads (lay := lay) heb o) b
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨e, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    exact readsBelow_bin (by decide) (readsBelow_getD (decToks_reads (lay := lay) heb _ _) e)
      (readsBelow_bin (by decide) hB (readsBelow_listSlot (mem_keys1 hl hj) hv))
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨e, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    exact readsBelow_bin (by decide)
      (readsBelow_bin (by decide) (readsBelow_getD (decToks_reads (lay := lay) heb _ _) e) readsBelow_id)
      (readsBelow_bin (by decide) hB (readsBelow_listSlot (mem_keys3 hl hi hj) hv))

/-- The child identities read only slots below the second base index. -/
theorem idsChild_reads {k : ℕ} {l : List ℕ} (hk : k < lay.kinds.length) (hl : l ∈ lay.fills) :
    ∀ x ∈ idsChild s lay k l, ReadsBelow (base2 s lay) x.1 := by
  intro x hx
  simp only [idsChild] at hx
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨e, -, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨v, hv, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
        exact readsBelow_bin (by decide) (readsBelow_getD (decToks_reads (lay := lay) heb _ _) e)
          (readsBelow_bin (by decide) (readsBelow_listSlot (mem_keys0 hk hi) hv)
            (readsBelow_listSlot (mem_keys1 hl hj) hw))
      · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨i', hi', hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨e, -, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨v, hv, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
        exact readsBelow_bin (by decide)
          (readsBelow_bin (by decide) (readsBelow_getD (decToks_reads (lay := lay) heb _ _) e) readsBelow_id)
          (readsBelow_bin (by decide) (readsBelow_listSlot (mem_keys0 hk hi) hv)
            (readsBelow_listSlot (mem_keys3 hl hi' hj) hw))
    · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨j', hj', hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨e, -, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨v, hv, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      exact readsBelow_bin (by decide)
        (readsBelow_bin (by decide) readsBelow_id (readsBelow_getD (decToks_reads (lay := lay) heb _ _) e))
        (readsBelow_bin (by decide) (readsBelow_listSlot (mem_keys2 hk hi hj) hv)
          (readsBelow_listSlot (mem_keys1 hl hj') hw))
  · split_ifs at hx with hmk
    · obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      exact readsBelow_bin (by decide) readsBelow_id (readsBelow_listSlot (mem_keys1 hl hj) hv)
    · simp at hx

/-- **The rule values read only old slots and list slots.** -/
theorem preIds_reads : ∀ x ∈ preIds s lay, ReadsBelow (base2 s lay) x.1 := by
  intro x hx
  unfold preIds at hx
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · simp only [idsUnit, List.mem_singleton] at hx
      subst hx
      exact readsBelow_id
    · exact idsNode_reads hok heb x hx
  · obtain ⟨l, hl, hx⟩ := List.mem_flatMap.1 hx
    cases l with
    | nil => simp [idsFill] at hx
    | cons c l =>
      obtain ⟨hl', p, hp, hc⟩ := fills_cons hl
      simp only [idsFill] at hx
      split_ifs at hx with h2
      · exact idsChild_reads hok heb (kind_of_slot hok hp hc h2) hl' x hx
      · exact idsOld_reads hok heb hl' x hx

/-! ### The receiving types of the rule values are reached types -/

omit heb in
/-- The name of every decomposition token is a name of the shape. -/
theorem decToks_names (ci cj : ℕ) (e : ℕ) : ((decToks s ci cj).getD e (0, [])).1 ∈ names s := by
  have h : ∀ y ∈ decToks s ci cj, y.1 ∈ names s := by
    intro y hy
    have tg := hok.targets
    unfold decToks at hy
    unfold names
    split_ifs at hy with h1 h2 h2
    · simp only [List.mem_singleton] at hy; subst hy; simp
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact List.mem_range.2 (Nat.lt_succ_of_le (tg _ _ x hx))
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact List.mem_range.2 (Nat.lt_succ_of_le (tg _ _ x hx))
    · obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact List.mem_range.2 (Nat.lt_succ_of_le (tg _ _ z hz))
  rw [List.getD_eq_getElem?_getD]
  cases he : (decToks s ci cj)[e]? with
  | none => simp [names]
  | some y => exact h y (List.mem_of_getElem? he)

omit hok heb in
/-- The code `0` is a listed name. -/
theorem zero_mem_names : 0 ∈ names s := List.mem_range.2 (Nat.succ_pos _)

omit heb in
/-- The receiving key of every old letter identity is a listed key. -/
theorem idsOld_keys {o : ℕ} {l : List ℕ} (hl : (2 * o + 1) :: l ∈ lay.fills) :
    ∀ x ∈ idsOld s lay o l, x.2 ∈ keys s lay := by
  intro x hx
  simp only [idsOld] at hx
  obtain ⟨b, -, hx⟩ := List.mem_flatMap.1 hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨e, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
    exact mem_keys1 hl (decToks_names hok _ _ e)
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨e, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
    exact mem_keys3 hl (decToks_names hok _ _ e) hj

omit heb in
/-- The receiving key of every child identity is a listed key. -/
theorem idsChild_keys {k : ℕ} {l : List ℕ} (hl : (2 * k) :: l ∈ lay.fills) :
    ∀ x ∈ idsChild s lay k l, x.2 ∈ keys s lay := by
  intro x hx
  simp only [idsChild] at hx
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨j, -, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨e, -, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨v, -, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
        exact mem_keys1 hl (decToks_names hok _ _ e)
      · obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨i', -, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨e, -, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨v, -, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
        exact mem_keys3 hl (decToks_names hok _ _ e) hj
    · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨j, -, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨j', -, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨e, -, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨v, -, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
      exact mem_keys3 hl hi (decToks_names hok _ _ e)
  · split_ifs at hx with hmk
    · obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
      exact mem_keys3 hl zero_mem_names hj
    · simp at hx

/-- **Every rule value is received by a reached type.** -/
theorem preIds_keys : ∀ x ∈ preIds s lay, x.2 ∈ keys s lay := by
  intro x hx
  unfold preIds at hx
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · simp only [idsUnit, List.mem_singleton] at hx
      subst hx
      exact mem_keys1 (List.mem_cons_self) zero_mem_names
    · unfold idsNode at hx
      obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
      split_ifs at hx with h0
      · simp at hx
      have hk : p.1 - 1 < lay.kinds.length := (hok.parent p hp).resolve_left h0
      obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
        exact mem_keys0 hk hi
      · obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
        exact mem_keys2 hk hi hj
  · obtain ⟨l, hl, hx⟩ := List.mem_flatMap.1 hx
    cases l with
    | nil => simp [idsFill] at hx
    | cons c l =>
      simp only [idsFill] at hx
      split_ifs at hx with h2
      · have e2 : 2 * (c / 2) = c := by omega
        exact idsChild_keys hok (by rw [e2]; exact hl) x hx
      · have e2 : 2 * (c / 2) + 1 = c := by omega
        exact idsOld_keys hok (by rw [e2]; exact hl) x hx

end SymPlGH.Decision.Even.Cert
