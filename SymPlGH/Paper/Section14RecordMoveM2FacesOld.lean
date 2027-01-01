module

public import SymPlGH.Paper.Section14RecordMoveM2FacesCycle
public import SymPlGH.Paper.Section14RecordMoveM2Op

/-!
# The entries of a face matched by a state (Lemma 14.23)

A face of a record matched by a face of a state listed as a cycle of the face walk (`FaceMatch`) gives the entry of
each of its darts with the dart before it in the walk: the legs of its items (`faceMatch_entry`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {Dt : Type}

/-- A list is a cycle list when one of its rotations is. -/
theorem IsCycleList.of_rotate_old {p : Equiv.Perm Dt} {L : List Dt} {j : ℕ} (h : IsCycleList p (L.rotate j)) :
    IsCycleList p L := by
  have hne : L ≠ [] := by
    intro e; apply h.ne_nil; rw [e]; rfl
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hle : j ≤ L.length * j := Nat.le_mul_of_pos_left j hpos
  have e : (L.rotate j).rotate (L.length * j - j) = L := by
    rw [List.rotate_rotate, Nat.add_sub_cancel' hle, List.rotate_length_mul]
  rw [← e]
  exact h.rotate _

theorem dartsOf_cons_lt {m : ℕ} (e : Dt ≃ Fin m) {i : ℕ} (hi : i < m) (l : List ℕ) :
    dartsOf e (i :: l) = e.symm ⟨i, hi⟩ :: dartsOf e l := by
  simp [dartsOf, hi]

/-- The darts of a list of dart numbers below the count: one for each number. -/
theorem dartsOf_length {m : ℕ} (e : Dt ≃ Fin m) : ∀ (l : List ℕ), (∀ i ∈ l, i < m) → (dartsOf e l).length = l.length
  | [], _ => rfl
  | i :: l, h => by
    rw [dartsOf_cons_lt e (h i List.mem_cons_self), List.length_cons, List.length_cons,
      dartsOf_length e l fun j hj => h j (List.mem_cons_of_mem _ hj)]

/-- **The darts of a list of dart numbers are read back as the numbers.** -/
theorem dartsOf_getElem {m : ℕ} (e : Dt ≃ Fin m) : ∀ (l : List ℕ) (hl : ∀ i ∈ l, i < m) (k : ℕ)
    (hk : k < (dartsOf e l).length), (e ((dartsOf e l)[k])).val = l[k]'(by rw [← dartsOf_length e l hl]; exact hk)
  | [], _, k, hk => by simp [dartsOf] at hk
  | i :: l, h, k, hk => by
    have hi : i < m := h i List.mem_cons_self
    have hl : ∀ j ∈ l, j < m := fun j hj => h j (List.mem_cons_of_mem _ hj)
    have e₀ := dartsOf_cons_lt e hi l
    rcases k with _ | k
    · simp only [e₀, List.getElem_cons_zero, Equiv.apply_symm_apply]
    · simp only [e₀, List.getElem_cons_succ]
      exact dartsOf_getElem e l hl k _

theorem mem_dartsOf {m : ℕ} (e : Dt ≃ Fin m) {l : List ℕ} {w : Dt} : w ∈ dartsOf e l ↔ (e w).val ∈ l := by
  unfold dartsOf
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    split_ifs at h with hlt
    simp only [Option.some.injEq] at h
    subst h
    simpa using hi
  · intro h
    exact ⟨(e w).val, h, by simp⟩

/-- **The entries of a face matched by a state face listed as a cycle of the walk**: each dart of the face, with the
dart before it in the walk, has the legs of its items as its entry. -/
theorem faceMatch_entry {K : RecordKit} {r : Record} {nm : Naming} {m : ℕ} (e : Dt ≃ Fin m)
    {entry : Dt → Dt → List SymPlGH.Decision.Even.Open.Item} {ltr : ℕ → Letter} {f : List ℕ × List (List RItem) × ℕ} {ds : List Dt}
    {R : List ℕ → ℂ} {rd : List SymPlGH.Decision.Even.Open.Item} (hm : FaceMatch K r nm e entry ltr f ds R rd) {φ : Equiv.Perm Dt}
    (hc : IsCycleList φ ds) (hnd : f.1.Nodup) (hlt : ∀ i ∈ f.1, i < m) (hlen : f.2.1.length = f.1.length)
    {w : Dt} (hw : (e w).val ∈ f.1) :
    entry w (φ⁻¹ w) = (readingLegs r.program nm (faceItems f (e w).val)).map Sum.inl := by
  obtain ⟨hent, j, t, hds, -, -⟩ := hm
  rw [hds] at hc
  have hc_l := IsCycleList.of_rotate_old hc
  have hL := dartsOf_length e f.1 hlt
  obtain ⟨-, hpt⟩ := (forall₂_entries_iff hc_l _ f.2.1).mp hent
  have hwL : w ∈ dartsOf e f.1 := (mem_dartsOf e).mpr hw
  obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem hwL
  have hk' : k < f.2.1.length := by rw [hlen, ← hL]; exact hk
  have := hpt k hk hk'
  rw [hkw] at this
  rw [this]
  congr 2
  have h₁ := dartsOf_getElem e f.1 hlt k hk
  rw [hkw] at h₁
  unfold faceItems
  rw [h₁, hnd.idxOf_getElem k (by rw [← hL]; exact hk), List.getD_eq_getElem _ _ hk']

end SymPlGH.Paper.Section14Record
