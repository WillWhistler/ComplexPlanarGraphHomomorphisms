module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesEntries

/-!
# The unshaded bigon on records: the readings without a crossing above the leaf (Theorem 14.10, `The content`)

Without a crossing above the leaf of the deleted `Q`, the record inserts the two sides of the new crossing
(`vacInsert`): the near side at the end of the entry of `φ i`, the far side in the entry of the dart after
`R (L⁻¹ kb)` (which is `kb`), after the items of its stretch. Listed by the darts of the face, these are the entries
`vacNoneEntries` (`vacInsert_entries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- The darts of a list of dart numbers below the count: one for each number. -/
theorem vac_dartsOf_length {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) :
    ∀ (l : List ℕ), (∀ i ∈ l, i < m) → (dartsOf e l).length = l.length
  | [], _ => rfl
  | i :: l, h => by
    have hi : i < m := h i List.mem_cons_self
    simp only [dartsOf, List.filterMap_cons, hi, ↓reduceDIte, List.length_cons]
    exact congrArg (· + 1) (vac_dartsOf_length e l fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- The darts of a list of dart numbers are read back as the numbers. -/
theorem vac_dartsOf_getElem {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) :
    ∀ (l : List ℕ) (hl : ∀ i ∈ l, i < m) (k : ℕ) (hk : k < (dartsOf e l).length),
      (e ((dartsOf e l)[k])).val = l[k]'(by rw [← vac_dartsOf_length e l hl]; exact hk)
  | [], _, k, hk => by simp [dartsOf] at hk
  | i :: l, h, k, hk => by
    have hi : i < m := h i List.mem_cons_self
    have hl : ∀ j ∈ l, j < m := fun j hj => h j (List.mem_cons_of_mem _ hj)
    have e₀ : dartsOf e (i :: l) = e.symm ⟨i, hi⟩ :: dartsOf e l := by simp [dartsOf, hi]
    rcases k with _ | k
    · simp only [e₀, List.getElem_cons_zero, Equiv.apply_symm_apply]
    · simp only [e₀, List.getElem_cons_succ]
      exact vac_dartsOf_getElem e l hl k _

section Insert

variable {r : Record} {i : ℕ}

/-- **The entries of a face after the insertion of the new crossing**, listed by the darts of the face. -/
theorem vacInsert_entries {Dt : Type} [Fintype Dt] [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {W₁ kb : Dt}
    (f : List ℕ × List (List RItem) × ℕ) (hnd : f.1.Nodup) (hlt : ∀ j ∈ f.1, j < r.graph.count)
    (hlen : f.2.1.length = f.1.length) (hφ : (e W₁).val = r.graph.vacPhi i)
    (hkb : r.graph.vacBeyond i ∈ f.1 → (e kb).val ∈ f.1 ∧ nextIn f.1 (r.graph.vacBeyond i) = (e kb).val)
    (hkb' : (e kb).val ∈ f.1 → r.graph.vacBeyond i ∈ f.1) (hWk : W₁ ≠ kb) :
    (vacInsert r i r.vacFreshKey (vacNode r.program.length (r.vacCross i)) f).2.1 =
      vacNoneEntries r i W₁ kb (r.stretchItems (r.graph.R (e kb).val)).length (dartsOf e f.1) f.2.1 := by
  have hL := vac_dartsOf_length e f.1 hlt
  have hWkv : (e W₁).val ≠ (e kb).val := fun h => hWk (e.injective (Fin.ext h))
  apply List.ext_getElem
  · simp only [vacInsert, vacNoneEntries, List.length_zipWith, hL, hlen, Nat.min_self]
    split_ifs <;> simp [hlen]
  intro k h₁ h₂
  have hkf : k < f.1.length := by
    simp only [vacNoneEntries, List.length_zipWith, hL, hlen, Nat.min_self] at h₂; exact h₂
  have hk₂ : k < f.2.1.length := by omega
  have hkL : k < (dartsOf e f.1).length := by omega
  have hdk := vac_dartsOf_getElem e f.1 hlt k hkL
  rw [show (vacNoneEntries r i W₁ kb (r.stretchItems (r.graph.R (e kb).val)).length (dartsOf e f.1) f.2.1)[k] = _
    from List.getElem_zipWith ..]
  -- the two places, by darts
  have cW : (dartsOf e f.1)[k] = W₁ ↔ f.1.idxOf (r.graph.vacPhi i) = k ∧ r.graph.vacPhi i ∈ f.1 := by
    constructor
    · intro h
      have hv : f.1[k] = r.graph.vacPhi i := by rw [← hdk, h, hφ]
      exact ⟨by rw [← hv]; exact hnd.idxOf_getElem k hkf, by rw [← hv]; exact List.getElem_mem _⟩
    · rintro ⟨h, hm⟩
      apply e.injective
      apply Fin.ext
      rw [hdk, hφ]
      have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)
      simp only [h] at this
      exact this
  have cK : (dartsOf e f.1)[k] = kb ↔
      f.1.idxOf (nextIn f.1 (r.graph.vacBeyond i)) = k ∧ r.graph.vacBeyond i ∈ f.1 := by
    constructor
    · intro h
      have hv : f.1[k] = (e kb).val := by rw [← hdk, h]
      have hvb := hkb' (by rw [← hv]; exact List.getElem_mem _)
      refine ⟨?_, hvb⟩
      rw [(hkb hvb).2, ← hv]
      exact hnd.idxOf_getElem k hkf
    · rintro ⟨h, hm⟩
      obtain ⟨hmk, hn⟩ := hkb hm
      apply e.injective
      apply Fin.ext
      rw [hdk]
      rw [hn] at h
      have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmk)
      simp only [h] at this
      exact this
  simp only [vacInsert]
  by_cases hW : (dartsOf e f.1)[k] = W₁
  · have hnK : ¬ ((dartsOf e f.1)[k] = kb) := fun h => hWk (hW.symm.trans h)
    obtain ⟨hi, hm⟩ := cW.mp hW
    have hnk : ¬ (f.1.idxOf (nextIn f.1 (r.graph.vacBeyond i)) = k ∧ r.graph.vacBeyond i ∈ f.1) :=
      fun h => hnK (cK.mpr h)
    simp only [hW, ↓reduceIte, hm]
    split_ifs with hvb
    · rw [List.getElem_modify, ite_eq_right (fun h => hnk ⟨h, hvb⟩), List.getElem_modify, ite_eq_left hi]
    · rw [List.getElem_modify, ite_eq_left hi]
  · simp only [hW, ↓reduceIte]
    by_cases hK : (dartsOf e f.1)[k] = kb
    · obtain ⟨hi, hm⟩ := cK.mp hK
      have hnw : ¬ (f.1.idxOf (r.graph.vacPhi i) = k ∧ r.graph.vacPhi i ∈ f.1) := fun h => hW (cW.mpr h)
      simp only [hK, ↓reduceIte]
      have hRk : r.graph.R (nextIn f.1 (r.graph.vacBeyond i)) = r.graph.R (e kb).val := by rw [(hkb hm).2]
      split_ifs with hφm
      · rw [List.getElem_modify, ite_eq_left hi, List.getElem_modify, ite_eq_right (fun h => hnw ⟨h, hφm⟩)]
        simp only [hRk]
      · rw [List.getElem_modify, ite_eq_left hi]
        simp only [hRk]
    · simp only [hK, ↓reduceIte]
      have hnw : ¬ (f.1.idxOf (r.graph.vacPhi i) = k ∧ r.graph.vacPhi i ∈ f.1) := fun h => hW (cW.mpr h)
      have hnk : ¬ (f.1.idxOf (nextIn f.1 (r.graph.vacBeyond i)) = k ∧ r.graph.vacBeyond i ∈ f.1) :=
        fun h => hK (cK.mpr h)
      split_ifs with hφm hvb hvb
      · rw [List.getElem_modify, ite_eq_right (fun h => hnk ⟨h, hvb⟩), List.getElem_modify,
          ite_eq_right (fun h => hnw ⟨h, hφm⟩)]
      · rw [List.getElem_modify, ite_eq_right (fun h => hnw ⟨h, hφm⟩)]
      · rw [List.getElem_modify, ite_eq_right (fun h => hnk ⟨h, hvb⟩)]
      · rfl

end Insert

end SymPlGH.Paper.Section14Record
