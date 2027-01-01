module

public import SymPlGH.Paper.Section14RecordMoveM2FacesEnds
public import SymPlGH.Paper.Section14RecordItemKs

/-!
# Items keep their places after re-labelling (Lemma 14.8)

The items of the readings of a record of the run are keyed: no two share a key and a side. Re-labelling for the
contraction (`relabel`) keeps this for the items below the key bound (`relabel_ks_inj`): within one entry the items stay
distinct (`relabel_entry_nodup`), and two entries of different darts share none (`relabel_entries_disjoint`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem relabel_ks_inj {B : ℕ} {N : List ℕ} {a b : RItem} (ha : a.key < B) (hb : b.key < B)
    (h : (relabel B N a).ks = (relabel B N b).ks) : a.ks = b.ks := by
  unfold relabel RItem.ks at *
  split_ifs at h with h₁ h₂ h₂
  · simp only [Prod.mk.injEq] at h ⊢
    refine ⟨by omega, ?_⟩
    rcases ha' : a.side with _ | _ | _ <;> rcases hb' : b.side with _ | _ | _ <;> simp_all
  · simp only [Prod.mk.injEq] at h; omega
  · simp only [Prod.mk.injEq] at h; omega
  · exact h

theorem relabel_key_lt {B : ℕ} {N : List ℕ} {a : RItem} (ha : a.key < B) : (relabel B N a).key < 2 * B := by
  unfold relabel
  split
  · show B + a.key < 2 * B
    omega
  · omega

variable {K : RecordKit} {r : Record}

theorem faceItems_key_lt {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {i : ℕ} {it : RItem}
    (hit : it ∈ faceItems f i) : it.key < r.keyBound := by
  unfold faceItems at hit
  by_cases h : f.1.idxOf i < f.2.1.length
  · rw [List.getD_eq_getElem _ _ h] at hit
    exact itemKey_lt_keyBound hf (List.getElem_mem h) hit
  · rw [List.getD_eq_default _ _ (by omega)] at hit
    exact absurd hit List.not_mem_nil

/-- **Re-labelled, the items of an entry stay distinct.** -/
theorem relabel_entry_nodup (hI : RunInvCore K r) (N : List ℕ) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    {i : ℕ} (hi : i ∈ f.1) : (((faceItems f i).map (relabel r.keyBound N)).map RItem.ks).Nodup := by
  obtain ⟨hN, -, hlen⟩ := hI.facesNodup
  have hnd := entry_keys_nodup hI.keyed.1 hf hi ((List.nodup_flatMap.mp hN).1 f hf) (hlen f hf)
  rw [List.map_map]
  refine List.Nodup.map_on (fun a ha b hb e => ?_) (List.Nodup.of_map _ hnd)
  have e' := relabel_ks_inj (faceItems_key_lt hf ha) (faceItems_key_lt hf hb) e
  exact List.inj_on_of_nodup_map hnd ha hb e'

/-- **Re-labelled, the items of two entries of different darts are distinct.** -/
theorem relabel_entries_disjoint (hI : RunInvCore K r) (N : List ℕ) {f g : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) (hg : g ∈ r.faces) {i j : ℕ} (hi : i ∈ f.1) (hj : j ∈ g.1) (hij : i ≠ j) {a b : RItem}
    (ha : a ∈ faceItems f i) (hb : b ∈ faceItems g j) : (relabel r.keyBound N a).ks ≠ (relabel r.keyBound N b).ks := by
  intro e
  obtain ⟨hN, -, hlen⟩ := hI.facesNodup
  have e' := relabel_ks_inj (faceItems_key_lt hf ha) (faceItems_key_lt hg hb) e
  exact hij (item_pos_unique r hI.keyed.1 hN hlen hf hg hi hj ha hb e')

/-- A dart lies in at most one face of a record of the run. -/
theorem face_of_dart (hI : RunInvCore K r) {f f' : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hf' : f' ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) (hi' : i ∈ f'.1) : f = f' := by
  by_contra hne
  have hp := (List.nodup_flatMap.mp hI.facesNodup.1).2
  haveI : Std.Symm (Function.onFun List.Disjoint fun f : List ℕ × List (List RItem) × ℕ => f.1) :=
    ⟨fun _ _ h => List.Disjoint.symm h⟩
  exact hp.forall hf hf' hne hi hi'

/-- **An item re-labelled shares its key and side with no other item of the readings.** -/
theorem relabel_ks_ne (hI : RunInvCore K r) (N : List ℕ) {f f' : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hf' : f' ∈ r.faces) {i j : ℕ} (hi : i ∈ f.1) (hj : j ∈ f'.1) {g a : RItem} (hg : g ∈ faceItems f i)
    (ha : a ∈ faceItems f' j) (hne : j = i → a ≠ g) :
    (relabel r.keyBound N a).ks ≠ (relabel r.keyBound N g).ks := by
  by_cases hji : j = i
  · subst hji
    have := face_of_dart hI hf hf' hi hj
    subst this
    intro e
    obtain ⟨hN, -, hlen⟩ := hI.facesNodup
    have hnd := entry_keys_nodup hI.keyed.1 hf hi ((List.nodup_flatMap.mp hN).1 f hf) (hlen f hf)
    exact hne rfl (List.inj_on_of_nodup_map hnd ha hg
      (relabel_ks_inj (faceItems_key_lt hf ha) (faceItems_key_lt hf hg) e))
  · exact relabel_entries_disjoint hI N hf' hf hj hi hji ha hg

/-- The items of an entry of a record of the run are distinct. -/
theorem faceItems_nodup (hI : RunInvCore K r) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {i : ℕ}
    (hi : i ∈ f.1) : (faceItems f i).Nodup := by
  obtain ⟨hN, -, hlen⟩ := hI.facesNodup
  exact List.Nodup.of_map _ (entry_keys_nodup hI.keyed.1 hf hi ((List.nodup_flatMap.mp hN).1 f hf) (hlen f hf))

end SymPlGH.Paper.Section14Record
