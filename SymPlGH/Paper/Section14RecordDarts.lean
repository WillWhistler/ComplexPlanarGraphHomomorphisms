module

public import SymPlGH.Paper.Section14RecordDenotes

/-!
# The dart code after a move (Lemma 14.23)

Every move of Lemma 14.5 removes some darts of the remaining graph and rewires the rotation at the others. The dart
code after the move keeps the surviving darts in their order, renumbered by their rank among the survivors
(`DartCode.restrict`), with the rotation and the pairing read through the rewiring. If the darts of an open state
are enumerated by a dart code and the darts of a cut of it are the survivors, the cut is enumerated by rank
(`DartCode.restrict_enum`), and the rotation, pairing, shores and colours of the restricted code are read at the
ranks (`DartCode.restrict_getD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

/-- The rank of a dart among the survivors: the number of surviving darts before it. -/
def rankBelow (keep : ℕ → Bool) (i : ℕ) : ℕ := ((List.range i).filter keep).length

/-- **The dart code after a move**: the surviving darts (those with `keep`) in their order, the rotation `L` and the
pairing `R` read on them, renumbered by rank. -/
def DartCode.restrict (c : DartCode) (keep : ℕ → Bool) (L R : ℕ → ℕ) : DartCode :=
  ⟨((List.range c.count).filter keep).length,
    ((List.range c.count).filter keep).map (fun i => rankBelow keep (L i)),
    ((List.range c.count).filter keep).map (fun i => rankBelow keep (R i)),
    ((List.range c.count).filter keep).map (fun i => c.shore.getD i false),
    ((List.range c.count).filter keep).map (fun i => c.shaded.getD i false),
    ((List.range c.count).filter keep).map (fun i => c.cornerNames.getD i 0)⟩

theorem filter_range_split (keep : ℕ → Bool) (i k : ℕ) :
    (List.range (i + 1 + k)).filter keep =
      (List.range i).filter keep ++ ([i].filter keep ++ (List.range' (i + 1) k).filter keep) := by
  rw [List.range_add, List.filter_append, List.range_succ, List.filter_append, List.append_assoc]
  congr 2
  rw [List.range'_eq_map_range]

theorem rankBelow_lt (keep : ℕ → Bool) {i m : ℕ} (hi : i < m) (hk : keep i = true) :
    rankBelow keep i < ((List.range m).filter keep).length := by
  obtain ⟨k, rfl⟩ : ∃ k, m = i + 1 + k := ⟨m - i - 1, by omega⟩
  rw [filter_range_split]
  simp [rankBelow, hk]

theorem getElem_filter_range (keep : ℕ → Bool) {i m : ℕ} (hi : i < m) (hk : keep i = true)
    (h : rankBelow keep i < ((List.range m).filter keep).length) :
    ((List.range m).filter keep)[rankBelow keep i] = i := by
  obtain ⟨k, rfl⟩ : ∃ k, m = i + 1 + k := ⟨m - i - 1, by omega⟩
  simp only [filter_range_split] at h ⊢
  rw [List.getElem_append_right (by simp [rankBelow])]
  simp [rankBelow, hk]

theorem rankBelow_strictMono (keep : ℕ → Bool) {i j : ℕ} (hij : i < j) (hk : keep i = true) :
    rankBelow keep i < rankBelow keep j := rankBelow_lt keep hij hk

theorem rankBelow_injective (keep : ℕ → Bool) {i j : ℕ} (hi : keep i = true) (hj : keep j = true)
    (h : rankBelow keep i = rankBelow keep j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (Nat.ne_of_lt (rankBelow_strictMono keep hij hi))
  · exact hij
  · exact absurd h.symm (Nat.ne_of_lt (rankBelow_strictMono keep hij hj))

theorem getD_restrict_map {β : Type} (keep : ℕ → Bool) (m : ℕ) (f : ℕ → β) (b : β) {i : ℕ} (hi : i < m)
    (hk : keep i = true) :
    (((List.range m).filter keep).map f).getD (rankBelow keep i) b = f i := by
  have h := rankBelow_lt keep hi hk
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, getElem_filter_range keep hi hk h]

/-- The survivors are counted by the darts that survive. -/
theorem card_survivors {Dt E : Type} [Fintype Dt] [Fintype E] {m : ℕ} (e : Dt ≃ Fin m) (flag : E ↪ Dt)
    (keep : ℕ → Bool) (hflag : ∀ x : Dt, (∃ y, flag y = x) ↔ keep (e x) = true) :
    Fintype.card E = ((List.range m).filter keep).length := by
  classical
  have h₁ : Fintype.card E = (Finset.univ.filter fun x : Dt => keep (e x) = true).card := by
    rw [← Finset.card_univ, ← Finset.card_map flag]
    congr 1
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    exact hflag x
  have h₂ : (Finset.univ.filter fun x : Dt => keep (e x) = true).card =
      (Finset.univ.filter fun i : Fin m => keep i = true).card := by
    refine Finset.card_bij (fun x _ => e x) (by simp) (fun _ _ _ _ h => e.injective h) ?_
    intro i hi
    exact ⟨e.symm i, by simpa using hi, by simp⟩
  have h₃ : (Finset.univ.filter fun i : Fin m => keep i = true).card =
      ((Finset.range m).filter fun i => keep i = true).card := by
    refine Finset.card_bij (fun i _ => i.val) (by simp) (fun _ _ _ _ h => Fin.ext h) ?_
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨⟨i, hi.1⟩, by simpa using hi.2, rfl⟩
  have h₄ : ((Finset.range m).filter fun i => keep i = true).card = ((List.range m).filter keep).length := by
    rw [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe, Multiset.coe_card]
    simp
  rw [h₁, h₂, h₃, h₄]

/-- **The cut of an enumerated state is enumerated by rank among the survivors.** -/
theorem DartCode.restrict_enum {Dt E : Type} [Fintype Dt] [Fintype E] (c : DartCode) (e : Dt ≃ Fin c.count)
    (flag : E ↪ Dt) (keep : ℕ → Bool) (L R : ℕ → ℕ) (hflag : ∀ x : Dt, (∃ y, flag y = x) ↔ keep (e x) = true) :
    ∃ e' : E ≃ Fin (c.restrict keep L R).count, ∀ y, (e' y).val = rankBelow keep (e (flag y)) := by
  have hk : ∀ y, keep (e (flag y)) = true := fun y => (hflag _).1 ⟨y, rfl⟩
  let f : E → Fin (c.restrict keep L R).count := fun y =>
    ⟨rankBelow keep (e (flag y)), rankBelow_lt keep (e (flag y)).isLt (hk y)⟩
  have inj : Function.Injective f := by
    intro y y' h
    have h' := rankBelow_injective keep (hk y) (hk y') (congrArg Fin.val h)
    exact flag.injective (e.injective (Fin.ext h'))
  have card : Fintype.card E = (c.restrict keep L R).count := card_survivors e flag keep hflag
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨inj, by simp [card]⟩
  exact ⟨Equiv.ofBijective f bij, fun y => rfl⟩

/-- **The restricted code read at the rank of a survivor.** -/
theorem DartCode.restrict_getD (c : DartCode) (keep : ℕ → Bool) (L R : ℕ → ℕ) {i : ℕ} (hi : i < c.count)
    (hk : keep i = true) :
    (c.restrict keep L R).left.getD (rankBelow keep i) 0 = rankBelow keep (L i) ∧
      (c.restrict keep L R).right.getD (rankBelow keep i) 0 = rankBelow keep (R i) ∧
      (c.restrict keep L R).shore.getD (rankBelow keep i) false = c.shore.getD i false ∧
      (c.restrict keep L R).shaded.getD (rankBelow keep i) false = c.shaded.getD i false :=
  ⟨getD_restrict_map keep _ _ _ hi hk, getD_restrict_map keep _ _ _ hi hk, getD_restrict_map keep _ _ _ hi hk,
    getD_restrict_map keep _ _ _ hi hk⟩

/-- The corner names of the restricted code are read at the ranks. -/
theorem DartCode.restrict_cornerNames (c : DartCode) (keep : ℕ → Bool) (L R : ℕ → ℕ) {i : ℕ} (hi : i < c.count)
    (hk : keep i = true) :
    (c.restrict keep L R).cornerNames.getD (rankBelow keep i) 0 = c.cornerNames.getD i 0 :=
  getD_restrict_map keep _ _ _ hi hk

end SymPlGH.Paper.Section14Record
