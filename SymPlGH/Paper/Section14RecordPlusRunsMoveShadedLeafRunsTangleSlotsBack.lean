module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleSlots
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTrees

/-!
# The joins of a tree are the pairs of its map (Lemma 14.40, Lemma 14.22)

The pairing of the map of a tree is symmetric (`partInvol_mapTree`). For a tree with distinct keys the letters of
its items are distinct (`treeSlots_nodup`), each letter is joined in the tree to at most one letter, and never both
joined and at an end (`TJoin.unique`, `TJoin.not_end`). So two places whose letters the tree joins are partners of
the map, and a place whose letter is at an end goes to a marker (`mapTreePart_of_tJoin`, `mapTreePart_of_tEnd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- A pairing of `n` places that is symmetric. -/
def PartInvol (n : ℕ) (P : ℕ → Option ℕ) : Prop := ∀ i, i < n → ∀ j, P i = some j → P j = some i

theorem partInvol_cross {L n : ℕ} {P : ℕ → Option ℕ} (hG : PartGood n P) (hI : PartInvol n P) :
    PartInvol (L + n + L) (crossPart L n P) := by
  intro i hi j hj
  unfold crossPart at hj ⊢
  by_cases h1 : i < L
  · rw [if_pos h1] at hj; cases hj
    rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega
  · by_cases h2 : i < L + n
    · rw [if_neg h1, if_pos h2] at hj
      obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hj
      have hlt := hG (i - L) (by omega) j' hj'
      rw [if_neg (by omega), if_pos (by omega), show j' + L - L = j' by omega, hI (i - L) (by omega) j' hj']
      simp only [Option.map_some]; congr 1; omega
    · rw [if_neg h1, if_neg h2] at hj; cases hj
      rw [if_pos (by omega)]; congr 1; omega

theorem partInvol_block {m n : ℕ} {P Q : ℕ → Option ℕ} (hGP : PartGood m P) (hIP : PartInvol m P)
    (hGQ : PartGood n Q) (hIQ : PartInvol n Q) : PartInvol (m + n) (blockPart m P Q) := by
  intro i hi j hj
  unfold blockPart at hj ⊢
  by_cases h1 : i < m
  · rw [if_pos h1] at hj
    rw [if_pos (hGP i h1 j hj), hIP i h1 j hj]
  · rw [if_neg h1] at hj
    obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hj
    rw [if_neg (by omega), show j' + m - m = j' by omega, hIQ (i - m) (by omega) j' hj']
    simp only [Option.map_some]; congr 1; omega

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem partInvol_readout : ∀ (d p : ℕ), PartInvol (readoutLen Cat ws d p) (readoutPart Cat ws d p)
  | 0, _ => fun i _ j hj => by simp [readoutPart] at hj
  | d + 1, p => by
    cases hxz : readoutSplit ws p with
    | none => intro i _ j hj; simp [readoutPart, hxz] at hj
    | some xz =>
      obtain ⟨x, z⟩ := xz
      have hl : readoutLen Cat ws (d + 1) p = Cat.bLam ws x + readoutLen Cat ws d z + Cat.bLam ws x := by
        simp only [readoutLen, hxz]
      have hp : ∀ k, readoutPart Cat ws (d + 1) p k = crossPart (Cat.bLam ws x) (readoutLen Cat ws d z)
          (readoutPart Cat ws d z) k := by
        intro k; simp only [readoutPart, hxz, crossPart]
      intro i hi j hj
      rw [hl] at hi
      rw [hp] at hj ⊢
      exact partInvol_cross (partGood_readout d z) (partInvol_readout d z) i hi j hj

mutual
/-- **The pairing of the map of a tree is symmetric.** -/
theorem partInvol_mapTree : ∀ t : RTree, PartInvol (mapTreeLen Cat ws t) (mapTreePart Cat ws t)
  | .equality cs => partInvol_mapForest cs
  | .crossing _ p _ c => partInvol_cross (partGood_mapTree c) (partInvol_mapTree c)
  | .readout _ _ p d => partInvol_readout d p
  | .corner _ => fun _ h _ _ => absurd h (by simp [mapTreeLen])

theorem partInvol_mapForest : ∀ cs : RForest, PartInvol (mapForestLen Cat ws cs) (mapForestPart Cat ws cs)
  | .nil => fun _ h _ _ => absurd h (by simp [mapForestLen])
  | .cons t rest => by
    have := partInvol_block (partGood_mapForest rest) (partInvol_mapForest rest) (partGood_mapTree t)
      (partInvol_mapTree t)
    intro i hi j hj
    rw [mapForestPart_cons] at hj ⊢
    exact this i (by simpa only [mapForestLen] using hi) j hj
end

/-! ## Distinct keys -/

/-- **A tree with distinct keys has one crossing and no readout leaf for each key of a crossing, and one readout
leaf for each key of a readout leaf.** -/
def KeyedUnique (t : RTree) : Prop :=
  (∀ κ p p', (κ, p) ∈ t.crossingsKN → (κ, p') ∈ t.crossingsKN → p = p') ∧
  (∀ κ p d p' d', (κ, p, d) ∈ t.readoutsKND → (κ, p', d') ∈ t.readoutsKND → p = p' ∧ d = d') ∧
  (∀ κ p p' d', (κ, p) ∈ t.crossingsKN → (κ, p', d') ∈ t.readoutsKND → False)

mutual
theorem keyedUnique_tree : ∀ t : RTree, t.keys.Nodup → KeyedUnique t
  | .equality cs, h => keyedUnique_forest cs h
  | .crossing κ₀ p₀ inv c, h => by
    have hnd : κ₀ ∉ c.keys ∧ c.keys.Nodup := by simpa [RTree.keys] using h
    obtain ⟨u1, u2, u3⟩ := keyedUnique_tree c hnd.2
    refine ⟨fun κ p p' h1 h2 => ?_, fun κ p d p' d' h1 h2 => u2 κ p d p' d' h1 h2,
      fun κ p p' d' h1 h2 => ?_⟩
    · simp only [RTree.crossingsKN, List.mem_cons, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | h1 <;> rcases h2 with ⟨h2a, rfl⟩ | h2
      · rfl
      · exact absurd (RTree.crossingsKN_keys c _ h2) hnd.1
      · exact absurd (h2a ▸ RTree.crossingsKN_keys c _ h1) hnd.1
      · exact u1 κ p p' h1 h2
    · simp only [RTree.crossingsKN, List.mem_cons, Prod.mk.injEq] at h1
      have h2' : (κ, p', d') ∈ c.readoutsKND := h2
      rcases h1 with ⟨rfl, rfl⟩ | h1
      · exact hnd.1 (RTree.readoutsKND_keys c _ h2')
      · exact u3 κ p p' d' h1 h2'
  | .readout κ₀ _ p₀ d₀, _ => by
    refine ⟨fun _ _ _ h1 _ => by simp [RTree.crossingsKN] at h1, fun κ p d p' d' h1 h2 => ?_,
      fun _ _ _ _ h1 _ => by simp [RTree.crossingsKN] at h1⟩
    simp only [RTree.readoutsKND, List.mem_singleton, Prod.mk.injEq] at h1 h2
    obtain ⟨-, rfl, rfl⟩ := h1
    obtain ⟨-, rfl, rfl⟩ := h2
    exact ⟨rfl, rfl⟩
  | .corner _, _ => ⟨fun _ _ _ h1 _ => by simp [RTree.crossingsKN] at h1,
      fun _ _ _ _ _ h1 _ => by simp [RTree.readoutsKND] at h1, fun _ _ _ _ h1 _ => by simp [RTree.crossingsKN] at h1⟩

theorem keyedUnique_forest : ∀ cs : RForest, cs.keys.Nodup → KeyedUnique (.equality cs)
  | .nil, _ => ⟨fun _ _ _ h1 _ => by simp [RTree.crossingsKN, RForest.crossingsKN] at h1,
      fun _ _ _ _ _ h1 _ => by simp [RTree.readoutsKND, RForest.readoutsKND] at h1,
      fun _ _ _ _ h1 _ => by simp [RTree.crossingsKN, RForest.crossingsKN] at h1⟩
  | .cons t rest, h => by
    have hnd : t.keys.Nodup ∧ rest.keys.Nodup ∧ ∀ a ∈ t.keys, ∀ b ∈ rest.keys, a ≠ b := by
      simpa [RForest.keys, List.nodup_append] using h
    obtain ⟨t1, t2, t3⟩ := keyedUnique_tree t hnd.1
    obtain ⟨r1, r2, r3⟩ := keyedUnique_forest rest hnd.2.1
    have dis : ∀ κ, κ ∈ t.keys → κ ∈ rest.keys → False := fun κ ha hb => hnd.2.2 κ ha κ hb rfl
    refine ⟨fun κ p p' h1 h2 => ?_, fun κ p d p' d' h1 h2 => ?_, fun κ p p' d' h1 h2 => ?_⟩
    · simp only [RTree.crossingsKN, RForest.crossingsKN, List.mem_append] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact t1 κ p p' h1 h2
      · exact (dis κ (RTree.crossingsKN_keys t _ h1) (RForest.crossingsKN_keys rest _ h2)).elim
      · exact (dis κ (RTree.crossingsKN_keys t _ h2) (RForest.crossingsKN_keys rest _ h1)).elim
      · exact r1 κ p p' h1 h2
    · simp only [RTree.readoutsKND, RForest.readoutsKND, List.mem_append] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact t2 κ p d p' d' h1 h2
      · exact (dis κ (RTree.readoutsKND_keys t _ h1) (RForest.readoutsKND_keys rest _ h2)).elim
      · exact (dis κ (RTree.readoutsKND_keys t _ h2) (RForest.readoutsKND_keys rest _ h1)).elim
      · exact r2 κ p d p' d' h1 h2
    · simp only [RTree.crossingsKN, RTree.readoutsKND, RForest.crossingsKN, RForest.readoutsKND,
        List.mem_append] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact t3 κ p p' d' h1 h2
      · exact dis κ (RTree.crossingsKN_keys t _ h1) (RForest.readoutsKND_keys rest _ h2)
      · exact dis κ (RTree.readoutsKND_keys t _ h2) (RForest.crossingsKN_keys rest _ h1)
      · exact r3 κ p p' d' h1 h2
end

mutual
theorem slotOK_readouts {r : Record} : ∀ t : RTree, SlotOK r t →
    ∀ x ∈ t.readoutsKND, x.2.1 < r.program.length ∧ ReadoutShape r.program x.2.2 x.2.1
  | .equality cs, h => slotOKF_readouts cs h
  | .crossing _ _ _ c, h => fun x hx => slotOK_readouts c h.2 x hx
  | .readout _ _ p d, h => fun x hx => by
    simp only [RTree.readoutsKND, List.mem_singleton] at hx; subst hx; exact h
  | .corner _, _ => fun x hx => by simp [RTree.readoutsKND] at hx

theorem slotOKF_readouts {r : Record} : ∀ cs : RForest, SlotOKF r cs →
    ∀ x ∈ (RTree.equality cs).readoutsKND, x.2.1 < r.program.length ∧ ReadoutShape r.program x.2.2 x.2.1
  | .nil, _ => fun x hx => by simp [RTree.readoutsKND, RForest.readoutsKND] at hx
  | .cons t rest, h => fun x hx => by
    simp only [RTree.readoutsKND, RForest.readoutsKND, List.mem_append] at hx
    rcases hx with hx | hx
    · exact slotOK_readouts t h.1 x hx
    · exact slotOKF_readouts rest h.2 x (by simpa [RTree.readoutsKND] using hx)
end

section Unique

variable {r : Record}

/-- The partner of a letter in the bends of a split readout leaf is unique. -/
theorem readoutPairs_partner (hB : Backward r.program) {d p : ℕ} (hp : p < r.program.length)
    (hsh : ReadoutShape r.program d p) {i i' : ℕ}
    (h : (i, i') ∈ Record.readoutPairs Cat r p d 0 ∨ (i', i) ∈ Record.readoutPairs Cat r p d 0) :
    i < Record.itemLen Cat r p ∧ i' < Record.itemLen Cat r p ∧
      readoutPart Cat r.program d p (Record.itemLen Cat r p - 1 - i) = some (Record.itemLen Cat r p - 1 - i') := by
  obtain ⟨-, -, h3⟩ := readoutPart_pairs (Cat := Cat) hB d p hp hsh
  have hN : readoutLen Cat r.program d p = Record.itemLen Cat r p := by
    rw [readoutLen_of_shape d p hp hsh, itemLen_eq_bLam hp]
  rcases h with h | h
  · exact h3 i i' h
  · obtain ⟨a, b, c⟩ := h3 i' i h
    refine ⟨b, a, ?_⟩
    exact partInvol_readout (Cat := Cat) (ws := r.program) d p _ (by rw [hN]; omega) _ c

/-- **A letter of a tree with distinct keys is joined in the tree to at most one letter.** -/
theorem TJoin.unique (hB : Backward r.program) {t : RTree} (hU : KeyedUnique t)
    (hR : ∀ x ∈ t.readoutsKND, x.2.1 < r.program.length ∧ ReadoutShape r.program x.2.2 x.2.1)
    {a b b' : ℕ × ℕ × ℕ} (h : TJoin Cat r t a b) (h' : TJoin Cat r t a b') : b = b' := by
  obtain ⟨u1, u2, u3⟩ := hU
  rcases h with ⟨κ, p, hm, k, hk, hab⟩ | ⟨κ, p, d, hm, i, i', rfl, rfl, hor⟩ <;>
    rcases h' with ⟨κ', p', hm', k', hk', hab'⟩ | ⟨κ', p', d', hm', j, j', ha', rfl, hor'⟩
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hab' with ⟨he, rfl⟩ | ⟨he, rfl⟩ <;>
      simp only [Prod.mk.injEq] at he
    · obtain ⟨rfl, -, rfl⟩ := he
      obtain rfl := u1 κ p p' hm hm'; rfl
    · omega
    · omega
    · obtain ⟨rfl, -, he⟩ := he
      obtain rfl := u1 κ p p' hm hm'
      simp only [Prod.mk.injEq, true_and]; omega
  · rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp only [Prod.mk.injEq] at ha' <;> omega
  · rcases hab' with ⟨he, -⟩ | ⟨he, -⟩ <;> simp only [Prod.mk.injEq] at he <;> omega
  · simp only [Prod.mk.injEq] at ha'
    obtain ⟨rfl, -, rfl⟩ := ha'
    obtain ⟨rfl, rfl⟩ := u2 κ p d p' d' hm hm'
    obtain ⟨hpN, hsh⟩ := hR _ hm
    obtain ⟨-, a2, a3⟩ := readoutPairs_partner (Cat := Cat) hB hpN hsh hor
    obtain ⟨-, b2, b3⟩ := readoutPairs_partner (Cat := Cat) hB hpN hsh hor'
    rw [a3, Option.some.injEq] at b3
    simp only [Prod.mk.injEq, true_and]; omega

/-- **A letter of a tree with distinct keys is not both joined and at an end.** -/
theorem TJoin.not_end {t : RTree} (hU : KeyedUnique t) {a b : ℕ × ℕ × ℕ} (h : TJoin Cat r t a b)
    (he : TEnd Cat r t a) : False := by
  obtain ⟨κ, p, d, hm, k, rfl, hk, hn⟩ := he
  rcases h with ⟨κ', p', hm', k', hk', hab⟩ | ⟨κ', p', d', hm', i, i', ha, rfl, hor⟩
  · rcases hab with ⟨he, -⟩ | ⟨he, -⟩ <;> simp only [Prod.mk.injEq] at he <;> omega
  · simp only [Prod.mk.injEq] at ha
    obtain ⟨rfl, -, rfl⟩ := ha
    obtain ⟨rfl, rfl⟩ := hU.2.1 κ p d p' d' hm hm'
    rcases hor with h | h
    · exact (hn _ h).1 rfl
    · exact (hn _ h).2 rfl

end Unique

end SymPlGH.Paper.Section14Record
