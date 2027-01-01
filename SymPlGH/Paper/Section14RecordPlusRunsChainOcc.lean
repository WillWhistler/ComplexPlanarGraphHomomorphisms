module

public import SymPlGH.Paper.Section14RecordPlusRunsChainSplice
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameWords
public import SymPlGH.Paper.Section14RecordPlusRunsStarts

/-!
# The occurrences of a node in a port are disjoint intervals (Lemma 14.40, (R3))

In a program whose nodes refer to earlier nodes (`Backward`), the occurrences of a node `Q` of positive length in the
word of a node `P` (`subOcc`) lie inside that word (`subOcc_inside`) and are pairwise disjoint intervals
(`subOcc_disjoint`); so are those in a port (`portOccs_inside`, `portOccs_disjoint`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Words

theorem length_dualWord (w : Word) : (WordNode.dualWord w).length = w.length := by
  simp [WordNode.dualWord]

end Words

section Occ

variable {ws : WordProgram}

theorem getD_lt {P : ℕ} {nd : WordNode ℕ ℕ} (h : ws.getD P .empty = nd) (hne : nd ≠ .empty) :
    P < ws.length ∧ ws[P]? = some nd := by
  by_cases hP : P < ws.length
  · rw [List.getD_eq_getElem _ _ hP] at h
    exact ⟨hP, by rw [List.getElem?_eq_getElem hP, h]⟩
  · rw [List.getD_eq_default _ _ (by omega)] at h
    exact absurd h.symm hne

/-- An occurrence of `Q` in the word of `P` is found at or below `P`. -/
theorem subOcc_le (Q : ℕ) : ∀ (fuel P : ℕ) (kd : ℕ × Bool), kd ∈ subOcc ws Q fuel P → Q ≤ P
  | 0, _, _, h => by simp [subOcc] at h
  | fuel + 1, P, kd, h => by
      simp only [subOcc, List.mem_append] at h
      rcases h with h | h
      · split at h
        · omega
        · simp at h
      · split at h
        · rename_i a b _
          simp only [List.mem_append] at h
          rcases h with h | h
          · split at h
            · exact (subOcc_le Q fuel a kd h).trans (by omega)
            · simp at h
          · split at h
            · obtain ⟨kd', h', -⟩ := List.mem_map.mp h
              exact (subOcc_le Q fuel b kd' h').trans (by omega)
            · simp at h
        · rename_i a _
          split at h
          · obtain ⟨kd', h', -⟩ := List.mem_map.mp h
            exact (subOcc_le Q fuel a kd' h').trans (by omega)
          · simp at h
        · simp at h

theorem cat_facts {P a b : ℕ} (h : ws.getD P .empty = .cat a b) :
    ws.word P = (if a < P then ws.word a else []) ++ (if b < P then ws.word b else []) := by
  rw [word_eq_readBefore ws P, h]; rfl

theorem dual_facts {P a : ℕ} (h : ws.getD P .empty = .dual a) :
    ws.word P = WordNode.dualWord (if a < P then ws.word a else []) := by
  rw [word_eq_readBefore ws P, h]; rfl

theorem mem_cat_arm {Q fuel P a b : ℕ} {kd : ℕ × Bool} :
    kd ∈ (if a < P then subOcc ws Q fuel a else []) ++
      (if b < P then (subOcc ws Q fuel b).map (fun kd => (kd.1 + (if a < P then (ws.word a).length else 0), kd.2))
        else []) ↔
    (a < P ∧ kd ∈ subOcc ws Q fuel a) ∨
      (b < P ∧ ∃ u ∈ subOcc ws Q fuel b, (u.1 + (if a < P then (ws.word a).length else 0), u.2) = kd) := by
  by_cases ha : a < P <;> by_cases hb : b < P <;> simp [ha, hb]

theorem mem_dual_arm {Q fuel P a : ℕ} {kd : ℕ × Bool} :
    kd ∈ (if a < P then (subOcc ws Q fuel a).map
        (fun kd => ((ws.word a).length - kd.1 - (ws.word Q).length, !kd.2)) else []) ↔
    (a < P ∧ ∃ u ∈ subOcc ws Q fuel a, ((ws.word a).length - u.1 - (ws.word Q).length, !u.2) = kd) := by
  by_cases ha : a < P <;> simp [ha]

/-- **An occurrence of `Q` lies inside the word of `P`.** -/
theorem subOcc_inside (Q : ℕ) : ∀ (fuel P : ℕ) (kd : ℕ × Bool), kd ∈ subOcc ws Q fuel P →
    kd.1 + (ws.word Q).length ≤ (ws.word P).length
  | 0, _, _, h => by simp [subOcc] at h
  | fuel + 1, P, kd, h => by
      simp only [subOcc, List.mem_append] at h
      rcases h with h | h
      · split at h
        · subst P; simp at h; subst h; simp
        · simp at h
      · split at h
        · rename_i a b hab
          rw [cat_facts hab, List.length_append]
          rcases mem_cat_arm.mp h with ⟨ha, h⟩ | ⟨hb', u, hu, rfl⟩
          · have := subOcc_inside Q fuel a kd h; simp only [ha, ↓reduceIte]; omega
          · have := subOcc_inside Q fuel b u hu
            simp only [hb', ↓reduceIte]
            split <;> simp <;> omega
        · rename_i a hd
          rw [dual_facts hd, length_dualWord]
          obtain ⟨ha, u, hu, rfl⟩ := mem_dual_arm.mp h
          have := subOcc_inside Q fuel a u hu
          simp only [ha, ↓reduceIte]
          omega
        · simp at h

/-- **Distinct occurrences of `Q` of positive length in the word of `P` are disjoint intervals.** -/
theorem subOcc_disjoint (Q : ℕ) (hL : 0 < (ws.word Q).length) : ∀ (fuel P : ℕ) (kd kd' : ℕ × Bool),
    kd ∈ subOcc ws Q fuel P → kd' ∈ subOcc ws Q fuel P → kd ≠ kd' →
      kd.1 + (ws.word Q).length ≤ kd'.1 ∨ kd'.1 + (ws.word Q).length ≤ kd.1
  | 0, _, _, _, h, _, _ => by simp [subOcc] at h
  | fuel + 1, P, kd, kd', h, h', hne => by
      by_cases hPQ : P = Q
      · subst hPQ
        have hsub : ∀ k ∈ subOcc ws P (fuel + 1) P, k = (0, false) := by
          intro k hk
          simp only [subOcc, List.mem_append] at hk
          rcases hk with hk | hk
          · simpa using hk
          · exfalso
            split at hk
            · rcases mem_cat_arm.mp hk with ⟨ha, hk⟩ | ⟨hb', u, hu, -⟩
              · have := subOcc_le P fuel _ k hk; omega
              · have := subOcc_le P fuel _ u hu; omega
            · obtain ⟨ha, u, hu, -⟩ := mem_dual_arm.mp hk
              have := subOcc_le P fuel _ u hu; omega
            · simp at hk
        exact absurd ((hsub kd h).trans (hsub kd' h').symm) hne
      simp only [subOcc, List.mem_append, hPQ, ↓reduceIte, List.not_mem_nil, false_or] at h h'
      split at h
      · rename_i a b hab
        rw [hab] at h'
        rcases mem_cat_arm.mp h with ⟨ha, h⟩ | ⟨hb', u, hu, rfl⟩ <;>
          rcases mem_cat_arm.mp h' with ⟨ha', h'⟩ | ⟨hb'', u', hu', rfl⟩
        · exact subOcc_disjoint Q hL fuel a kd kd' h h' hne
        · have := subOcc_inside Q fuel a kd h; simp only [ha, ↓reduceIte]; omega
        · have := subOcc_inside Q fuel a kd' h'; simp only [ha', ↓reduceIte]; omega
        · have hne' : u ≠ u' := by rintro rfl; exact hne rfl
          have := subOcc_disjoint Q hL fuel b u u' hu hu' hne'
          simp only; omega
      · rename_i a hd
        rw [hd] at h'
        obtain ⟨ha, u, hu, rfl⟩ := mem_dual_arm.mp h
        obtain ⟨-, u', hu', rfl⟩ := mem_dual_arm.mp h'
        have hne' : u ≠ u' := by rintro rfl; exact hne rfl
        have h1 := subOcc_inside Q fuel a u hu
        have h2 := subOcc_inside Q fuel a u' hu'
        have := subOcc_disjoint Q hL fuel a u u' hu hu' hne'
        simp only
        omega
      · simp at h


/-- **The occurrences of a node of positive length in the word of a node are listed once each.** -/
theorem subOcc_nodup (Q : ℕ) (hL : 0 < (ws.word Q).length) : ∀ (f P : ℕ), (subOcc ws Q f P).Nodup
  | 0, _ => by simp [subOcc]
  | f + 1, P => by
      simp only [subOcc]
      rw [List.nodup_append]
      refine ⟨by split <;> simp, ?_, ?_⟩
      · split
        · rename_i a b hab
          rw [List.nodup_append]
          refine ⟨?_, ?_, ?_⟩
          · by_cases ha : a < P
            · simp only [ha, ↓reduceIte]; exact subOcc_nodup Q hL f a
            · simp [ha]
          · by_cases hb : b < P
            · simp only [hb, ↓reduceIte]
              refine (subOcc_nodup Q hL f b).map_on ?_
              rintro ⟨x1, x2⟩ _ ⟨y1, y2⟩ _ h
              simp only [Prod.mk.injEq] at h ⊢
              exact ⟨by omega, h.2⟩
            · simp [hb]
          · intro x hx y hy hxy
            subst hxy
            by_cases ha : a < P
            · by_cases hb : b < P
              · simp only [ha, hb, ↓reduceIte, List.mem_map] at hx hy
                obtain ⟨u, -, hu⟩ := hy
                have h1 := subOcc_inside Q f a x hx
                rw [← hu] at h1
                simp only at h1
                omega
              · simp [hb] at hy
            · simp [ha] at hx
        · rename_i a hd
          by_cases ha : a < P
          · simp only [ha, ↓reduceIte]
            refine (subOcc_nodup Q hL f a).map_on ?_
            rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy h
            have h1 := subOcc_inside Q f a _ hx
            have h2 := subOcc_inside Q f a _ hy
            simp only [Prod.mk.injEq, Bool.not_inj_iff] at h h1 h2 ⊢
            exact ⟨by omega, h.2⟩
          · simp [ha]
        · exact List.nodup_nil
      · intro x hx y hy hxy
        subst hxy
        by_cases hPQ : P = Q
        · subst hPQ
          exfalso
          split at hy
          · rcases mem_cat_arm.mp hy with ⟨ha, hk⟩ | ⟨hb', u, hu, -⟩
            · have := subOcc_le P f _ x hk; omega
            · have := subOcc_le P f _ u hu; omega
          · obtain ⟨ha, u, hu, -⟩ := mem_dual_arm.mp hy
            have := subOcc_le P f _ u hu; omega
          · simp at hy
        · simp [hPQ] at hx

theorem portOccs_inside (Q : ℕ) (p : ℕ × Bool) (kd : ℕ × Bool) (h : kd ∈ portOccs ws Q p) :
    kd.1 + (ws.word Q).length ≤ (ws.word p.1).length := by
  simp only [portOccs, List.mem_map] at h
  obtain ⟨k, hk, rfl⟩ := h
  have := subOcc_inside Q _ _ k hk
  by_cases hp : p.2 <;> simp [hp] <;> omega

theorem portOccs_disjoint (Q : ℕ) (hL : 0 < (ws.word Q).length) (p : ℕ × Bool) (kd kd' : ℕ × Bool)
    (h : kd ∈ portOccs ws Q p) (h' : kd' ∈ portOccs ws Q p) (hne : kd ≠ kd') :
    kd.1 + (ws.word Q).length ≤ kd'.1 ∨ kd'.1 + (ws.word Q).length ≤ kd.1 := by
  simp only [portOccs, List.mem_map] at h h'
  obtain ⟨k, hk, rfl⟩ := h
  obtain ⟨k', hk', rfl⟩ := h'
  have hne' : k ≠ k' := by rintro rfl; exact hne rfl
  have h1 := subOcc_inside Q _ _ k hk
  have h2 := subOcc_inside Q _ _ k' hk'
  have := subOcc_disjoint Q hL _ _ k k' hk hk' hne'
  by_cases hp : p.2 <;> simp [hp] <;> omega


theorem length_portWordAt (p : ℕ × Bool) : (portWordAt ws p).length = (ws.word p.1).length := by
  unfold portWordAt; split <;> simp [length_dualWord]

/-- **An occurrence of positive length is determined by its first letter.** -/
theorem blockLetter_zero_inj {n : ℕ} {S : CouponSignature n} {c : CExpr S} {Q : ℕ} (hL : 0 < (ws.word Q).length)
    {B B' : OccBlock} (hB : OccAt ws c Q B) (hB' : OccAt ws c Q B')
    (h : blockLetter ws Q B 0 = blockLetter ws Q B' 0) : B = B' := by
  obtain ⟨e, he, hel, bp, hbp, hbpo, hkd⟩ := hB
  obtain ⟨e', he', hel', bp', hbp', hbpo', hkd'⟩ := hB'
  simp only [blockLetter, Prod.mk.injEq] at h
  obtain ⟨hleaf, hpos⟩ := h
  have hee : e = e' := leavesFrom_eq_of_fst he he' (by rw [hel, hel', hleaf])
  subst hee
  have hb1 := portOccs_inside Q bp.2 _ hkd
  have hb2 := portOccs_inside Q bp'.2 _ hkd'
  simp only at hb1 hb2
  have hbb : bp = bp' := by
    obtain ⟨_, e2⟩ := e
    cases e2 <;> simp [leafPorts] at hbp hbp'
    case identity w | cup w | cap w => rw [hbp, hbp']
    case table l s t =>
      rcases hbp with rfl | rfl <;> rcases hbp' with rfl | rfl
      · rfl
      · exfalso; simp only at hbpo hbpo' hb1 hb2; rw [length_portWordAt] at hbpo'
        split at hpos <;> split at hpos <;> omega
      · exfalso; simp only at hbpo hbpo' hb1 hb2; rw [length_portWordAt] at hbpo
        split at hpos <;> split at hpos <;> omega
      · rfl
  subst hbb
  have hport : B.port = B'.port := by rw [← hbpo, ← hbpo']
  by_cases hkk : (B.off, B.rev) = (B'.off, B'.rev)
  · obtain ⟨b1, b2, b3, b4⟩ := B
    obtain ⟨c1, c2, c3, c4⟩ := B'
    simp only [Prod.mk.injEq] at hkk hport hleaf
    simp [hkk, hport, hleaf]
  · have := portOccs_disjoint Q hL bp.2 _ _ hkd hkd' hkk
    simp only at this
    exfalso
    split at hpos <;> split at hpos <;> omega

end Occ

end SymPlGH.Paper.Section14Record
