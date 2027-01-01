module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexLinks

/-!
# Facts for following the runs through the cleared tree (Theorem 14.10, Lemma 14.23, Lemma 14.39)

The letter `p` of a list of atoms lies in one atom (`backL_split`). The atoms of a near item of a new crossing contain
no first half of a cup (`RTree.ptoks_near_noA`). An item token stands at one place of the contour of the cleared tree
of a vertex (`hubTok_pos_unique`). The near sides recorded at a half of a cup in the contour are near sides of
crossings of the re-rooted tree (`hubTok_cup_stack`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (W : WordProgram)

/-- **The letter `p` of a list of atoms lies in one atom.** -/
theorem backL_split : ∀ (Ch : List PAtom) {p : ℕ}, p < patomsFlen Cat W Ch →
    ∃ A₁ c A₂ o, Ch = A₁ ++ c :: A₂ ∧ p = patomsFlen Cat W A₁ + o ∧ o < c.flen Cat W ∧
      backL Cat W Ch p = c.back Cat W o
  | [], p, hp => by simp [patomsFlen_nil] at hp
  | c :: Ch, p, hp => by
    rw [patomsFlen_cons] at hp
    by_cases hc : p < c.flen Cat W
    · exact ⟨[], c, Ch, p, rfl, by simp [patomsFlen_nil], hc, by simp [backL, hc]⟩
    · obtain ⟨A₁, c', A₂, o, e, hpo, ho, hb⟩ := backL_split Ch (p := p - c.flen Cat W) (by omega)
      refine ⟨c :: A₁, c', A₂, o, by rw [e]; rfl, by rw [patomsFlen_cons]; omega, ho, ?_⟩
      simp only [backL, hc, ↓reduceIte, hb]

mutual
/-- **The atoms of a near item contain no first half of a cup.** -/
theorem RTree.ptoks_near_noA : ∀ (S : List CAtom) (L R : List PAtom) (acc : Option ℕ) (t : RTree) (s : BState),
    LGood L → ∀ κ P Lc, (CTok.item ⟨κ, some false, P⟩, Lc) ∈ t.ptoks S L R acc s → ∀ Q S', PAtom.cupA Q S' ∉ Lc
  | _, _, _, none, .equality .nil, _, _ => by intro _ _ _ h; simp [RTree.ptoks] at h
  | _, L, R, some Q, .equality .nil, s, hL => by
    intro κ P Lc h
    simp only [RTree.ptoks, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq,
      CTok.item.injEq, RItem.mk.injEq] at h
    rcases h with ⟨⟨-, -, -⟩, rfl⟩ | ⟨⟨-, h, -⟩, -⟩
    · exact hL.1
    · cases h
  | S, L, R, acc, .equality (.cons t rest), s, hL => by rw [RTree.ptoks]; exact RForest.ptoks_near_noA _ _ _ _ _ _ hL
  | S, L, R, acc, .crossing key p inv c, s, hL => by
    rw [RTree.ptoks]
    exact RTree.ptoks_near_noA _ _ _ _ _ _ (hL.cross _ fun _ _ => ⟨by simp, by simp⟩)
  | _, _, _, none, .readout _ _ _ _, _, _ => by intro _ _ _ h; simp [RTree.ptoks] at h
  | _, _, _, some _, .readout _ _ _ _, _, _ => by intro _ _ _ h; simp [RTree.ptoks] at h
  | _, _, _, none, .corner _, _, _ => by intro _ _ _ h; simp [RTree.ptoks] at h
  | _, L, R, some Q, .corner c, s, hL => by
    intro κ P Lc h
    simp only [RTree.ptoks, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq,
      CTok.item.injEq, RItem.mk.injEq, reduceCtorEq, false_and] at h
    rcases h with ⟨⟨-, -, -⟩, rfl⟩ | h | ⟨⟨-, h, -⟩, -⟩
    · exact hL.1
    · simp at h
    · cases h

theorem RForest.ptoks_near_noA : ∀ (S : List CAtom) (L R : List PAtom) (acc : Option ℕ) (cs : RForest) (s : BState),
    LGood L → ∀ κ P Lc, (CTok.item ⟨κ, some false, P⟩, Lc) ∈ cs.ptoks S L R acc s → ∀ Q S', PAtom.cupA Q S' ∉ Lc
  | _, _, _, _, .nil, _, _ => by intro _ _ _ h; simp [RForest.ptoks] at h
  | S, L, R, acc, .cons t .nil, s, hL => by rw [RForest.ptoks]; exact RTree.ptoks_near_noA _ _ _ _ _ _ hL
  | S, L, R, acc, .cons t (.cons t' rest), s, hL => by
    intro κ P Lc h
    rw [RForest.ptoks] at h
    rcases List.mem_append.mp h with h | h
    · exact RTree.ptoks_near_noA _ _ _ _ _ _ hL κ P Lc h
    · rcases List.mem_cons.mp h with h | h
      · simp at h
      · refine RForest.ptoks_near_noA _ _ _ _ _ _ ?_ κ P Lc h
        cases acc with
        | none => exact ⟨by simp [cupHalfB], by simp [cupHalfB]⟩
        | some Q =>
          refine ⟨by simp [cupHalfB], fun P' S' hm => ?_⟩
          simp only [cupHalfB, List.mem_singleton, PAtom.cupB.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          exact ⟨[], rfl, by simp⟩
end

section Hub

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ}
  {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

/-- **An item token stands at one place.** -/
theorem hubTok_pos_unique {it : RItem} {Ch Ch' : List PAtom} {pre post pre' post' : List (CTok × List PAtom)}
    (h : r.hubTok x = pre ++ (CTok.item it, Ch) :: post) (h' : r.hubTok x = pre' ++ (CTok.item it, Ch') :: post') :
    pre = pre' ∧ Ch = Ch' ∧ post = post' := by
  have hnd := hubTok_ks_nodup hs hS hd
  rw [h] at hnd
  obtain ⟨h₁, h₂, h₃⟩ := split_unique_filterMap tokKs pre post pre' post' _ _ hnd (h.symm.trans h') rfl rfl
  simp only [Prod.mk.injEq, true_and] at h₂
  exact ⟨h₁, h₂, h₃⟩

/-- **The near sides recorded at a half of a cup are near sides of crossings of the re-rooted tree.** -/
theorem hubTok_cup_stack {tk : CTok × List PAtom} (htk : tk ∈ r.hubTok x) {a : PAtom} (ha : a ∈ tk.2) {P : ℕ}
    {S : List CAtom} (hc : a.cupOf = some (P, S)) :
    ∀ b ∈ S, b ∈ (r.cvTree x).oatoms ∧ b.IsNear := by
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  have hm : a ∈ (r.cvTree x).midP [] none r.cvState := by
    rw [← hubTok_atoms hs hS hd]
    exact List.mem_flatMap.mpr ⟨tk, htk, ha⟩
  have := RTree.midP_cups (r.cvTree x) none r.cvState ((r.cvTree x).bare none r.cvState).2.1 [] hS.backward hn
    (fun _ h => by cases h) ⟨[], by simp⟩ (by simp [atomsWord, accWord, WordNode.dualWord]) a hm P S hc
  intro b hb
  rcases this.2 b hb with h | h
  · simp at h
  · exact h

end Hub

end SymPlGH.Paper.Section14Record
