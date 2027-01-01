module

public import SymPlGH.Paper.Section14RecordMoveWBBareMain

/-!
# One naming for all chains of a cleared tree (Theorem 14.10, clearing)

Each chain of a cleared tree agrees with its chain of the diagram under its own naming, which differs from the given
one only at the fresh key of the chain (`ChainAgrees`). The fresh keys of the chains are distinct and lie in the
range of keys that the clearing used (`RTree.bare_keys`), so one naming serves all chains (`glue_chains`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- The keys of a list of trees at or above `b`. -/
def freshKeys (b : ℕ) (rs : List RTree) : List ℕ := rs.flatMap fun r => r.keys.filter fun κ => decide (b ≤ κ)

theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → (∀ a ∈ l, ∀ b, R a b → S a b) → List.Forall₂ S l m
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h₁ h₂, h => .cons (h _ List.mem_cons_self _ h₁)
      (forall₂_imp_mem h₂ fun a ha b hab => h a (List.mem_cons_of_mem _ ha) b hab)

/-- **One naming for agreeing chains with distinct fresh keys.** -/
theorem glue_chains {Kt : OpenKit} {s : Bool} {ws : WordProgram} {nm : Naming} {b : ℕ} :
    ∀ {rs : List RTree} {cs : List CTree}, List.Forall₂ (ChainMatches Kt s ws nm b) rs cs →
      (freshKeys b rs).Nodup →
      ∃ g : Naming, (∀ κ, (κ ∉ freshKeys b rs) → g κ = nm κ) ∧
        List.Forall₂ (fun r c => r.NodesBelow ws.length ∧ CTree.Agrees Kt s c (r.toCTree ws g) ∧
          CTree.Merged (r.toCTree ws g) c) rs cs
  | [], [], .nil, _ => ⟨nm, fun _ _ => rfl, .nil⟩
  | r :: rs, c :: cs, .cons ⟨gr, hgr, hn, ha, hm⟩ h, hnd => by
    simp only [freshKeys, List.flatMap_cons] at hnd
    obtain ⟨g', hg', h'⟩ := glue_chains h (List.nodup_append.mp hnd).2.1
    have hdis := (List.nodup_append.mp hnd).2.2
    let g : Naming := fun κ => if κ ∈ r.keys ∧ b ≤ κ then gr κ else g' κ
    refine ⟨g, fun κ hκ => ?_, .cons ⟨hn, ?_⟩ (forall₂_imp_mem h' fun r' hr' c' hrc => ⟨hrc.1, ?_⟩)⟩
    · simp only [freshKeys, List.flatMap_cons, List.mem_append, not_or] at hκ
      have h₁ : ¬ (κ ∈ r.keys ∧ b ≤ κ) := fun hh => hκ.1 (List.mem_filter.mpr ⟨hh.1, by simpa using hh.2⟩)
      simp only [g, h₁, if_false]
      exact hg' κ hκ.2
    · rw [RTree.toCTree_congr ws gr g r fun κ hκ => ?_]
      · exact ⟨ha, hm⟩
      · by_cases hb : b ≤ κ
        · simp [g, hκ, hb]
        · have hκb : κ < b := by omega
          simp only [g, hb, and_false, if_false]
          rw [hgr κ (.inr hκb), hg' κ fun hm => by
            simp only [freshKeys, List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at hm
            obtain ⟨_, _, _, h⟩ := hm
            omega]
    · rw [RTree.toCTree_congr ws g' g r' fun κ hκ => ?_]
      · exact hrc.2
      · by_cases hh : κ ∈ r.keys ∧ b ≤ κ
        · exfalso
          have m₁ : κ ∈ r.keys.filter fun κ => decide (b ≤ κ) := List.mem_filter.mpr ⟨hh.1, by simpa using hh.2⟩
          have m₂ : κ ∈ freshKeys b rs := List.mem_flatMap.mpr ⟨r', hr', List.mem_filter.mpr ⟨hκ, by simpa using hh.2⟩⟩
          exact hdis κ m₁ κ m₂ rfl
        · simp only [g, hh, if_false]

theorem mem_freshKeys {b κ : ℕ} {rs : List RTree} : κ ∈ freshKeys b rs ↔ ∃ r ∈ rs, κ ∈ r.keys ∧ b ≤ κ := by
  simp [freshKeys]

mutual
/-- **The keys of the chains of a cleared tree**: the old keys below `b`, or fresh keys from the range the clearing
used; the fresh keys are distinct. -/
theorem RTree.bare_keys (b : ℕ) : ∀ (t : RTree) (acc : Option ℕ) (s : BState), (∀ κ ∈ t.keys, κ < b) → b ≤ s.2 →
    (∀ r ∈ (t.bare acc s).1, ∀ κ ∈ r.keys, κ < b ∨ (s.2 ≤ κ ∧ κ < (t.bare acc s).2.2)) ∧
      (freshKeys b (t.bare acc s).1).Nodup ∧ s.2 ≤ (t.bare acc s).2.2
  | .equality .nil, none, s, _, _ => ⟨fun r hr κ hκ => by
      simp only [RTree.bare, List.mem_singleton] at hr
      subst hr
      simp [RTree.keys, RForest.keys] at hκ, by simp [RTree.bare, freshKeys, RTree.keys, RForest.keys], le_refl _⟩
  | .equality .nil, some P, s, _, hb => by
    refine ⟨fun r hr κ hκ => ?_, ?_, Nat.le_succ _⟩
    · simp only [RTree.bare, List.mem_singleton] at hr
      subst hr
      simp only [RTree.keys, RForest.keys, List.mem_cons, List.not_mem_nil, or_false] at hκ
      subst hκ
      exact .inr ⟨le_refl _, Nat.lt_succ_self _⟩
    · simp only [RTree.bare, freshKeys, RTree.keys, RForest.keys, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact (List.nodup_singleton _).filter _
  | .equality (.cons t rest), acc, s, hk, hb => by
    rw [RTree.bare_equality_cons]
    exact RForest.bare_keys b (.cons t rest) acc s (by simpa [RTree.keys] using hk) hb
  | .crossing _ p inv c, acc, s, hk, hb => by
    rw [RTree.bare_crossing]
    exact RTree.bare_keys b c _ ((pushNode s.1 acc p inv).2, s.2) (fun κ hκ => hk κ (by simp [RTree.keys, hκ])) hb
  | .readout key _ _ _, none, s, hk, hb => by
    have : key < b := hk key (by simp [RTree.keys])
    refine ⟨fun r hr κ hκ => ?_, ?_, le_refl _⟩
    · simp only [RTree.bare, List.mem_singleton] at hr
      subst hr
      simp only [RTree.keys, List.mem_singleton] at hκ
      exact .inl (hκ ▸ this)
    · simp only [RTree.bare, freshKeys, List.flatMap_cons, List.flatMap_nil, List.append_nil, RTree.keys]
      simp [show ¬ b ≤ key by omega]
  | .readout _ _ _ _, some P, s, _, hb => by
    refine ⟨fun r hr κ hκ => ?_, ?_, Nat.le_succ _⟩
    · simp only [RTree.bare, List.mem_singleton] at hr
      subst hr
      simp only [RTree.keys, List.mem_singleton] at hκ
      subst hκ
      exact .inr ⟨le_refl _, Nat.lt_succ_self _⟩
    · simp only [RTree.bare, freshKeys, RTree.keys, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact (List.nodup_singleton _).filter _
  | .corner _, none, s, _, _ => ⟨fun r hr κ hκ => by
      simp only [RTree.bare, List.mem_singleton] at hr
      subst hr
      simp [RTree.keys] at hκ, by simp [RTree.bare, freshKeys, RTree.keys], le_refl _⟩
  | .corner _, some P, s, _, hb => by
    refine ⟨fun r hr κ hκ => ?_, ?_, Nat.le_succ _⟩
    · simp only [RTree.bare, List.mem_singleton] at hr
      subst hr
      simp only [RTree.keys, List.mem_cons, List.not_mem_nil, or_false] at hκ
      subst hκ
      exact .inr ⟨le_refl _, Nat.lt_succ_self _⟩
    · simp only [RTree.bare, freshKeys, RTree.keys, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact (List.nodup_singleton _).filter _

/-- The keys of the chains of a cleared forest. -/
theorem RForest.bare_keys (b : ℕ) : ∀ (cs : RForest) (acc : Option ℕ) (s : BState), (∀ κ ∈ cs.keys, κ < b) →
    b ≤ s.2 →
    (∀ r ∈ (cs.bare acc s).1, ∀ κ ∈ r.keys, κ < b ∨ (s.2 ≤ κ ∧ κ < (cs.bare acc s).2.2)) ∧
      (freshKeys b (cs.bare acc s).1).Nodup ∧ s.2 ≤ (cs.bare acc s).2.2
  | .nil, acc, s, _, _ => by simp [RForest.bare, freshKeys]
  | .cons t rest, acc, s, hk, hb => by
    obtain ⟨A₁, A₂, A₃⟩ := RTree.bare_keys b t acc s (fun κ hκ => hk κ (by simp [RForest.keys, hκ])) hb
    obtain ⟨B₁, B₂, B₃⟩ := RForest.bare_keys b rest acc (t.bare acc s).2
      (fun κ hκ => hk κ (by simp [RForest.keys, hκ])) (by omega)
    rw [RForest.bare_cons]
    refine ⟨fun r hr κ hκ => ?_, ?_, by dsimp only; omega⟩
    · rcases List.mem_append.mp hr with hr | hr
      · rcases A₁ r hr κ hκ with h | h
        · exact .inl h
        · exact .inr ⟨h.1, by dsimp only; omega⟩
      · rcases B₁ r hr κ hκ with h | h
        · exact .inl h
        · exact .inr ⟨by omega, h.2⟩
    · dsimp only
      rw [freshKeys, List.flatMap_append]
      refine List.nodup_append.mpr ⟨A₂, B₂, fun x hx y hy hxy => ?_⟩
      subst hxy
      obtain ⟨r₁, hr₁, hx₁, hbx⟩ := mem_freshKeys.mp hx
      obtain ⟨r₂, hr₂, hx₂, _⟩ := mem_freshKeys.mp hy
      rcases A₁ r₁ hr₁ x hx₁ with h | h
      · omega
      rcases B₁ r₂ hr₂ x hx₂ with h' | h'
      · omega
      · omega
end

end SymPlGH.Paper.Section14Record
