module

public import SymPlGH.Paper.Section14PlusDiscFamilyFrontSeg

/-! # A single placement seen from an interval in the front -/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} {K : Kinds W A} {G F : Disc W A} {P : List Step} {i : ℕ}

private theorem front_miss {X : List W} {n i' : ℕ}
    (hs : FrontSeg K (G.insertCup K n X) (G.insT K n X P) F i')
    (he : ∀ j < (F.front K).length, insShift n (2 * X.length) (i + j) = i' + j)
    (ht : ∀ Q, G.insT K n X (P ++ Q) = G.insT K n X P ++ Q)
    (hi : ∀ Q, G.insId K n X (P ++ Q) = none) (hc : ∀ Q, G.insCut K n X (P ++ Q) = none) :
    FrontChange K G P F i n X :=
  .inr ⟨⟨ht, hi, hc, hs.fam⟩, i', hs, he⟩

private theorem shift_add (n u w i j i' : ℕ) (hu : u ≤ n)
    (h : insShift (n-u) w (i+j) = i'+j) :
    insShift n w (u+i+j) = u+i'+j := by
  unfold insShift at *
  split_ifs at * <;> omega

private theorem frame_len (K : Kinds W A) (p : List W) (a b : Disc W A) :
    ((cupFrame p a b).front K).length = (a.front K).length + (b.front K).length := by
  simp [cupFrame, Disc.front, Body.front]

private theorem cupFrame_hp (p : List W) (a b : Disc W A) (n : ℕ)
    (h0 : n ≠ 0) (h1 : ¬ ((cupFrame p a b).front K).length ≤ n)
    (hp : (cupFrame p a b).Placeable K n) :
    (n ≤ (a.front K).length ∧ a.Placeable K n) ∨
      ((a.front K).length < n ∧ b.Placeable K (n - (a.front K).length)) := by
  rw [cupFrame, Disc.Placeable] at hp
  have hp' := (hp.resolve_left h0).resolve_left h1
  rw [Body.Placeable, Body.Placeable] at hp'
  rw [frame_len] at h1
  rcases hp' with h | ⟨hlt, ⟨-, hp'⟩ | ⟨hlt', -⟩⟩
  · exact .inl h
  · exact .inr ⟨hlt, hp'⟩
  · omega

theorem FrontSeg.step {G F : Disc W A} {P : List Step} {i : ℕ}
    (h : FrontSeg K G P F i) (n : ℕ) (X : List W)
    (hp : G.Placeable K n) (hn : n ≤ (G.front K).length) :
    FrontChange K G P F i n X := by
  by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (G.front K).length ≤ n)
  · refine .inr ⟨insMiss_ends h.fam h01, ?_⟩
    rw [Disc.insT_ends G n X P h01, insertCup_ends G n X h01]
    by_cases h0 : n = 0
    · simp only [h0, ite_true, List.cons_append, List.nil_append]
      refine ⟨_, .right _ _ h, ?_⟩
      intro j _
      simp [insShift, Disc.front, len_dualStr]; omega
    · simp only [h0, ite_false]
      refine ⟨_, .left _ _ h, ?_⟩
      intro j hj
      have hb := h.bound
      exact ite_eq_left (by omega)
  have h0 : n ≠ 0 := fun h => h01 (.inl h)
  have h1 : ¬ (G.front K).length ≤ n := fun h => h01 (.inr ⟨h0,h⟩)
  match G, P, F, i, h, hp, h1 with
  | G, _, _, _, .self _, _, _ => exact .inl ⟨n, .here, .self _, by simp⟩
  | _, _, _, i, .seam (a := a) p l h, hp, h1 =>
    rw [Disc.Placeable] at hp
    have hp' := (hp.resolve_left h0).resolve_left h1
    have ha : n ≤ (a.front K).length := by simp [Disc.front, Body.front] at h1; omega
    rw [Body.Placeable] at hp'
    have hpa := (hp'.resolve_right (fun e => (Nat.not_lt.mpr ha) e.1)).2
    rcases h.step n X hpa ha with ⟨m,hr,hs,he⟩ | ⟨⟨ht,hi,hc,-⟩,i',hs,he⟩
    · refine .inl ⟨m,.localS h0 h1 (.disc ha hr),?_,he⟩
      simp only [Disc.insertCup, Body.insertCup, h0, h1, ha, ite_true, ite_false]
      exact .seam _ _ hs
    · refine front_miss (i' := i') ?_ he (fun Q => ?_) (fun Q => ?_) (fun Q => ?_)
      · simp only [Disc.insertCup, Body.insertCup, Disc.insT, Body.insT, h0, h1, ha, ite_true, ite_false]
        exact .seam _ _ hs
      · simp only [Disc.insT, Body.insT, List.cons_append, h0, h1, ha, ite_true, ite_false, ht]
      · simp only [Disc.insId, Body.insId, List.cons_append, h0, h1, ha, ite_true, ite_false, hi, Option.map_none]
      · simp only [Disc.insCut, Body.insCut, List.cons_append, h0, h1, ha, ite_true, ite_false, hc]
  | _, _, _, _, .wrap (a := a) (i := i) p Y l h, hp, h1 =>
    rw [Disc.Placeable] at hp
    obtain ⟨hle, hge, hpa⟩ := (hp.resolve_left h0).resolve_left h1
    rcases h.step _ X hpa (by omega) with ⟨m,hr,hs,he⟩ | ⟨⟨ht,hi,hc,-⟩,i',hs,he⟩
    · refine .inl ⟨m,.wrap h0 h1 hr,?_,by omega⟩
      simp only [Disc.insertCup, h0, h1, ite_false]
      exact .wrap _ _ _ hs
    · refine front_miss (i' := Y.length + i') ?_ (fun j hj => shift_add _ _ _ _ _ _ hle (he j hj))
        (fun Q => ?_) (fun Q => ?_) (fun Q => ?_)
      · simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false, List.cons_append, List.nil_append]
        exact .wrap _ _ _ hs
      · simp only [Disc.insT, List.cons_append, List.nil_append, h0, h1, ite_false, ht]
      · simp only [Disc.insId, List.cons_append, h0, h1, ite_false, hi, Option.map_none]
      · simp only [Disc.insCut, List.cons_append, h0, h1, ite_false, hc]
  | _, _, _, i, .left (a := a) p b h, hp, h1 =>
    have hb' : n - (a.front K).length ≤ (b.front K).length := by rw [frame_len] at h1; omega
    have hc' := cupFrame_hp p a b n h0 h1 hp
    unfold cupFrame at h1 ⊢
    rcases hc' with ⟨ha,hpa⟩ | ⟨hlt,-⟩
    · rcases h.step n X hpa ha with ⟨m,hr,hs,he⟩ | ⟨⟨ht,hi,hc,-⟩,i',hs,he⟩
      · refine .inl ⟨m,.localN h0 h1 (.disc ha hr),?_,he⟩
        simp only [Disc.insertCup, Body.insertCup, h0, h1, ha, ite_true, ite_false]
        exact .left _ _ hs
      · refine front_miss (i' := i') ?_ he (fun Q => ?_) (fun Q => ?_) (fun Q => ?_)
        · simp only [Disc.insertCup, Body.insertCup, Disc.insT, Body.insT, h0, h1, ha, ite_true, ite_false]
          exact .left _ _ hs
        · simp only [Disc.insT, Body.insT, List.cons_append, h0, h1, ha, ite_true, ite_false, ht]
        · simp only [Disc.insId, Body.insId, List.cons_append, h0, h1, ha, ite_true, ite_false, hi, Option.map_none]
        · simp only [Disc.insCut, Body.insCut, List.cons_append, h0, h1, ha, ite_true, ite_false, hc]
    · have ha := Nat.not_le.mpr hlt
      refine front_miss (i' := i) ?_ ?_ (fun Q => ?_) (fun Q => ?_) (fun Q => ?_)
      · simp only [Disc.insertCup, Body.insertCup, Disc.insT, Body.insT, h0, h1, ha, hb', ite_false, ite_true]
        exact .left _ _ h
      · intro j hj; have ht := h.bound; exact ite_eq_left (by omega)
      · simp only [Disc.insT, Body.insT, List.cons_append, h0, h1, ha, ite_false]
      · simp only [Disc.insId, Body.insId, List.cons_append, h0, h1, ha, ite_false]
      · simp only [Disc.insCut, Body.insCut, List.cons_append, h0, h1, ha, ite_false]
  | _, _, _, _, .right (b := b) (i := i) p a h, hp, h1 =>
    have hb : n - (a.front K).length ≤ (b.front K).length := by rw [frame_len] at h1; omega
    have hc' := cupFrame_hp p a b n h0 h1 hp
    unfold cupFrame at h1 ⊢
    rcases hc' with ⟨ha,hpa⟩ | ⟨hlt,hpb⟩
    · refine front_miss (i' := ((a.insertCup K n X).front K).length + i) ?_ ?_
        (fun Q => ?_) (fun Q => ?_) (fun Q => ?_)
      · simp only [Disc.insertCup, Body.insertCup, Disc.insT, Body.insT, h0, h1, ha, ite_true, ite_false]
        exact .right _ _ h
      · intro j _
        rw [len_front_insertCup a n X hpa ha]
        unfold insShift; split <;> omega
      · simp only [Disc.insT, Body.insT, List.cons_append, h0, h1, ha, ite_true, ite_false]
      · simp only [Disc.insId, Body.insId, List.cons_append, h0, h1, ha, ite_true, ite_false]
      · simp only [Disc.insCut, Body.insCut, List.cons_append, h0, h1, ha, ite_true, ite_false]
    · have ha := Nat.not_le.mpr hlt
      rcases h.step _ X hpb hb with ⟨m,hr,hs,he⟩ | ⟨⟨ht,hi,hc,-⟩,i',hs,he⟩
      · refine .inl ⟨m,.localN h0 h1 (.discR ha (.disc hb hr)),?_,by omega⟩
        simp only [Disc.insertCup, Body.insertCup, h0, h1, ha, hb, ite_true, ite_false]
        exact .right _ _ hs
      · refine front_miss (i' := (a.front K).length + i') ?_
          (fun j hj => shift_add _ _ _ _ _ _ (Nat.le_of_lt hlt) (he j hj)) (fun Q => ?_) (fun Q => ?_) (fun Q => ?_)
        · simp only [Disc.insertCup, Body.insertCup, Disc.insT, Body.insT, h0, h1, ha, hb, ite_true, ite_false]
          exact .right _ _ hs
        · simp only [Disc.insT, Body.insT, List.cons_append, h0, h1, ha, hb, ite_true, ite_false, ht]
        · simp only [Disc.insId, Body.insId, List.cons_append, h0, h1, ha, hb, ite_true, ite_false, hi, Option.map_none]
        · simp only [Disc.insCut, Body.insCut, List.cons_append, h0, h1, ha, hb, ite_true, ite_false, hc]
termination_by structural h

end SymPlGH.Paper.Section14Composite
