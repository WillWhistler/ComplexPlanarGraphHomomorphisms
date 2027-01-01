module

public import SymPlGH.Paper.Section14PlusDiscFamilyFrontSync

/-! # Placements strictly after the beginning of a visible child -/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite


variable {W A : Type} {K : Kinds W A} {G0 G F0 F : Disc W A} {P0 P : List Step} {i : ℕ}

private theorem sync_miss {X : List W} {n : ℕ}
    (hs : FrontSync K G0 P0 F0 i (G.insertCup K n X) (G.insT K n X P) F)
    (he : i + (F.front K).length ≤ n)
    (ht : ∀ Q, G.insT K n X (P ++ Q) = G.insT K n X P ++ Q)
    (hi : ∀ Q, G.insId K n X (P ++ Q) = none) (hc : ∀ Q, G.insCut K n X (P ++ Q) = none) :
    SyncChange K G0 P0 F0 i G P F n X :=
  .inr ⟨⟨ht, hi, hc, hs.seg.fam⟩, hs, he⟩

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


theorem FrontSync.step {G0 G F0 F : Disc W A} {P0 P : List Step} {i : ℕ}
    (h : FrontSync K G0 P0 F0 i G P F) (n : ℕ) (X : List W)
    (hp : G.Placeable K n) (hidx : i < n) (hX : ∀ w ∈ X, ¬ K.colour w) :
    SyncChange K G0 P0 F0 i G P F n X := by
  have h0 : n ≠ 0 := by omega
  by_cases h1 : (G.front K).length ≤ n
  · have h01 : n = 0 ∨ (¬ n = 0 ∧ (G.front K).length ≤ n) := .inr ⟨h0,h1⟩
    refine .inr ⟨insMiss_ends h.seg.fam h01, ?_, h.seg.bound.trans h1⟩
    rw [Disc.insT_ends G n X P h01, insertCup_ends G n X h01]
    simp only [h0, ite_false]
    exact .pad _ _ h (.bend X)
  match G0, P0, F0, G, P, F, i, h, hp, h1, hidx with
  | _, _, _, G, _, _, _, .self _ _, _, h1, _ =>
    exact .inl ⟨n, .here, .self _ _, by simp, Nat.lt_of_not_ge h1⟩
  | _, _, _, _, _, _, i, .seam (a := a) p l h, hp, h1, hidx =>
    rw [Disc.Placeable] at hp
    have hp' := (hp.resolve_left h0).resolve_left h1
    have ha : n ≤ (a.front K).length := by simp [Disc.front, Body.front] at h1; omega
    rw [Body.Placeable] at hp'
    have hpa := (hp'.resolve_right (fun e => (Nat.not_lt.mpr ha) e.1)).2
    rcases h.step n X hpa hidx hX with ⟨m,hr,hs,he,hm⟩ | ⟨⟨ht,hi,hc,-⟩,hs,he⟩
    · refine .inl ⟨m,.localS h0 h1 (.disc ha hr),?_,he,hm⟩
      simp only [Disc.insertCup, Body.insertCup, h0, h1, ha, ite_true, ite_false]
      exact .seam _ _ hs
    · refine sync_miss ?_ he (fun Q => ?_) (fun Q => ?_) (fun Q => ?_)
      · simp only [Disc.insertCup, Body.insertCup, Disc.insT, Body.insT, h0, h1, ha, ite_true, ite_false]
        exact .seam _ _ hs
      · simp only [Disc.insT, Body.insT, List.cons_append, h0, h1, ha, ite_true, ite_false, ht]
      · simp only [Disc.insId, Body.insId, List.cons_append, h0, h1, ha, ite_true, ite_false, hi, Option.map_none]
      · simp only [Disc.insCut, Body.insCut, List.cons_append, h0, h1, ha, ite_true, ite_false, hc]
  | _, _, _, _, _, _, _, .wrap (a := a) (i := i) p Y l h, hp, h1, hidx =>
    rw [Disc.Placeable] at hp
    obtain ⟨hle, hge, hpa⟩ := (hp.resolve_left h0).resolve_left h1
    rcases h.step (n-Y.length) X hpa (by omega) hX with ⟨m,hr,hs,he,hm⟩ | ⟨⟨ht,hi,hc,-⟩,hs,he⟩
    · refine .inl ⟨m,.wrap h0 h1 hr,?_,by omega,hm⟩
      simp only [Disc.insertCup, h0, h1, ite_false]
      exact .wrap _ _ _ hs
    · refine sync_miss ?_ (by omega)
        (fun Q => ?_) (fun Q => ?_) (fun Q => ?_)
      · simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false, List.cons_append, List.nil_append]
        exact .wrap _ _ _ hs
      · simp only [Disc.insT, List.cons_append, List.nil_append, h0, h1, ite_false, ht]
      · simp only [Disc.insId, List.cons_append, h0, h1, ite_false, hi, Option.map_none]
      · simp only [Disc.insCut, List.cons_append, h0, h1, ite_false, hc]
  | _, _, _, _, _, _, i, .left (a := a) (c := b) p h hbc, hp, h1, hidx =>
    have hb' : n - (a.front K).length ≤ (b.front K).length := by rw [frame_len] at h1; omega
    have hc' := cupFrame_hp p a b n h0 h1 hp
    unfold cupFrame at h1 ⊢
    rcases hc' with ⟨ha,hpa⟩ | ⟨hlt,hpb⟩
    · rcases h.step n X hpa hidx hX with ⟨m,hr,hs,he,hm⟩ | ⟨⟨ht,hi,hc,-⟩,hs,he⟩
      · refine .inl ⟨m,.localN h0 h1 (.disc ha hr),?_,he,hm⟩
        simp only [Disc.insertCup, Body.insertCup, h0, h1, ha, ite_true, ite_false]
        exact .left _ hs hbc
      · refine sync_miss ?_ he (fun Q => ?_) (fun Q => ?_) (fun Q => ?_)
        · simp only [Disc.insertCup, Body.insertCup, Disc.insT, Body.insT, h0, h1, ha, ite_true, ite_false]
          exact .left _ hs hbc
        · simp only [Disc.insT, Body.insT, List.cons_append, h0, h1, ha, ite_true, ite_false, ht]
        · simp only [Disc.insId, Body.insId, List.cons_append, h0, h1, ha, ite_true, ite_false, hi, Option.map_none]
        · simp only [Disc.insCut, Body.insCut, List.cons_append, h0, h1, ha, ite_true, ite_false, hc]
    · have ha := Nat.not_le.mpr hlt
      refine sync_miss ?_ ?_ (fun Q => ?_) (fun Q => ?_) (fun Q => ?_)
      · simp only [Disc.insertCup, Body.insertCup, Disc.insT, Body.insT, h0, h1, ha, hb', ite_false, ite_true]
        exact .left _ h (.cup _ _ hbc hpb hb' hX)
      · exact h.seg.bound.trans hlt.le
      · simp only [Disc.insT, Body.insT, List.cons_append, h0, h1, ha, ite_false]
      · simp only [Disc.insId, Body.insId, List.cons_append, h0, h1, ha, ite_false]
      · simp only [Disc.insCut, Body.insCut, List.cons_append, h0, h1, ha, ite_false]
  | _, _, _, _, _, _, i, .pad (a := a) p b h hbc, hp, h1, hidx =>
    have hb' : n - (a.front K).length ≤ (b.front K).length := by rw [frame_len] at h1; omega
    have hc' := cupFrame_hp p a b n h0 h1 hp
    unfold cupFrame at h1 ⊢
    rcases hc' with ⟨ha,hpa⟩ | ⟨hlt,hpb⟩
    · rcases h.step n X hpa hidx hX with ⟨m,hr,hs,he,hm⟩ | ⟨⟨ht,hi,hc,-⟩,hs,he⟩
      · refine .inl ⟨m,.localN h0 h1 (.disc ha hr),?_,he,hm⟩
        simp only [Disc.insertCup, Body.insertCup, h0, h1, ha, ite_true, ite_false]
        exact .pad _ _ hs hbc
      · refine sync_miss ?_ he (fun Q => ?_) (fun Q => ?_) (fun Q => ?_)
        · simp only [Disc.insertCup, Body.insertCup, Disc.insT, Body.insT, h0, h1, ha, ite_true, ite_false]
          exact .pad _ _ hs hbc
        · simp only [Disc.insT, Body.insT, List.cons_append, h0, h1, ha, ite_true, ite_false, ht]
        · simp only [Disc.insId, Body.insId, List.cons_append, h0, h1, ha, ite_true, ite_false, hi, Option.map_none]
        · simp only [Disc.insCut, Body.insCut, List.cons_append, h0, h1, ha, ite_true, ite_false, hc]
    · have ha := Nat.not_le.mpr hlt
      refine sync_miss ?_ ?_ (fun Q => ?_) (fun Q => ?_) (fun Q => ?_)
      · simp only [Disc.insertCup, Body.insertCup, Disc.insT, Body.insT, h0, h1, ha, hb', ite_false, ite_true]
        exact .pad _ _ h (hbc.insertCup hpb hb' hX)
      · exact h.seg.bound.trans hlt.le
      · simp only [Disc.insT, Body.insT, List.cons_append, h0, h1, ha, ite_false]
      · simp only [Disc.insId, Body.insId, List.cons_append, h0, h1, ha, ite_false]
      · simp only [Disc.insCut, Body.insCut, List.cons_append, h0, h1, ha, ite_false]
  | _, _, _, _, _, _, _, .right (b := b) (i := i) p a h, hp, h1, hidx =>
    have hb : n - (a.front K).length ≤ (b.front K).length := by rw [frame_len] at h1; omega
    have hc' := cupFrame_hp p a b n h0 h1 hp
    unfold cupFrame at h1 ⊢
    rcases hc' with ⟨ha,hpa⟩ | ⟨hlt,hpb⟩
    · omega
    · have ha := Nat.not_le.mpr hlt
      rcases h.step (n - (a.front K).length) X hpb (by omega) hX with ⟨m,hr,hs,he,hm⟩ | ⟨⟨ht,hi,hc,-⟩,hs,he⟩
      · refine .inl ⟨m,.localN h0 h1 (.discR ha (.disc hb hr)),?_,by omega,hm⟩
        simp only [Disc.insertCup, Body.insertCup, h0, h1, ha, hb, ite_true, ite_false]
        exact .right _ _ hs
      · refine sync_miss ?_ (by omega) (fun Q => ?_) (fun Q => ?_) (fun Q => ?_)
        · simp only [Disc.insertCup, Body.insertCup, Disc.insT, Body.insT, h0, h1, ha, hb, ite_true, ite_false]
          exact .right _ _ hs
        · simp only [Disc.insT, Body.insT, List.cons_append, h0, h1, ha, hb, ite_true, ite_false, ht]
        · simp only [Disc.insId, Body.insId, List.cons_append, h0, h1, ha, hb, ite_true, ite_false, hi, Option.map_none]
        · simp only [Disc.insCut, Body.insCut, List.cons_append, h0, h1, ha, hb, ite_true, ite_false, hc]
termination_by structural h


end SymPlGH.Paper.Section14Composite
