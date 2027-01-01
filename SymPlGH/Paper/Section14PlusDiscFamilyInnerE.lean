module

public import SymPlGH.Paper.Section14PlusDiscFamilyInnerDef

/-!
# Projecting an insertion history and its entries to the strictly interior image

An insertion reaching either end of the image contributes to the surrounding
cups. Only a strict interior position cuts an entry of the image.
-/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} {K : Kinds W A} {F G : Disc W A} {P : List Step} {s : ℕ → ℕ}

private theorem innerFam (h : EndWrap K F G P s) : FamDiscAt G P F := by
  induction h with
  | refl => exact .self
  | left _ _ _ _ ih => exact .body (.discR (.disc ih))
  | right _ _ _ _ ih => exact .body (.disc ih)

private def InnerChange (K : Kinds W A) (G : Disc W A) (P : List Step)
    (F : Disc W A) (s : ℕ → ℕ) (n : ℕ) (X : List W) : Prop :=
  (∃ m, InsRoute K G n P F m ∧ F.Placeable K m ∧ m ≠ 0 ∧ m < (F.front K).length ∧
    EndWrap K (F.insertCup K m X) (G.insertCup K n X) P s ∧
    ∀ j < (F.front K).length, insShift n (2 * X.length) (s j) = s (insShift m (2 * X.length) j)) ∨
  (InsMiss K G n X P F ∧ ∃ s', EndWrap K F (G.insertCup K n X) (G.insT K n X P) s' ∧
    ∀ j < (F.front K).length, insShift n (2 * X.length) (s j) = s' j)

private theorem innerMiss {X : List W} {n : ℕ} {s' : ℕ → ℕ}
    (hs : EndWrap K F (G.insertCup K n X) (G.insT K n X P) s')
    (he : ∀ j < (F.front K).length, insShift n (2 * X.length) (s j) = s' j)
    (ht : ∀ Q, G.insT K n X (P ++ Q) = G.insT K n X P ++ Q)
    (hi : ∀ Q, G.insId K n X (P ++ Q) = none) (hc : ∀ Q, G.insCut K n X (P ++ Q) = none) :
    InnerChange K G P F s n X :=
  .inr ⟨⟨ht, hi, hc, innerFam hs⟩, s', hs, he⟩

private theorem innerShift {n u w j j' : ℕ} (hu : u ≤ n)
    (h : insShift (n-u) w j = j') : insShift n w (u+j) = u+j' := by
  unfold insShift at *
  split_ifs at * <;> omega

private theorem inner_len (K : Kinds W A) (p : List W) (a b : Disc W A) :
    ((Disc.local p none (.disc a (.disc b .nil))).front K).length = (a.front K).length + (b.front K).length := by
  simp [Disc.front, Body.front]

private theorem inner_hp (p : List W) (a b : Disc W A) (n : ℕ)
    (h0 : n ≠ 0) (h1 : ¬ ((Disc.local p none (.disc a (.disc b .nil))).front K).length ≤ n)
    (hp : (Disc.local p none (.disc a (.disc b .nil))).Placeable K n) :
    (n ≤ (a.front K).length ∧ a.Placeable K n) ∨
      ((a.front K).length < n ∧ b.Placeable K (n - (a.front K).length)) := by
  rw [Disc.Placeable] at hp
  have hp' := (hp.resolve_left h0).resolve_left h1
  rw [Body.Placeable, Body.Placeable] at hp'
  rw [inner_len] at h1
  rcases hp' with h | ⟨hlt, ⟨-, hp'⟩ | ⟨hlt', -⟩⟩
  · exact .inl h
  · exact .inr ⟨hlt, hp'⟩
  · omega

private theorem innerStep {G : Disc W A} {P : List Step} {s : ℕ → ℕ} (h : EndWrap K F G P s) (n : ℕ) (X : List W)
    (hp : G.Placeable K n) (hn : n ≤ (G.front K).length) (hX : ∀ w ∈ X, ¬ K.colour w) :
    InnerChange K G P F s n X := by
  by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (G.front K).length ≤ n)
  · refine .inr ⟨insMiss_ends (innerFam h) h01, ?_⟩
    rw [Disc.insT_ends G n X P h01, insertCup_ends G n X h01]
    by_cases h0 : n = 0
    · simp only [h0, ite_true, List.cons_append, List.nil_append]
      refine ⟨_, .left _ _ h (CupImg.bend X), ?_⟩
      intro j _
      simp [insShift, Disc.front, len_dualStr]; omega
    · simp only [h0, ite_false]
      refine ⟨_, .right _ _ h (CupImg.bend X), ?_⟩
      intro j hj
      have hb := h.s_lt j hj
      exact ite_eq_left (by omega)
  have h0 : n ≠ 0 := fun h => h01 (.inl h)
  have h1 : ¬ (G.front K).length ≤ n := fun h => h01 (.inr ⟨h0,h⟩)
  match G, P, s, h, hp, h1 with
  | _, _, _, .refl, hp, h1 => exact .inl ⟨n, .here, hp, h0, Nat.lt_of_not_ge h1, .refl, fun _ _ => rfl⟩
  | _, _, _, .right (F := a) (s := s) p b h hC, hp, h1 =>
    have hb' : n - (a.front K).length ≤ (b.front K).length := by rw [inner_len] at h1; omega
    have hc' := inner_hp p a b n h0 h1 hp
    rcases hc' with ⟨ha,hpa⟩ | ⟨hlt,hpb⟩
    · rcases innerStep h n X hpa ha hX with ⟨m,hr,hpm,hm0,hm1,hs,he⟩ | ⟨⟨ht,hi,hc,-⟩,s',hs,he⟩
      · refine .inl ⟨m,.localN h0 h1 (.disc ha hr),hpm,hm0,hm1,?_,he⟩
        simp only [Disc.insertCup, Body.insertCup, h0, h1, ha, ite_true, ite_false]
        exact .right _ _ hs hC
      · refine innerMiss (s' := s') ?_ he (fun Q => ?_) (fun Q => ?_) (fun Q => ?_)
        · simp only [Disc.insertCup, Body.insertCup, Disc.insT, Body.insT, h0, h1, ha, ite_true, ite_false]
          exact .right _ _ hs hC
        · simp only [Disc.insT, Body.insT, List.cons_append, h0, h1, ha, ite_true, ite_false, ht]
        · simp only [Disc.insId, Body.insId, List.cons_append, h0, h1, ha, ite_true, ite_false, hi, Option.map_none]
        · simp only [Disc.insCut, Body.insCut, List.cons_append, h0, h1, ha, ite_true, ite_false, hc]
    · have ha := Nat.not_le.mpr hlt
      refine innerMiss (s' := s) ?_ ?_ (fun Q => ?_) (fun Q => ?_) (fun Q => ?_)
      · simp only [Disc.insertCup, Body.insertCup, Disc.insT, Body.insT, h0, h1, ha, hb', ite_false, ite_true]
        exact .right _ _ h (hC.insertCup hpb hb' hX)
      · intro j hj; have ht := h.s_lt j hj; exact ite_eq_left (by omega)
      · simp only [Disc.insT, Body.insT, List.cons_append, h0, h1, ha, ite_false]
      · simp only [Disc.insId, Body.insId, List.cons_append, h0, h1, ha, ite_false]
      · simp only [Disc.insCut, Body.insCut, List.cons_append, h0, h1, ha, ite_false]
  | _, _, _, .left (F := b) (s := s) p a h hC, hp, h1 =>
    have hb : n - (a.front K).length ≤ (b.front K).length := by rw [inner_len] at h1; omega
    have hc' := inner_hp p a b n h0 h1 hp
    rcases hc' with ⟨ha,hpa⟩ | ⟨hlt,hpb⟩
    · refine innerMiss (s' := fun j => ((a.insertCup K n X).front K).length + s j) ?_ ?_
        (fun Q => ?_) (fun Q => ?_) (fun Q => ?_)
      · simp only [Disc.insertCup, Body.insertCup, Disc.insT, Body.insT, h0, h1, ha, ite_true, ite_false]
        exact .left _ _ h (hC.insertCup hpa ha hX)
      · intro j _
        rw [len_front_insertCup a n X hpa ha]
        unfold insShift; split <;> omega
      · simp only [Disc.insT, Body.insT, List.cons_append, h0, h1, ha, ite_true, ite_false]
      · simp only [Disc.insId, Body.insId, List.cons_append, h0, h1, ha, ite_true, ite_false]
      · simp only [Disc.insCut, Body.insCut, List.cons_append, h0, h1, ha, ite_true, ite_false]
    · have ha := Nat.not_le.mpr hlt
      rcases innerStep h _ X hpb hb hX with ⟨m,hr,hpm,hm0,hm1,hs,he⟩ | ⟨⟨ht,hi,hc,-⟩,s',hs,he⟩
      · refine .inl ⟨m,.localN h0 h1 (.discR ha (.disc hb hr)),hpm,hm0,hm1,?_,
          fun j hj => innerShift hlt.le (he j hj)⟩
        simp only [Disc.insertCup, Body.insertCup, h0, h1, ha, hb, ite_true, ite_false]
        exact .left _ _ hs hC
      · refine innerMiss (s' := fun j => (a.front K).length + s' j) ?_
          (fun j hj => innerShift hlt.le (he j hj)) (fun Q => ?_) (fun Q => ?_) (fun Q => ?_)
        · simp only [Disc.insertCup, Body.insertCup, Disc.insT, Body.insT, h0, h1, ha, hb, ite_true, ite_false]
          exact .left _ _ hs hC
        · simp only [Disc.insT, Body.insT, List.cons_append, h0, h1, ha, hb, ite_true, ite_false, ht]
        · simp only [Disc.insId, Body.insId, List.cons_append, h0, h1, ha, hb, ite_true, ite_false, hi, Option.map_none]
        · simp only [Disc.insCut, Body.insCut, List.cons_append, h0, h1, ha, hb, ite_true, ite_false, hc]
termination_by structural h

variable {π : Type} {isDisc : π → Bool}
    {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}

/-- Remove the surrounding cups from a history while keeping its entries and its map of positions. -/
theorem DiscInsE.inner {d : Disc W A} {E : List (List Step × List W × (List Step × ℕ × π))} :
    ∀ {F : Disc W A} {EF : List (List Step × List W × (List Step × ℕ × π))} {σ : ℕ → ℕ},
      DiscInsE K isDisc splitAt cutAt d E F EF σ →
      ∃ G EG Wp s τ, EndWrap K G F Wp s ∧ DiscInnerE K isDisc splitAt cutAt d E G EG τ ∧
        (∀ j < (d.front K).length, σ j = s (τ j)) ∧ ∀ e ∈ EG, UnderE Wp e EF
  | _, _, _, .refl _ _ =>
      ⟨d, E, [], id, id, .refl, .refl _ _, fun _ _ => rfl, fun _ he => underE_of_mem he⟩
  | _, _, _, .cup (F := F') n X k hprev hp hn hX => by
      obtain ⟨F, Ea, p, s, τ, hw, hhist, heq, hunder⟩ := DiscInsE.inner hprev
      rcases innerStep hw n X hp hn hX with ⟨m, hr, hpm, hm0, hm1, hs, hmv⟩ | ⟨hm, s', hs, hmv⟩
      · refine ⟨_, _, p, s, _, hs, .cup m X k hhist hpm hm0 hm1 hX, ?_, ?_⟩
        · intro j hj
          rw [Function.comp_apply, heq j hj]
          exact hmv _ (hhist.toE.toAt.slot hj).1
        intro e he
        simp only [insEL, List.mem_cons, List.mem_flatMap] at he
        rcases he with rfl | ⟨e1, he1, he⟩
        · refine ⟨(F'.insNew K n X, X, k), List.mem_cons_self, ?_, rfl, rfl⟩
          simp [hr.insNew X]
        · obtain ⟨e0, he0, h1, h2, h3⟩ := hunder e1 he1
          have hE : insEnt K isDisc splitAt cutAt F' n X e0 =
              prefG p (insEnt K isDisc splitAt cutAt F m X e1) := by
            rw [← insEnt_normE, normE_of_underE h1 h2 h3, insEnt_route hr X, insEnt_normE]
          refine ⟨(p ++ e.1, e.2), ?_, by simp, rfl, rfl⟩
          simp only [insEL, List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨e0, he0, by rw [hE]; exact List.mem_map.mpr ⟨e, he, rfl⟩⟩
      · refine ⟨F, Ea, _, s', τ, hs, hhist, ?_, ?_⟩
        · intro j hj
          rw [Function.comp_apply, heq j hj]
          exact hmv _ (hhist.toE.toAt.slot hj).1
        intro e he
        obtain ⟨e0, he0, h1, h2, h3⟩ := hunder e he
        have hE : insEnt K isDisc splitAt cutAt F' n X e0 =
            [(Disc.insT K F' n X p ++ (e.1 ++ e.2.2.1), e.2.1, ([], e.2.2.2))] := by
          rw [← insEnt_normE, normE_of_underE h1 h2 h3]
          simpa [normE] using insEnt_miss (isDisc := isDisc) (splitAt := splitAt) (cutAt := cutAt) hm (normE e)
        refine ⟨(Disc.insT K F' n X p ++ (e.1 ++ e.2.2.1), e.2.1, ([], e.2.2.2)), ?_, by simp, rfl, rfl⟩
        simp only [insEL, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨e0, he0, by rw [hE]; exact List.mem_singleton_self _⟩


end SymPlGH.Paper.Section14Composite
