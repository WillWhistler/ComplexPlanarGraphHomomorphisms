module

public import SymPlGH.Paper.Section14PlusDiscFamilySurf

/-! # Tracking one visible target through a placement, including either end -/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} {K : Kinds W A}

private theorem cupFrame_len (K : Kinds W A) (p : List W) (a b : Disc W A) :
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
  rw [cupFrame_len] at h1
  rcases hp' with h | ⟨hlt, ⟨-, hp'⟩ | ⟨hlt', -⟩⟩
  · exact .inl h
  · exact .inr ⟨hlt, hp'⟩
  · omega

theorem SurfAt.insert {d : Disc W A} {P : List Step} {j k : ℕ}
    (h : SurfAt K d P j k) (n : ℕ) (X : List W) (hp : d.Placeable K n) (hn : n ≤ (d.front K).length) :
    match d.insCut K n X P with
    | some m => SurfAt K (d.insertCup K n X) P (insShift m (2 * X.length) j) (insShift n (2 * X.length) k)
    | none => SurfAt K (d.insertCup K n X) (d.insT K n X P) j (insShift n (2 * X.length) k) := by
  by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (d.front K).length ≤ n)
  · rw [Disc.insCut_ends d n X P h01, Disc.insT_ends d n X P h01, insertCup_ends d n X h01]
    by_cases h0 : n = 0
    · have hb : ((Disc.bend (A := A) X).front K).length + k = insShift n (2 * X.length) k := by
        simp [Disc.front, len_dualStr, insShift, h0]; omega
      rw [← hb]
      simp only [h0, ite_true, List.cons_append, List.nil_append]
      exact .right _ _ h
    · have hk := h.bound
      have ht : k < n := by omega
      simp only [h0, ite_false, insShift, ht, ite_true]
      exact .left _ _ h
  have h0 : n ≠ 0 := fun h => h01 (.inl h)
  have h1 : ¬ (d.front K).length ≤ n := fun h => h01 (.inr ⟨h0, h⟩)
  match d, P, j, k, h, h1, hp, hn with
  | d, _, j, _, .root _ _ hj, h1, hp, hn =>
    have he : d.insCut K n X [] = some n := by cases d <;> simp [Disc.insCut, h0, h1]
    rw [he]
    refine .root _ _ ?_
    rw [len_front_insertCup d n X hp hn]
    unfold insShift; split <;> omega
  | _, _, _, k, .left (a := a) (P := pth) p b h, h1, hp, _ =>
    have hb := h.bound
    have hc := cupFrame_hp p a b n h0 h1 hp
    unfold cupFrame at h1 ⊢
    rcases hc with ⟨hle, hpa⟩ | ⟨hlt, hpb⟩
    · simp only [Disc.insCut, Disc.insT, Disc.insertCup, h0, h1, ite_false, Body.insCut, Body.insT, Body.insertCup,
        hle, ite_true]
      have ih := h.insert n X hpa hle
      cases he : a.insCut K n X pth <;> rw [he] at ih <;> exact .left _ _ ih
    · have hle := Nat.not_le.mpr hlt
      have hb' : n - (a.front K).length ≤ (b.front K).length := by
        have hq := cupFrame_len K p a b
        unfold cupFrame at hq; omega
      have hk : k < n := by omega
      simp only [Disc.insCut, Disc.insT, Disc.insertCup, h0, h1, ite_false, Body.insCut, Body.insT, Body.insertCup,
        hle, hb', ite_true, insShift, hk]
      exact .left _ _ h
  | _, _, _, _, .right (b := b) (P := pth) (k := r) p a h, h1, hp, _ =>
    have hc := cupFrame_hp p a b n h0 h1 hp
    have hb' : n - (a.front K).length ≤ (b.front K).length := by
      rw [cupFrame_len] at h1; omega
    unfold cupFrame at h1 ⊢
    rcases hc with ⟨hle, hpa⟩ | ⟨hlt, hpb⟩
    · have hk : insShift n (2 * X.length) ((a.front K).length + r) =
          ((a.insertCup K n X).front K).length + r := by
        rw [len_front_insertCup a n X hpa hle]
        unfold insShift; split <;> omega
      simp only [Disc.insCut, Disc.insT, Disc.insertCup, h0, h1, ite_false, Body.insCut, Body.insT, Body.insertCup,
        hle, ite_true, hk]
      exact .right _ _ h
    · have hle := Nat.not_le.mpr hlt
      have hk : insShift n (2 * X.length) ((a.front K).length + r) =
          (a.front K).length + insShift (n - (a.front K).length) (2 * X.length) r := by
        unfold insShift; split_ifs <;> omega
      simp only [Disc.insCut, Disc.insT, Disc.insertCup, h0, h1, ite_false, Body.insCut, Body.insT, Body.insertCup,
        hle, hb', ite_true, hk]
      have ih := h.insert _ X hpb hb'
      cases he : b.insCut K (n - (a.front K).length) X pth <;> rw [he] at ih <;> exact .right _ _ ih
termination_by structural h


end SymPlGH.Paper.Section14Composite
