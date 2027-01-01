module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexReach
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergePay

/-!
# What the node of a written string reaches (Lemma 14.40)

The node of the string of a list of items written by `pushAll` reaches, in any program extending the written one,
only the nodes written for the string and what the nodes of the items reach (`pushAll_reach_back`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

theorem getD_of_ext' {ws s more : WordProgram} (h : ws = s ++ more) {i : ℕ} (hi : i < s.length) :
    ws.getD i .empty = s.getD i .empty := by
  rw [h, List.getD_append _ _ _ _ hi]

/-- **The node of a written string reaches only the nodes written for it and what the nodes of its items reach.** -/
theorem pushAll_reach_back {ws : WordProgram} (hB : Backward ws) :
    ∀ (l : List (ℕ × Bool)), (∀ x ∈ l, x.1 < ws.length) → ∀ {ws' : WordProgram},
      (∃ more, ws' = (pushAll ws l).2 ++ more) → ∀ P, (pushAll ws l).1 = some P → ∀ {q : ℕ}, ProgReach ws' P q →
      (ws.length ≤ q ∧ q < (pushAll ws l).2.length) ∨ ∃ x ∈ l, ProgReach ws' x.1 q
  | [], _, _, _, P, hP, _, _ => by simp [pushAll] at hP
  | x :: xs, hl, ws', ⟨more, hmore⟩, P, hP, q, hr => by
    have hxs : ∀ y ∈ xs, y.1 < ws.length := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    obtain ⟨⟨m, hm⟩, hB', hacc, -, -⟩ := pushAll_spec hB xs hxs
    have hx : x.1 < ws.length := hl x List.mem_cons_self
    set w₁ := (pushAll ws xs).2 with hw₁
    have hlen₁ : ws.length ≤ w₁.length := by rw [hm, List.length_append]; omega
    simp only [pushAll, Option.some.injEq] at hP hmore ⊢
    rw [← hw₁] at hP hmore ⊢
    obtain ⟨p, inv⟩ := x
    have hih : ∀ P', (pushAll ws xs).1 = some P' → ProgReach ws' P' q →
        (ws.length ≤ q ∧ q < w₁.length) ∨ ∃ y ∈ xs, ProgReach ws' y.1 q := by
      intro P' hP' hr'
      obtain ⟨m', hm'⟩ := pushNodeS_spec hB' (pushAll ws xs).1 inv (show p < w₁.length by simp at hx; omega)
        hacc |>.1
      exact pushAll_reach_back hB xs hxs ⟨m' ++ more, by rw [hmore, hm', List.append_assoc]⟩ P' hP' hr'
    have hgrow : ∀ {ext : List (WordNode ℕ ℕ)}, ∀ i < ext.length,
        (pushNodeS w₁ (pushAll ws xs).1 p inv).2 = w₁ ++ ext →
        ws'.getD (w₁.length + i) .empty = ext.getD i .empty := by
      intro ext i hi he
      rw [hmore, he, List.append_assoc, List.getD_append_right _ _ _ _ (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getD_append _ _ _ _ hi]
    cases hacc' : (pushAll ws xs).1 with
    | none =>
      cases inv with
      | false =>
        simp only [pushNodeS, hacc'] at hP hmore ⊢
        subst hP
        exact .inr ⟨(p, false), List.mem_cons_self, hr⟩
      | true =>
        simp only [pushNodeS, hacc'] at hP hmore ⊢
        subst hP
        by_cases hq : q = w₁.length
        · left; subst hq; exact ⟨hlen₁, by simp⟩
        · have hd : ws'.getD w₁.length .empty = .dual p := by
            have := hgrow (ext := [.dual p]) 0 (by simp) (by simp [pushNodeS, hacc'])
            simpa using this
          exact .inr ⟨(p, true), List.mem_cons_self, hr.dual_inv hd hq⟩
    | some P' =>
      cases inv with
      | false =>
        simp only [pushNodeS, hacc'] at hP hmore ⊢
        subst hP
        by_cases hq : q = w₁.length
        · left; subst hq; exact ⟨hlen₁, by simp⟩
        · have hc : ws'.getD w₁.length .empty = .cat p P' := by
            have := hgrow (ext := [.cat p P']) 0 (by simp) (by simp [pushNodeS, hacc'])
            simpa using this
          rcases hr.cat_inv hc hq with h | h
          · exact .inr ⟨(p, false), List.mem_cons_self, h⟩
          · rcases hih P' hacc' h with ⟨h1, h2⟩ | ⟨y, hy, h⟩
            · left; exact ⟨h1, by simp; omega⟩
            · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩
      | true =>
        simp only [pushNodeS, hacc'] at hP hmore ⊢
        subst hP
        by_cases hq : q = w₁.length + 1
        · left; subst hq; exact ⟨by omega, by simp⟩
        · have hc : ws'.getD (w₁.length + 1) .empty = .cat w₁.length P' := by
            have := hgrow (ext := [.dual p, .cat w₁.length P']) 1 (by simp) (by simp [pushNodeS, hacc'])
            simpa using this
          have hd : ws'.getD w₁.length .empty = .dual p := by
            have := hgrow (ext := [.dual p, .cat w₁.length P']) 0 (by simp) (by simp [pushNodeS, hacc'])
            simpa using this
          rcases hr.cat_inv hc hq with h | h
          · by_cases hq' : q = w₁.length
            · left; subst hq'; exact ⟨hlen₁, by simp⟩
            · exact .inr ⟨(p, true), List.mem_cons_self, h.dual_inv hd hq'⟩
          · rcases hih P' hacc' h with ⟨h1, h2⟩ | ⟨y, hy, h⟩
            · left; exact ⟨h1, by simp; omega⟩
            · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩

end SymPlGH.Paper.Section14Record
