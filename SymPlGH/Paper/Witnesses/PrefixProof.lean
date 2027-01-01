module

public import SymPlGH.Paper.Witnesses.Prefix

/-!
# Proof of the prefix lemma, pairing form

Three facts about one subtree, by induction on the depth below its node `u`:
descending from a rank of `u` reaches a witness that ascends back to that rank;
a witness that ascends to a rank of `u` is reached by descending from it; and a
witness whose ascent cancels below `u` has a partner, of the opposite sign,
whose ascent cancels against the witness itself.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

variable {f : List Bool → ℤ}

theorem childOf_append (u : List Bool) (b : Bool) :
    childOf (f (u ++ [false])) (f (u ++ [true])) b = f (u ++ [b]) := by
  cases b <;> rfl

theorem SameSign.trans {x y z : ℤ} (h₁ : SameSign x y) (h₂ : SameSign y z) : SameSign x z :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem SameSign.refl (x : ℤ) : SameSign x x := ⟨Iff.rfl, Iff.rfl⟩

/-- Descending from a rank of `u` gives a witness below `u` of the sign of
`f u` which ascends back to that rank. -/
theorem descend_spec {L : ℕ} (hf : Additive f L) :
    ∀ (n : ℕ) (u : List Bool) (k : ℕ), u.length + n = L → k < (f u).natAbs →
      ∃ s, descend f u n k = (u ++ s, (descend f u n k).2) ∧ s.length = n ∧
        (descend f u n k).2 < (f (u ++ s)).natAbs ∧
        climb f u s (descend f u n k).2 = .root k ∧ SameSign (f (u ++ s)) (f u) := by
  intro n
  induction n with
  | zero =>
      intro u k _ hk
      exact ⟨[], by simp [descend], rfl, by simpa [descend] using hk, by simp [descend, climb],
        by simpa using SameSign.refl _⟩
  | succ n ih =>
      intro u k hl hk
      have hadd := hf u (by omega)
      have hk' : k < (f (u ++ [false]) + f (u ++ [true])).natAbs := by rwa [← hadd]
      obtain ⟨h1, h2⟩ := down_spec hk'
      set d := down (f (u ++ [false])) (f (u ++ [true])) k with hd
      rw [childOf_append] at h1
      obtain ⟨hlt, hdown, hpos, hneg⟩ := step_up (by rw [childOf_append]; exact h1) h2
      rw [childOf_append] at hpos hneg
      obtain ⟨s, hs, hlen, hr, hc, hsg⟩ := ih (u ++ [d.1]) d.2 (by simp; omega) h1
      refine ⟨d.1 :: s, ?_, by simp [hlen], ?_, ?_, ?_⟩
      · simp only [descend, ← hd]
        rw [hs]; simp
      · simp only [descend, ← hd]; simpa using hr
      · simp only [descend, ← hd]
        simp only [climb, hc, h2]
      · have e : u ++ d.1 :: s = u ++ [d.1] ++ s := by simp
        rw [e]
        rw [← hadd] at hpos hneg
        exact hsg.trans ⟨hpos, hneg⟩

/-- A witness that ascends to the rank `k` of `u` has the sign of `f u` and is
reached by descending from `k`. -/
theorem climb_root {L : ℕ} (hf : Additive f L) :
    ∀ (s u : List Bool) (r k : ℕ), u.length + s.length = L → r < (f (u ++ s)).natAbs →
      climb f u s r = .root k →
      k < (f u).natAbs ∧ descend f u s.length k = (u ++ s, r) ∧ SameSign (f (u ++ s)) (f u) := by
  intro s
  induction s with
  | nil =>
      intro u r k _ hr h
      simp only [climb, ClimbResult.root.injEq] at h
      subst h
      exact ⟨by simpa using hr, by simp [descend], by simpa using SameSign.refl _⟩
  | cons b s ih =>
      intro u r k hl hr h
      have hadd := hf u (by simp at hl; omega)
      have e : u ++ b :: s = u ++ [b] ++ s := by simp
      cases hc : climb f (u ++ [b]) s r with
      | partner p r' => simp only [climb, hc, reduceCtorEq] at h
      | root k1 =>
          obtain ⟨hk1, hd1, hs1⟩ := ih (u ++ [b]) r k1 (by simp at hl ⊢; omega)
              (by rw [← e]; exact hr) hc
          cases hs : step (f (u ++ [false])) (f (u ++ [true])) b k1 with
          | pair j => simp only [climb, hc, hs, reduceCtorEq] at h
          | up k' =>
              simp only [climb, hc, hs, ClimbResult.root.injEq] at h
              subst h
              obtain ⟨hlt, hdown, hpos, hneg⟩ := step_up (by rw [childOf_append]; exact hk1) hs
              rw [childOf_append, ← hadd] at hpos hneg
              refine ⟨by rw [hadd]; exact hlt, ?_, ?_⟩
              · simp only [List.length_cons, descend, hdown]
                rw [hd1, e]
              · rw [e]; exact hs1.trans ⟨hpos, hneg⟩

/-- A witness whose ascent cancels below `u` has a partner below `u`, of the
opposite sign, whose ascent cancels against the witness. -/
theorem climb_partner {L : ℕ} (hf : Additive f L) :
    ∀ (s u : List Bool) (r : ℕ) (p : List Bool) (r' : ℕ), u.length + s.length = L →
      r < (f (u ++ s)).natAbs → climb f u s r = .partner p r' →
      ∃ t, p = u ++ t ∧ t.length = s.length ∧ r' < (f p).natAbs ∧
        climb f u t r' = .partner (u ++ s) r ∧ (0 < f (u ++ s) ↔ f p < 0) := by
  intro s
  induction s with
  | nil =>
      intro u r p r' _ _ h
      simp only [climb, reduceCtorEq] at h
  | cons b s ih =>
      intro u r p r' hl hr h
      have e : u ++ b :: s = u ++ [b] ++ s := by simp
      have hl' : (u ++ [b]).length + s.length = L := by simp at hl ⊢; omega
      have hr' : r < (f (u ++ [b] ++ s)).natAbs := by rw [← e]; exact hr
      cases hc : climb f (u ++ [b]) s r with
      | partner p₀ r₀ =>
          simp only [climb, hc, ClimbResult.partner.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨t, rfl, ht, hr₀, hct, hsg⟩ := ih (u ++ [b]) r p₀ r₀ hl' hr' hc
          refine ⟨b :: t, by simp, by simp [ht], hr₀, ?_, by rw [e]; exact hsg⟩
          simp only [climb, hct, e]
      | root k1 =>
          obtain ⟨hk1, hd1, hs1⟩ := climb_root hf s (u ++ [b]) r k1 hl' hr' hc
          cases hs : step (f (u ++ [false])) (f (u ++ [true])) b k1 with
          | up k' => simp only [climb, hc, hs, reduceCtorEq] at h
          | pair j =>
              simp only [climb, hc, hs, ClimbResult.partner.injEq] at h
              obtain ⟨hp, hr'⟩ := h
              obtain ⟨rfl, hj, hsj, hopp⟩ := step_pair (by rw [childOf_append]; exact hk1) hs
              rw [childOf_append, childOf_append] at hopp
              rw [childOf_append] at hj
              obtain ⟨t, hdt, ht, hrt, hct, hst⟩ :=
                descend_spec hf s.length (u ++ [!b]) j (by simp at hl ⊢; omega) hj
              rw [hdt] at hp
              simp only at hp
              subst hp
              refine ⟨(!b) :: t, by simp, by simp [ht], ?_, ?_, ?_⟩
              · rw [← hr']; simpa using hrt
              · rw [← hr']
                have hsj' : step (f (u ++ [false])) (f (u ++ [true])) (!b) j = .pair j := hsj
                simp only [climb, hct, hsj', Bool.not_not, ht, hd1, e]
              · rw [e]
                have h1 := hs1.1
                have h2 := hst.2
                simp only [List.append_assoc, List.singleton_append] at h1 h2 ⊢
                rw [h1, hopp, ← h2]

/-- **The prefix lemma, pairing form** (Section 48). -/
theorem prefix_pairing : PrefixPairing := by
  intro f L hf
  constructor
  · rintro ⟨p, r⟩ ⟨hp, hr⟩
    simp only at hp hr
    cases hc : climb f [] p r with
    | root k =>
        obtain ⟨hk, hd, hsg⟩ := climb_root hf p [] r k (by simp [hp]) (by simpa using hr) hc
        have hpw : partnerOf f (p, r) = (p, r) := by simp only [partnerOf, hc]
        have hrk : rankOf f (p, r) = k := by simp only [rankOf, hc]
        refine ⟨by rw [hpw]; exact ⟨hp, hr⟩, by rw [hpw, hpw], fun h => absurd hpw h, fun _ => ?_⟩
        refine ⟨by simpa using hsg, by rw [hrk]; exact hk, ?_⟩
        rw [hrk, unrankOf, ← hp, hd]
        simp
    | partner p' r' =>
        obtain ⟨t, ht, htl, hr', hct, hopp⟩ :=
          climb_partner hf p [] r p' r' (by simp [hp]) (by simpa using hr) hc
        simp only [List.nil_append] at ht hct hopp
        subst ht
        have hpw : partnerOf f (p, r) = (p', r') := by simp only [partnerOf, hc]
        have hpw' : partnerOf f (p', r') = (p, r) := by simp only [partnerOf, hct]
        have hne : f p ≠ 0 := by intro h0; rw [h0] at hr; simp at hr
        refine ⟨by rw [hpw]; exact ⟨by rw [htl, hp], hr'⟩, by rw [hpw, hpw'],
          fun _ => by rw [hpw]; exact hopp, fun h => ?_⟩
        rw [hpw] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exfalso
        have := hopp
        omega
  · intro k hk
    obtain ⟨s, hs, hsl, hr, hc, -⟩ := descend_spec hf L [] k (by simp) hk
    simp only [List.nil_append] at hs hr hc
    have hu : unrankOf f L k = (s, (descend f [] L k).2) := hs
    rw [hu]
    refine ⟨⟨hsl, hr⟩, by simp only [partnerOf, hc], by simp only [rankOf, hc]⟩

end SymPlGH.Paper.Witnesses

