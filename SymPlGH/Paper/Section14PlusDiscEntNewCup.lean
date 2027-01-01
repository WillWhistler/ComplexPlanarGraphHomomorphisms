module

public import SymPlGH.Paper.Section14PlusDiscEntLift
public import SymPlGH.Paper.Section14PlusDiscTextGeometry

/-!
# The right lift of a cup just placed in the front of a disc (Section 14.10, Lemma 14.47)

A cup placed at the position `n` of the front of a disc stands at `Disc.insNew`. Its right lift, the disc read at the
right lift `l`, is `l` moved by the output permutation of the letters of the front after the position `n`
(`Disc.insNew_tLift`), as soon as the output permutation of the term of a valid disc (or construction) is that of its
front, the identities carry the permutations of their strings, and a string followed by its dual string has the
permutation `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record

variable {W A : Type} {K : Kinds W A} {H : Type} [Group H] {out : Term W A → H} {F : List W → H}
  {okT : Term W A → Prop}

theorem Disc.insNew_ends (d : Disc W A) (n : ℕ) (X : List W)
    (h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)) :
    Disc.insNew K d n X = if n = 0 then [Step.tens_l] else [Step.tens_r, Step.tens_l] := by
  rcases h01 with h0 | ⟨h0, h1⟩
  · cases d <;> simp [Disc.insNew, h0]
  · cases d <;> simp only [Disc.insNew, h0, h1, ite_false, ite_true]

theorem permLift_permLift (a b l : H) : permLift a (permLift b l) = permLift (b * a) l := by
  simp [permLift, mul_inv_rev, mul_assoc]

variable (hmul : ∀ f g, out (.tensor f g) = out g * out f) (hidF : ∀ w, out (.ident w) = F w)
  (hF : ∀ u v, F (u ++ v) = F v * F u) (hF0 : F [] = 1) (hYY : ∀ Y, F (Y ++ dualStr K Y) = 1)
  (hokC : ∀ f g, okT (.comp f g) → okT f ∧ okT g) (hokT : ∀ f g, okT (.tensor f g) → okT f ∧ okT g)
  (hD : ∀ d : Disc W A, d.Valid K → okT (d.term K) → out (d.term K) = F (d.front K))
  (hB : ∀ b : Body W A, b.Valid K → okT (b.term K) → out (b.term K) = F (b.front K))
include hmul hidF hF hF0 hYY hokC hokT hD hB

mutual
/-- **The right lift of a cup just placed** in the front of a disc. -/
theorem Disc.insNew_tLift : ∀ (d : Disc W A) (n : ℕ) (X : List W) (l : H), d.Valid K → okT (d.term K) →
    d.Placeable K n → n ≤ (d.front K).length →
    tLift out ((d.insertCup K n X).term K) (Disc.insNew K d n X) l = permLift (F ((d.front K).drop n)) l
  | d, n, X, l, hv, hok, hp, hn => by
      by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)
      · rw [insertCup_ends d n X h01, Disc.insNew_ends d n X h01]
        by_cases h0 : n = 0
        · subst h0
          simp [Disc.term, Body.term, tLift, hmul, hidF, hF0, hD d hv hok]
        · have hdr : (d.front K).drop n = [] := List.drop_eq_nil_of_le (h01.resolve_left h0).2
          simp [h0, Disc.term, Body.term, tLift, hidF, hF0, hdr, permLift]
      have h0 : ¬ n = 0 := fun h => h01 (Or.inl h)
      have h1 : ¬ (Disc.front K d).length ≤ n := fun h => h01 (Or.inr ⟨h0, h⟩)
      match d, hv, hok, hp, hn, h1 with
      | .local p none b, hv, hok, hp, hn, h1 =>
          have hpb : b.Placeable K n := by
            rcases hp with hp | hp | hp
            · exact absurd hp h0
            · exact absurd hp h1
            · exact hp
          simp only [Disc.insertCup, Disc.insNew, h0, h1, ite_false, Disc.term]
          simp only [Disc.front] at hn ⊢
          exact Body.insNew_tLift b n X l hv.1 hok hpb hn
      | .local p (some lm) b, hv, hok, hp, hn, h1 =>
          have hpb : b.Placeable K n := by
            rcases hp with hp | hp | hp
            · exact absurd hp h0
            · exact absurd hp h1
            · exact hp
          simp only [Disc.insertCup, Disc.insNew, h0, h1, ite_false, Disc.term, tLift]
          simp only [Disc.front] at hn ⊢
          exact Body.insNew_tLift b n X l hv.1 (hokC _ _ hok).2 hpb hn
      | .wrap p Y chi d, hv, hok, hp, hn, h1 =>
          obtain ⟨hY, hY', hpd⟩ : Y.length ≤ n ∧ n ≤ Y.length + (d.front K).length ∧
              d.Placeable K (n - Y.length) := by
            rcases hp with hp | hp | hp
            · exact absurd hp h0
            · exact absurd hp h1
            · exact hp
          have hokd : okT (d.term K) :=
            (hokT _ _ (hokT _ _ (hokC _ _ (hokC _ _ hok).2).2).2).1
          simp only [Disc.insertCup, Disc.insNew, h0, h1, ite_false, Disc.term, List.cons_append,
            List.nil_append, tLift]
          rw [Disc.insNew_tLift d (n - Y.length) X _ hv.1 hokd hpd (by omega), permLift_permLift, hidF, ← hF]
          have e : ((Disc.wrap p Y chi d).front K).drop n = (d.front K).drop (n - Y.length) ++ dualStr K Y := by
            simp only [Disc.front]
            rw [List.drop_append, List.drop_eq_nil_of_le hY, List.nil_append,
              List.drop_append, show n - Y.length - (d.front K).length = 0 by omega, List.drop_zero]
          rw [e]
      | .bend Y, hv, hok, hp, hn, h1 =>
          have hY : n = Y.length := by
            rcases hp with hp | hp | hp
            · exact absurd hp h0
            · exact absurd hp h1
            · exact hp
          simp only [Disc.insertCup, Disc.insNew, h0, h1, ite_false, Disc.term, tLift]
          rw [hidF]
          simp only [Disc.front]
          rw [hY, List.drop_left]
      | .pairing d L Y R pp, hv, hok, hp, hn, h1 =>
          obtain ⟨hvd, hfr, -⟩ := hv
          have hokd : okT (d.term K) := (hokC _ _ hok).1
          have hlen : (d.front K).length = L.length + 2 * Y.length + R.length := by
            rw [hfr]; simp [len_dualStr]; omega
          have hnl : n < L.length + R.length := by simpa [Disc.front] using (Nat.lt_of_not_le h1)
          by_cases h2 : n ≤ L.length
          · have hpd : d.Placeable K n := by
              rcases hp with hp | hp | hp | hp
              · exact absurd hp h0
              · exact absurd hp h1
              · exact hp.2
              · omega
            simp only [Disc.insertCup, Disc.insNew, h0, h1, h2, ite_false, ite_true, Disc.term, tLift]
            rw [Disc.insNew_tLift d n X _ hvd hokd hpd (by omega), hfr]
            have e1 : (L ++ Y ++ dualStr K Y ++ R).drop n = L.drop n ++ ((Y ++ dualStr K Y) ++ R) := by
              rw [List.append_assoc, List.append_assoc, List.drop_append_of_le_length h2, List.append_assoc]
            simp only [Disc.front]
            rw [e1, List.drop_append_of_le_length h2, hF (List.drop n L) ((Y ++ dualStr K Y) ++ R), hF (Y ++ dualStr K Y) R,
              hYY, mul_one, hF (List.drop n L) R]
          · have hpd : d.Placeable K (n + 2 * Y.length) := by
              rcases hp with hp | hp | hp | hp
              · exact absurd hp h0
              · exact absurd hp h1
              · exact absurd hp.1 h2
              · exact hp.2
            simp only [Disc.insertCup, Disc.insNew, h0, h1, h2, ite_false, Disc.term, tLift]
            rw [Disc.insNew_tLift d (n + 2 * Y.length) X _ hvd hokd hpd (by omega), hfr]
            have e1 : (L ++ Y ++ dualStr K Y ++ R).drop (n + 2 * Y.length) = R.drop (n - L.length) := by
              rw [show L ++ Y ++ dualStr K Y ++ R = (L ++ Y ++ dualStr K Y) ++ R by simp,
                List.drop_append, List.drop_eq_nil_of_le (by simp [len_dualStr]; omega),
                List.nil_append]
              congr 1
              simp [len_dualStr]; omega
            have e2 : (L ++ R).drop n = R.drop (n - L.length) := by
              rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
            simp only [Disc.front]
            rw [e1, e2]
      | .bendFront q d Y, hv, hok, hp, hn, h1 =>
          obtain ⟨hnd, hpd⟩ : n ≤ (d.front K).length ∧ d.Placeable K n := by
            rcases hp with hp | hp | hp
            · exact absurd hp h0
            · exact absurd hp h1
            · exact hp
          have hokd : okT (d.term K) := (hokT _ _ (hokC _ _ hok).2).1
          simp only [Disc.insertCup, Disc.insNew, h0, h1, ite_false, Disc.term, tLift]
          rw [Disc.insNew_tLift d n X _ hv.1 hokd hpd hnd, permLift_permLift, hidF, ← hF]
          simp only [Disc.front]
          rw [List.drop_append_of_le_length hnd]

/-- The construction (C1) version of `Disc.insNew_tLift`. -/
theorem Body.insNew_tLift : ∀ (b : Body W A) (n : ℕ) (X : List W) (l : H), b.Valid K → okT (b.term K) →
    b.Placeable K n → n ≤ (b.front K).length →
    tLift out ((b.insertCup K n X).term K) (Body.insNew K b n X) l = permLift (F ((b.front K).drop n)) l
  | .nil, n, X, l, _, _, _, _ => by
      simp [Body.insertCup, Body.insNew, Body.term, Disc.term, tLift, hidF, hF0, Body.front, permLift]
  | .disc d r, n, X, l, hv, hok, hp, hn => by
      have hokd := (hokT _ _ hok).1
      have hokr := (hokT _ _ hok).2
      by_cases h : n ≤ (d.front K).length
      · have hpd : d.Placeable K n := by
          rcases hp with hp | hp
          · exact hp.2
          · omega
        simp only [Body.insertCup, Body.insNew, h, ite_true, Body.term, tLift]
        rw [Disc.insNew_tLift d n X _ hv.1 hokd hpd h, permLift_permLift, hB r hv.2 hokr, ← hF]
        simp only [Body.front]
        rw [List.drop_append_of_le_length h]
      · have hpr : r.Placeable K (n - (d.front K).length) := by
          rcases hp with hp | hp
          · exact absurd hp.1 h
          · exact hp.2
        simp only [Body.insertCup, Body.insNew, h, ite_false, Body.term, tLift]
        simp only [Body.front, List.length_append] at hn
        rw [Body.insNew_tLift r _ X l hv.2 hokr hpr (by omega)]
        have hdn : (d.front K).drop n = [] := List.drop_eq_nil_of_le (by omega)
        simp only [Body.front]
        rw [List.drop_append, hdn, List.nil_append]
  | .leg w r, n, X, l, hv, hok, hp, hn => by
      have hokr := (hokT _ _ hok).2
      by_cases hc : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · have hnw : n ≤ w.length := by omega
        simp only [Body.insertCup, Body.insNew, hc, ite_true, Body.term, Disc.term, tLift]
        rw [hmul, hidF, hB r hv hokr, ← hF]
        simp only [Body.front]
        rw [List.drop_append_of_le_length hnw]
      · have hpr : r.Placeable K (n - w.length) := by
          rcases hp with hp | hp | hp
          · exact absurd (Or.inl hp) hc
          · exact absurd (Or.inr hp) hc
          · exact hp.2
        simp only [Body.insertCup, Body.insNew, hc, ite_false, Body.term, tLift]
        simp only [Body.front, List.length_append] at hn
        have hwn : w.length ≤ n := by
          by_contra hh; exact hc (Or.inl (by omega))
        rw [Body.insNew_tLift r _ X l hv hokr hpr (by omega)]
        simp only [Body.front]
        rw [List.drop_append, List.drop_eq_nil_of_le hwn, List.nil_append]
end

end SymPlGH.Paper.Section14Composite
