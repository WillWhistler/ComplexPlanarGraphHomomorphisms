module

public import SymPlGH.Evaluation.Odd.Record.TokenSitesVisits
public import SymPlGH.Even.Direct.Route.RouteCutIslands

/-!
# The tokens of the tables outside the island cores have a site

Lemmas 14.36 and 14.37, with the postfix tokens of the compressed expression of Lemma 14.34.

The token of a table `(2, l, a, b)` is a token of an expression only as the token of a table occurring in it
(`tableTok_occurs`). The sites of the tokens are nothing only inside the leaves, the island cores and the occurrences
read at their outputs (`tokenSitesOf`); so when no table of the label `trL` occurs inside an island core or an
occurrence read at its output, every token of a table of the label `trL` has a site (`tokenSite_of_tableTok`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr COccurs)

variable {n : ℕ} {S : CouponSignature n}

/-- The default token of a position past the tokens. -/
abbrev dfltTok : SymPlGH.Record.Direct.CToken := (10, 0, (0, false), (0, false))

/-- **A token past the last of a binary node is not the token of a table.** -/
theorem getD_append_singleton_ne_table {A : List SymPlGH.Record.Direct.CToken} {k : ℕ} (hk : k ≠ 2) {t : ℕ}
    (h₁ : A.length ≤ t) {l : ℕ} {a b : ℕ × Bool} (h : (A ++ [(k, 0, (0, false), (0, false))]).getD t dfltTok =
      (2, l, a, b)) : False := by
  rw [List.getD_append_right _ _ _ _ h₁] at h
  rcases Nat.eq_zero_or_pos (t - A.length) with h₂ | h₂
  · rw [h₂] at h
    simp only [List.getD_cons_zero, Prod.mk.injEq] at h
    exact hk h.1
  · rw [List.getD_eq_default _ _ (by simp; omega)] at h
    simp at h

/-- **A token of a table is the token of a table occurring in the expression.** -/
theorem tableTok_occurs : ∀ (e : CExpr S) (t : ℕ) {l : ℕ} {a b : ℕ × Bool},
    e.tokens.getD t dfltTok = (2, l, a, b) → COccurs (.table l a b) e
  | .comp f g, t, l, a, b, h => by
      simp only [CExpr.tokens] at h
      rcases lt_or_ge t (f.tokens ++ g.tokens).length with h₁ | h₁
      · rw [List.getD_append _ _ _ _ h₁] at h
        rcases lt_or_ge t f.tokens.length with h₂ | h₂
        · rw [List.getD_append _ _ _ _ h₂] at h
          exact COccurs.compL (tableTok_occurs f t h)
        · rw [List.getD_append_right _ _ _ _ h₂] at h
          exact COccurs.compR (tableTok_occurs g _ h)
      · exact (getD_append_singleton_ne_table (by decide) h₁ h).elim
  | .tensor f g, t, l, a, b, h => by
      simp only [CExpr.tokens] at h
      rcases lt_or_ge t (f.tokens ++ g.tokens).length with h₁ | h₁
      · rw [List.getD_append _ _ _ _ h₁] at h
        rcases lt_or_ge t f.tokens.length with h₂ | h₂
        · rw [List.getD_append _ _ _ _ h₂] at h
          exact COccurs.tens_l (tableTok_occurs f t h)
        · rw [List.getD_append_right _ _ _ _ h₂] at h
          exact COccurs.tens_r (tableTok_occurs g _ h)
      · exact (getD_append_singleton_ne_table (by decide) h₁ h).elim
  | .table l' a' b', t, l, a, b, h => by
      simp only [CExpr.tokens] at h
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp only [List.getD_cons_zero, Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl, rfl⟩ := h
        exact COccurs.refl
      · rw [List.getD_eq_default _ _ (by simp; omega)] at h
        simp at h
  | .occ k, t, l, a, b, h => by
      simp only [CExpr.tokens] at h
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp at h
      · rw [List.getD_eq_default _ _ (by simp; omega)] at h
        simp at h
  | .read k, t, l, a, b, h => by
      simp only [CExpr.tokens] at h
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp at h
      · rw [List.getD_eq_default _ _ (by simp; omega)] at h
        simp at h
  | .identity w, t, l, a, b, h => by
      simp only [CExpr.tokens] at h
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp at h
      · rw [List.getD_eq_default _ _ (by simp; omega)] at h
        simp at h
  | .cup w, t, l, a, b, h => by
      simp only [CExpr.tokens] at h
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp at h
      · rw [List.getD_eq_default _ _ (by simp; omega)] at h
        simp at h
  | .cap w, t, l, a, b, h => by
      simp only [CExpr.tokens] at h
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp at h
      · rw [List.getD_eq_default _ _ (by simp; omega)] at h
        simp at h
  | .select ls, t, l, a, b, h => by
      simp only [CExpr.tokens] at h
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp at h
      · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        rw [List.getD_cons_succ] at h
        rcases lt_or_ge t' (ls.map SymPlGH.Record.Direct.CExpr.letterTok).length with h₁ | h₁
        · rw [List.getD_eq_getElem _ _ h₁, List.getElem_map] at h
          simp at h
        · rw [List.getD_eq_default _ _ h₁] at h
          simp at h

section Sites

variable {H : Type} [Group H] (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- **A token of a table of the label `trL` has a site** when no table of that label occurs inside an island core or
an occurrence read at its output: the sites are nothing only inside the leaves, the island cores and the occurrences
read at their outputs. -/
theorem tokenSite_of_tableTok (trL : ℕ) : ∀ (c : CExpr S),
    (∀ f g, COccurs (.comp f g) c → (island (.comp f g) || occReadNode carries f g) = true →
      ∀ l a b, COccurs (.table l a b) (.comp f g) → l ≠ trL) →
    ∀ (ρ s : H) (t : ℕ) (a b : ℕ × Bool), c.tokens.getD t dfltTok = (2, trL, a, b) →
      ∃ ρ' s', (tokenSitesOf inProgram outP carries island c ρ s).getD t none = some (ρ', s')
  | .comp f g, hI, ρ, s, t, a, b, h => by
      have hocc := tableTok_occurs _ t h
      unfold tokenSitesOf
      split_ifs with hi
      · exact absurd rfl (hI f g COccurs.refl hi trL a b hocc)
      · simp only [CExpr.tokens] at h
        have hf := length_tokenSitesOf inProgram outP carries island f ρ s
        have hg := length_tokenSitesOf inProgram outP carries island g ρ 1
        rcases lt_or_ge t (f.tokens ++ g.tokens).length with h₁ | h₁
        · rw [List.getD_append _ _ _ _ h₁] at h
          rw [List.getD_append _ _ _ _ (by simpa [hf, hg] using h₁)]
          rcases lt_or_ge t f.tokens.length with h₂ | h₂
          · rw [List.getD_append _ _ _ _ h₂] at h
            rw [List.getD_append _ _ _ _ (by rw [hf]; exact h₂)]
            exact tokenSite_of_tableTok trL f (fun f' g' h' => hI f' g' (h'.trans (COccurs.compL COccurs.refl)))
              ρ s t a b h
          · rw [List.getD_append_right _ _ _ _ h₂] at h
            rw [List.getD_append_right _ _ _ _ (by rw [hf]; exact h₂), hf]
            exact tokenSite_of_tableTok trL g (fun f' g' h' => hI f' g' (h'.trans (COccurs.compR COccurs.refl)))
              ρ 1 _ a b h
        · exact (getD_append_singleton_ne_table (by decide) h₁ h).elim
  | .tensor f g, hI, ρ, s, t, a, b, h => by
      simp only [tokenSitesOf]
      simp only [CExpr.tokens] at h
      have hf := length_tokenSitesOf inProgram outP carries island f (permLift (outP g) ρ) (permTwist (inProgram g) (outP g) ρ * s)
      have hg := length_tokenSitesOf inProgram outP carries island g ρ s
      rcases lt_or_ge t (f.tokens ++ g.tokens).length with h₁ | h₁
      · rw [List.getD_append _ _ _ _ h₁] at h
        rw [List.getD_append _ _ _ _ (by simpa [hf, hg] using h₁)]
        rcases lt_or_ge t f.tokens.length with h₂ | h₂
        · rw [List.getD_append _ _ _ _ h₂] at h
          rw [List.getD_append _ _ _ _ (by rw [hf]; exact h₂)]
          exact tokenSite_of_tableTok trL f (fun f' g' h' => hI f' g' (h'.trans (COccurs.tens_l COccurs.refl)))
            _ _ t a b h
        · rw [List.getD_append_right _ _ _ _ h₂] at h
          rw [List.getD_append_right _ _ _ _ (by rw [hf]; exact h₂), hf]
          exact tokenSite_of_tableTok trL g (fun f' g' h' => hI f' g' (h'.trans (COccurs.tens_r COccurs.refl)))
            ρ s _ a b h
      · exact (getD_append_singleton_ne_table (by decide) h₁ h).elim
  | .table l' a' b', _, ρ, s, t, a, b, h => by
      simp only [CExpr.tokens] at h
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact ⟨ρ, s, rfl⟩
      · rw [List.getD_eq_default _ _ (by simp; omega)] at h
        simp at h
  | .occ k, _, ρ, s, t, a, b, h => absurd (tableTok_occurs _ t h) (by intro h'; cases h')
  | .read k, _, ρ, s, t, a, b, h => absurd (tableTok_occurs _ t h) (by intro h'; cases h')
  | .identity w, _, ρ, s, t, a, b, h => absurd (tableTok_occurs _ t h) (by intro h'; cases h')
  | .cup w, _, ρ, s, t, a, b, h => absurd (tableTok_occurs _ t h) (by intro h'; cases h')
  | .cap w, _, ρ, s, t, a, b, h => absurd (tableTok_occurs _ t h) (by intro h'; cases h')
  | .select ls, _, ρ, s, t, a, b, h => absurd (tableTok_occurs _ t h) (by intro h'; cases h')

end Sites

end SymPlGH.Evaluation.Odd.Record
