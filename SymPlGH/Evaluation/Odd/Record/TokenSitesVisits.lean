module

public import SymPlGH.Evaluation.Odd.Record.Row.RowFold

/-!
# The tokens with a site are the roots of the nodes reached by the walk

Lemma 14.36, with the postfix tokens of the compressed expression of Lemma 14.34.

The sites of the tokens of a node (`tokenSitesOf`) are the pair of the right lift and the twist of the node at its root
token, the sites of the arms of its composites (off the island cores and the occurrences read at their outputs) and of
its tensor products, and nothing elsewhere. So a token of the root with a site is the root token of a node reached by
the walk, whose right lift is the right lift of the site (`rowVisitsAt_of_tokenSite`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)
open EvenProg (rootAt tokens_length_comp tokens_length_tensor)

/-- **A position of a list with a last element and a value** lies in the first part, in the second part or at the last
element. -/
theorem getD_append_append_singleton {α : Type} (A B : List (Option α)) (x : α) {t : ℕ} {y : α}
    (h : (A ++ B ++ [some x]).getD t none = some y) :
    (t < A.length ∧ A.getD t none = some y) ∨
      (A.length ≤ t ∧ t - A.length < B.length ∧ B.getD (t - A.length) none = some y) ∨
        (t = A.length + B.length ∧ y = x) := by
  rcases lt_or_ge t A.length with h₁ | h₁
  · left
    refine ⟨h₁, ?_⟩
    rwa [List.append_assoc, List.getD_append _ _ _ _ h₁] at h
  · rw [List.append_assoc, List.getD_append_right _ _ _ _ h₁] at h
    rcases lt_or_ge (t - A.length) B.length with h₂ | h₂
    · right; left
      exact ⟨h₁, h₂, by rwa [List.getD_append _ _ _ _ h₂] at h⟩
    · right; right
      rw [List.getD_append_right _ _ _ _ h₂] at h
      rcases Nat.lt_or_ge (t - A.length - B.length) 1 with h₃ | h₃
      · have h₄ : t - A.length - B.length = 0 := by omega
        rw [h₄] at h
        simp only [List.getD_cons_zero, Option.some.injEq] at h
        exact ⟨by omega, h.symm⟩
      · rw [List.getD_eq_default _ _ (by simpa using h₃)] at h
        exact absurd h (by simp)

/-- **A position of a run of empty sites followed by a site with a value** is the last one. -/
theorem getD_replicate_singleton {α : Type} (k : ℕ) (x : α) {t : ℕ} {y : α}
    (h : (List.replicate k none ++ [some x]).getD t none = some y) : t = k ∧ y = x := by
  have h' : (List.replicate k none ++ ([] : List (Option α)) ++ [some x]).getD t none = some y := by simpa using h
  rcases getD_append_append_singleton _ _ x h' with ⟨h₁, h₂⟩ | ⟨-, h₂, -⟩ | ⟨h₁, h₂⟩
  · have hn : (List.replicate k (none : Option α)).getD t none = none := by
      simp [List.getD_eq_getElem?_getD]
    rw [hn] at h₂
    exact absurd h₂ (by simp)
  · simp at h₂
  · exact ⟨by simpa using h₁, h₂⟩

section Visits

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

/-- **The root token of a reached leaf is its only token with a site.** -/
theorem rowVisitsAt_of_tokenSite_leaf {v₀ : RowVisit S H Z (fun z => (AL z).Sel) d} {c : CExpr S} (hc : IsLeafC c)
    (v : RowVisit S H Z (fun z => (AL z).Sel) d) (q : ℕ) (s : H)
    (hv : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q) (hn : v.node = c) (t : ℕ) (ρ s' : H)
    (h : (tokenSitesOf inProgram outP carries island c v.ρ s).getD t none = some (ρ, s')) :
    ∃ (w : RowVisit S H Z (fun z => (AL z).Sel) d) (q' : ℕ),
      RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ w q' ∧ rootAt q' w.node = q + t ∧ w.ρ = ρ := by
  rw [tokenSitesOf_of_isLeafC inProgram outP carries island hc] at h
  obtain ⟨rfl, h₂⟩ := getD_replicate_singleton _ _ h
  obtain ⟨rfl, -⟩ := Prod.mk.inj h₂
  have hp := EvenProg.tokens_length_pos c
  exact ⟨v, q, hv, by rw [hn, rootAt]; omega, rfl⟩

/-- **A token of a reached node with a site is the root token of a node reached by the walk** (Lemma 14.36), whose right
lift is the right lift of the site: by the sites of the composites, the tensor products and the other nodes. -/
theorem rowVisitsAt_of_tokenSite {v₀ : RowVisit S H Z (fun z => (AL z).Sel) d} :
    ∀ (c : CExpr S) (v : RowVisit S H Z (fun z => (AL z).Sel) d) (q : ℕ) (s : H),
      RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q → v.node = c →
      ∀ (t : ℕ) (ρ s' : H), (tokenSitesOf inProgram outP carries island c v.ρ s).getD t none = some (ρ, s') →
        ∃ (w : RowVisit S H Z (fun z => (AL z).Sel) d) (q' : ℕ),
          RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ w q' ∧ rootAt q' w.node = q + t ∧ w.ρ = ρ
  | .comp f g, v, q, s, hv, hn, t, ρ, s', h => by
      unfold tokenSitesOf at h
      split_ifs at h with hi
      · obtain ⟨rfl, h₂⟩ := getD_replicate_singleton _ _ h
        obtain ⟨rfl, -⟩ := Prod.mk.inj h₂
        refine ⟨v, q, hv, ?_, rfl⟩
        rw [hn, rootAt, tokens_length_comp]
        omega
      · have hi' : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hi
        rcases getD_append_append_singleton _ _ _ h with ⟨h₁, h₂⟩ | ⟨h₁, -, h₂⟩ | ⟨h₁, h₂⟩
        · exact rowVisitsAt_of_tokenSite f (v.compL AL f) q s (RowVisitsAt.compL hv hn hi') rfl t ρ s' h₂
        · rw [length_tokenSitesOf] at h₁ h₂
          obtain ⟨w, q', hw, hr, hρ⟩ := rowVisitsAt_of_tokenSite g (v.compR code act inProgram outP ws AL HoutL f g)
            (q + f.tokens.length) 1 (RowVisitsAt.compR hv hn hi') rfl _ ρ s' h₂
          exact ⟨w, q', hw, by rw [hr]; omega, hρ⟩
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h₂
          refine ⟨v, q, hv, ?_, rfl⟩
          rw [length_tokenSitesOf, length_tokenSitesOf] at h₁
          rw [hn, rootAt, tokens_length_comp]
          omega
  | .tensor f g, v, q, s, hv, hn, t, ρ, s', h => by
      simp only [tokenSitesOf] at h
      rcases getD_append_append_singleton _ _ _ h with ⟨h₁, h₂⟩ | ⟨h₁, -, h₂⟩ | ⟨h₁, h₂⟩
      · exact rowVisitsAt_of_tokenSite f (v.tensorL code act inProgram outP ws AL f g) q _ (RowVisitsAt.tensorL hv hn) rfl t
          ρ s' h₂
      · rw [length_tokenSitesOf] at h₁ h₂
        obtain ⟨w, q', hw, hr, hρ⟩ := rowVisitsAt_of_tokenSite g (v.tensorR ws AL f g) (q + f.tokens.length) s
          (RowVisitsAt.tensorR hv hn) rfl _ ρ s' h₂
        exact ⟨w, q', hw, by rw [hr]; omega, hρ⟩
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h₂
        refine ⟨v, q, hv, ?_, rfl⟩
        rw [length_tokenSitesOf, length_tokenSitesOf] at h₁
        rw [hn, rootAt, tokens_length_tensor]
        omega
  | .occ k, v, q, s, hv, hn, t, ρ, s', h => rowVisitsAt_of_tokenSite_leaf (c := .occ k) trivial v q s hv hn t ρ s' h
  | .read k, v, q, s, hv, hn, t, ρ, s', h => rowVisitsAt_of_tokenSite_leaf (c := .read k) trivial v q s hv hn t ρ s' h
  | .table a b c, v, q, s, hv, hn, t, ρ, s', h =>
      rowVisitsAt_of_tokenSite_leaf (c := .table a b c) trivial v q s hv hn t ρ s' h
  | .identity a, v, q, s, hv, hn, t, ρ, s', h =>
      rowVisitsAt_of_tokenSite_leaf (c := .identity a) trivial v q s hv hn t ρ s' h
  | .cup a, v, q, s, hv, hn, t, ρ, s', h => rowVisitsAt_of_tokenSite_leaf (c := .cup a) trivial v q s hv hn t ρ s' h
  | .cap a, v, q, s, hv, hn, t, ρ, s', h => rowVisitsAt_of_tokenSite_leaf (c := .cap a) trivial v q s hv hn t ρ s' h
  | .select a, v, q, s, hv, hn, t, ρ, s', h =>
      rowVisitsAt_of_tokenSite_leaf (c := .select a) trivial v q s hv hn t ρ s' h

end Visits

end SymPlGH.Evaluation.Odd.Record
