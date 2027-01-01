module

public import SymPlGH.Paper.Section14PlusCapSafePairs
public import SymPlGH.Paper.Section14PlusCapInsertLen

/-!
# Inserting cups keeps the pairings safe (Lemma 14.36)

Inserting a cup, or a list of cups, into a disc keeps every pairing on auxiliary wires and keeps the shape of the
colour caps, throughout the body (`Disc.safePairs_insertCup`, `Body.safePairs_insertCup`,
`Disc.safePairs_insertCups`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type}

/-- A cup inside the right remainder goes strictly inside the local disc,
past the leading two legs consumed by the readout. -/
private theorem ReadCapShape.insertCup_right (K : Kinds W A) {d : Disc W A} {L Y R : List W}
    (n : ℕ) (X : List W) (hs : ReadCapShape K d L Y R) (hn : n < (L ++ R).length) :
    ReadCapShape K (d.insertCup K (n + 2 * Y.length) X) L Y
      (R.take (n - L.length) ++ (X ++ dualStr K X) ++ R.drop (n - L.length)) := by
  obtain ⟨rfl, hY, hd, p, t, a, b, w, r, rfl⟩ := hs
  simp only [List.nil_append] at hn
  refine ⟨rfl, hY, ?_, ?_⟩
  · rw [Disc.front_length_insertCup_uncond, hd]
    simp only [List.length_append, List.length_take, List.length_drop, len_dualStr]
    omega
  · rw [hY, Disc.insertCup, ite_eq_right (by omega), ite_eq_right (by omega), Body.insertCup]
    split_ifs
    · exact ⟨p, t, a, b, w.take n, _, rfl⟩
    · exact ⟨p, t, a, b, w, _, rfl⟩

mutual
/-- Cup insertion preserves auxiliary pairings and the shape of colour caps. -/
theorem Disc.safePairs_insertCup (K : Kinds W A) (Q : W → Prop) :
    ∀ (Δ : Disc W A) (n : ℕ) (X : List W), Disc.SafePairs K Q Δ →
      Disc.SafePairs K Q (Disc.insertCup K Δ n X)
  | .local p lam b, n, X, h => by
      rw [Disc.SafePairs] at h
      unfold Disc.insertCup
      split_ifs <;> simp only [Disc.SafePairs, Body.SafePairs, true_and, and_true]
      · exact h
      · exact h
      · exact Body.safePairs_insertCup K Q b n X h
  | .wrap p Y chi d, n, X, h => by
      rw [Disc.SafePairs] at h
      unfold Disc.insertCup
      split_ifs <;> simp only [Disc.SafePairs, Body.SafePairs, true_and, and_true]
      · exact h
      · exact h
      · exact Disc.safePairs_insertCup K Q d _ X h
  | .bend Y, n, X, _ => by
      unfold Disc.insertCup
      split_ifs <;> simp [Disc.SafePairs, Body.SafePairs]
  | .pairing d L Y R pp, n, X, h => by
      rw [Disc.SafePairs] at h
      unfold Disc.insertCup
      split_ifs with h0 h1 h2 <;> simp only [Disc.SafePairs, Body.SafePairs, true_and, and_true]
      · exact h
      · exact h
      · refine ⟨Disc.safePairs_insertCup K Q d n X h.1, .inl ?_⟩
        rcases h.2 with hQ | hs
        · exact hQ
        · rw [hs.1, List.length_nil] at h2
          omega
      · refine ⟨Disc.safePairs_insertCup K Q d _ X h.1, h.2.imp_right fun hs => ?_⟩
        rw [Disc.front] at h1
        exact hs.insertCup_right K n X (Nat.lt_of_not_ge h1)
  | .bendFront q d Y, n, X, h => by
      rw [Disc.SafePairs] at h
      unfold Disc.insertCup
      split_ifs <;> simp only [Disc.SafePairs, Body.SafePairs, true_and, and_true]
      · exact h
      · exact h
      · exact Disc.safePairs_insertCup K Q d n X h

/-- Cup insertion preserves safe pairings throughout the body. -/
theorem Body.safePairs_insertCup (K : Kinds W A) (Q : W → Prop) :
    ∀ (b : Body W A) (n : ℕ) (X : List W), Body.SafePairs K Q b →
      Body.SafePairs K Q (Body.insertCup K b n X)
  | .nil, _, X, _ => by simp [Body.insertCup, Body.SafePairs, Disc.SafePairs]
  | .disc d r, n, X, h => by
      rw [Body.SafePairs] at h
      unfold Body.insertCup
      split_ifs <;> rw [Body.SafePairs]
      · exact ⟨Disc.safePairs_insertCup K Q d n X h.1, h.2⟩
      · exact ⟨h.1, Body.safePairs_insertCup K Q r _ X h.2⟩
  | .leg w r, n, X, h => by
      rw [Body.SafePairs] at h
      unfold Body.insertCup
      split_ifs <;> simp only [Body.SafePairs, Disc.SafePairs, true_and]
      · exact h
      · exact Body.safePairs_insertCup K Q r _ X h
end

theorem Disc.safePairs_insertCups (K : Kinds W A) (Q : W → Prop) :
    ∀ (Δ : Disc W A) (n : ℕ) (Xs : List (List W)), Disc.SafePairs K Q Δ →
      Disc.SafePairs K Q (Disc.insertCups K Δ n Xs)
  | _, _, [], h => h
  | Δ, n, X :: Xs, h =>
      Disc.safePairs_insertCups K Q _ _ Xs (Disc.safePairs_insertCup K Q Δ n X h)


end SymPlGH.Paper.Section14Composite
