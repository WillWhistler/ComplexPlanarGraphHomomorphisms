module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesClean

/-!
# Strip pairs against the closings of the removed crossings (proof of Lemma 14.23)

The closings of the removed crossings in the merged content sum over the names of their two sides against their cups
(`closeNames`, `closeCups`); these are the sides and the cups of the list of pairs of near and far sides
(`closePairs`, `closeNames_eq`, `closeCups_eq`). A sum over the sides of strip pairs against their cups depends on the
pairs only up to their order (`sumVars_pairs_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The pairs of sides of the removed crossings**, the last crossing first. -/
def closePairs (ws : WordProgram) (nm : Naming) : List (ℕ × ℕ × Bool) → List (List ℕ × List ℕ)
  | [] => []
  | x :: rest => closePairs ws nm rest ++ [(stubNear ws nm x, stubFar ws nm x)]

theorem closeNames_eq (ws : WordProgram) (nm : Naming) :
    ∀ l : List (ℕ × ℕ × Bool), closeNames ws nm l = pairSides (closePairs ws nm l)
  | [] => rfl
  | x :: rest => by
    rw [closeNames, closePairs, pairSides_append, ← closeNames_eq ws nm rest]
    simp [pairSides]

theorem closeCups_eq (ws : WordProgram) (nm : Naming) (ℓ : ℕ → ℕ) :
    ∀ l : List (ℕ × ℕ × Bool), closeCups ws nm l ℓ = pairCups (closePairs ws nm l) ℓ
  | [] => rfl
  | x :: rest => by
    rw [closeCups, closePairs, pairCups_append, ← closeCups_eq ws nm ℓ rest]
    simp [pairCups]

/-- **A sum over the sides of strip pairs against their cups depends on the pairs only up to their order.** -/
theorem sumVars_pairs_perm (rng : ℕ → ℕ) {ps qs : List (List ℕ × List ℕ)} (h : ps.Perm qs)
    (hnd : (pairSides ps).Nodup) (F : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ) :
    sumVars rng (pairSides ps) (fun ℓ' => pairCups ps ℓ' * F ℓ') ℓ =
      sumVars rng (pairSides qs) (fun ℓ' => pairCups qs ℓ' * F ℓ') ℓ := by
  have hs : (pairSides ps).Perm (pairSides qs) := h.flatMap_right _
  have hc : ∀ ℓ' : ℕ → ℕ, pairCups ps ℓ' = pairCups qs ℓ' := fun ℓ' => (h.map _).prod_eq
  rw [sumVars_perm rng hs hnd]
  simp only [hc]

/-- **The closings against strip pairs**: when the pairs of sides of the removed crossings are the strip pairs in some
order, the sum of the closings is the sum over the sides of the strip pairs against their cups. -/
theorem sumVars_close_pairs (rng : ℕ → ℕ) (ws : WordProgram) (nm : Naming) (l : List (ℕ × ℕ × Bool))
    {ps : List (List ℕ × List ℕ)} (h : (closePairs ws nm l).Perm ps) (hnd : (closeNames ws nm l).Nodup)
    (F : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ) :
    sumVars rng (closeNames ws nm l) (fun ℓ' => closeCups ws nm l ℓ' * F ℓ') ℓ =
      sumVars rng (pairSides ps) (fun ℓ' => pairCups ps ℓ' * F ℓ') ℓ := by
  simp only [closeCups_eq, closeNames_eq] at hnd ⊢
  exact sumVars_pairs_perm rng h hnd F ℓ

end SymPlGH.Paper.Section14Record
