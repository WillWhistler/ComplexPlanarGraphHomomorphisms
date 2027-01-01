module

public import SymPlGH.Paper.Section14PlusDiscFamilySurfStep
public import SymPlGH.Paper.Section14PlusDiscNodeInv

/-!
# Transport of a front entry along a disc insertion history

At an interior cut the letter stays in one of the two windows. When the
whole component moves, its entry moves with the same local index.
-/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} {K : Kinds W A} {d F : Disc W A}
    {E E' : List (List Step × List W × (List Step × ℕ × LetterPart))}
    {σ : ℕ → ℕ} {w : List W} {o off lo j : ℕ} {hi' : Option ℕ} {ls : List ℕ}

theorem DiscInsE.front (hi : DiscInsE K isDiscL splitAtL cutAtL d E F E' σ)
    (he : ([], w, [], o, LetterPart.front ls off lo hi') ∈ E)
    (hw : winOK lo hi' j = true) (hj : off + j < (d.front K).length) :
    ∃ p q off' lo' hi'', (p, w, q, o, LetterPart.front ls off' lo' hi'') ∈ E' ∧
      winOK lo' hi'' j = true ∧ SurfAt K F (p ++ q) (off' + j) (σ (off + j)) := by
  induction hi with
  | refl => exact ⟨[], [], off, lo, hi', he, hw, .root _ _ hj⟩
  | @cup F E E' σ n X k _ hp hn _ ih =>
    obtain ⟨p, q, u, l, h, hm, hv, hs⟩ := ih he
    have ht := hs.insert n X hp hn
    have hmem : ∀ e ∈ insEnt K isDiscL splitAtL cutAtL F n X
          (p, w, q, o, LetterPart.front ls u l h),
        e ∈ insEL K isDiscL splitAtL cutAtL F n X k E' :=
      fun _ he' => List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, hm, he'⟩)
    cases hc : F.insCut K n X (p ++ q) with
    | none =>
      simp only [hc] at ht
      refine ⟨F.insT K n X (p ++ q), [], u, l, h, hmem _ ?_, hv, ?_⟩
      · simp only [insEnt, isDiscL, ite_true, hc, Option.bind_none, List.mem_singleton]
      · rw [List.append_nil]
        exact ht
    | some m =>
      simp only [hc] at ht
      by_cases ht' : u + j < m
      · refine ⟨p ++ q, [], u, l, some ((h.map fun r => min r (m - u)).getD (m - u)),
          hmem _ ?_, ?_, ?_⟩
        · simp only [insEnt, isDiscL, ite_true, hc, Option.bind_some, cutAtL]
          exact List.mem_cons_self
        · cases h <;> simp [winOK] at hv ⊢ <;> omega
        · rw [insShift, ite_eq_left ht'] at ht
          rw [List.append_nil]
          exact ht
      · refine ⟨p ++ q, [], u + 2 * X.length, max l (m - u), h, hmem _ ?_, ?_, ?_⟩
        · simp only [insEnt, isDiscL, ite_true, hc, Option.bind_some, cutAtL]
          exact List.mem_cons_of_mem _ List.mem_cons_self
        · cases h <;> simp [winOK] at hv ⊢ <;> omega
        · rw [insShift, ite_eq_right ht'] at ht
          rw [List.append_nil, show u + 2 * X.length + j = u + j + 2 * X.length by omega]
          exact ht


end SymPlGH.Paper.Section14Composite
