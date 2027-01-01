module

public import SymPlGH.Paper.Section14PlusDiscFamilyFrontStep

/-!
# Projecting a history to a visible front segment

The projected history transports every old place of the segment to its
new position measured from the new left endpoint.
-/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool}
    {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}

theorem DiscInsE.project_front {G0 : Disc W A} {E0 : List (List Step × List W × (List Step × ℕ × π))}
    (hv : G0.Valid K) {p0 : List Step} {F0 : Disc W A}
    {Ea0 : List (List Step × List W × (List Step × ℕ × π))} {i0 : ℕ} (hF0 : FrontSeg K G0 p0 F0 i0)
    (hE0 : ∀ e ∈ Ea0, UnderE p0 e E0) : ∀ {G : Disc W A} {E : List (List Step × List W × (List Step × ℕ × π))}
    {σ : ℕ → ℕ}, DiscInsE K isDisc splitAt cutAt G0 E0 G E σ →
    ∃ p F Ea τ i, FrontSeg K G p F i ∧ DiscInsE K isDisc splitAt cutAt F0 Ea0 F Ea τ ∧
      (∀ e ∈ Ea, UnderE p e E) ∧ ∀ j < (F0.front K).length, σ (i0 + j) = i + τ j
  | _, _, _, .refl _ _ => ⟨p0, F0, Ea0, id, i0, hF0, .refl _ _, hE0, fun _ _ => rfl⟩
  | _, _, _, .cup (F := F') (E' := E') n X k hprev hp hn hX => by
      obtain ⟨p, F, Ea, τ, i, hFG, hhist, hunder, heq⟩ := DiscInsE.project_front hv hF0 hE0 hprev
      have hvF := hprev.toAt.valid hv
      rcases hFG.step n X hp hn with ⟨m, hr, hseg, hnm⟩ | ⟨hm, i', hseg, hmv⟩
      · obtain ⟨hpF, hmF, -⟩ := hr.placeable hvF hp hn
        refine ⟨p, F.insertCup K m X, insEL K isDisc splitAt cutAt F m X k Ea, _, i, hseg,
          .cup m X k hhist hpF hmF hX, ?_, ?_⟩
        case refine_2 =>
          intro j hj
          rw [Function.comp_apply, heq j hj, Function.comp_apply, hnm]
          unfold insShift
          split_ifs <;> omega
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
      · refine ⟨Disc.insT K F' n X p, F, Ea, τ, i', hseg, hhist, ?_, ?_⟩
        case refine_2 =>
          intro j hj
          rw [Function.comp_apply, heq j hj]
          exact hmv _ (hhist.toAt.slot hj).1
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
