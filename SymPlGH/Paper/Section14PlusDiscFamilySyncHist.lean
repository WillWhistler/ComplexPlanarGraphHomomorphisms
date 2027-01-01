module

public import SymPlGH.Paper.Section14PlusDiscFamilySyncStep

/-! # Projecting a history to a child whose left endpoint stays fixed -/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool}
    {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}

theorem DiscAfterE.project_sync {G0 : Disc W A} {E0 : List (List Step × List W × (List Step × ℕ × π))}
    (hv : G0.Valid K) {p0 : List Step} {F0 : Disc W A}
    {Ea0 : List (List Step × List W × (List Step × ℕ × π))} {i u : ℕ}
    (h0 : FrontSeg K G0 p0 F0 i) (hu : ∀ e ∈ Ea0, UnderE p0 e E0) (hi : i ≤ u) :
    ∀ {G : Disc W A} {E : List (List Step × List W × (List Step × ℕ × π))} {σ : ℕ → ℕ},
      DiscAfterE K isDisc splitAt cutAt u G0 E0 G E σ →
      ∃ p F Ea τ, FrontSync K G0 p0 F0 i G p F ∧ DiscAfterE K isDisc splitAt cutAt (u-i) F0 Ea0 F Ea τ ∧
        (∀ e ∈ Ea, UnderE p e E) ∧ ∀ j < (F0.front K).length, σ (i+j) = i+τ j
  | _, _, _, .refl _ _ => ⟨p0, F0, Ea0, id, h0.sync, .refl _ _, hu, fun _ _ => rfl⟩
  | _, _, _, .cup (F := F') n X k hprev hp hlt hn hX => by
      obtain ⟨p, F, Ea, τ, hs, hhist, hunder, heq⟩ := DiscAfterE.project_sync hv h0 hu hi hprev
      rcases hs.step n X hp (hi.trans_lt hlt) hX with ⟨m,hr,hseg,hnm,hm⟩ | ⟨hm,hseg,hle⟩
      · obtain ⟨hpF, -, -⟩ := hr.placeable (hprev.toInner.toE.toAt.valid hv) hp hn.le
        refine ⟨p, _, _, _, hseg, .cup m X k hhist hpF (by omega) hm hX, hr.under X k hunder, ?_⟩
        intro j hj
        rw [Function.comp_apply, heq j hj, Function.comp_apply, hnm]
        unfold insShift
        split_ifs <;> omega
      · refine ⟨_, F, Ea, τ, hseg, hhist, ?_, ?_⟩
        case refine_2 =>
          intro j hj
          rw [Function.comp_apply, heq j hj]
          have hb := (hhist.toInner.toE.toAt.slot hj).1
          exact ite_eq_left (by omega)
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
