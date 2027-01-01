module

public import SymPlGH.Paper.Section14PlusDiscFamilyPairInner
public import SymPlGH.Paper.Section14PlusDiscFamilySyncHist
public import SymPlGH.Paper.Section14PlusDiscFamilySyncBase

/-! # A visible wrap after later insertions to the right of its left edge -/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool}
    {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}
    {a : Disc W A} {p Y : List W} {chi : Term W A}

local notation "𝓔" => List (List Step × List W × (List Step × ℕ × π))
local notation "𝐈" => [Step.compR, Step.compR, Step.tens_r, Step.tens_l]

theorem DiscInnerE.wrap {E Ea : 𝓔} (hu : ∀ e ∈ Ea, UnderE 𝐈 e E) :
    ∀ {F : Disc W A} {E' : 𝓔} {σ : ℕ → ℕ},
      DiscInnerE K isDisc splitAt cutAt (.wrap p Y chi a) E F E' σ →
      ∃ b υ Ea', F = .wrap p Y chi b ∧ DiscInsE K isDisc splitAt cutAt a Ea b Ea' υ ∧
        (∀ e ∈ Ea', UnderE 𝐈 e E') ∧
        (∀ j < Y.length, σ j = j ∧
          σ (Y.length + (a.front K).length + j) = Y.length + (b.front K).length + j) ∧
        ∀ j < (a.front K).length, σ (Y.length + j) = Y.length + υ j
  | _, _, _, .refl _ _ =>
    ⟨a, id, Ea, rfl, .refl _ _, hu, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  | _, _, _, .cup n X k h hp h₀ h₁ hX => by
    obtain ⟨b, υ, E₁, rfl, hb, hE, hedges, hmid⟩ := DiscInnerE.wrap hu h
    have hr : InsRoute K (.wrap p Y chi b) n 𝐈 b (n - Y.length) := .wrap h₀ (Nat.not_le.mpr h₁) .here
    rw [Disc.Placeable] at hp
    obtain ⟨hl, hr', hc⟩ := (hp.resolve_left h₀).resolve_left (Nat.not_le.mpr h₁)
    have hn : n - Y.length ≤ (b.front K).length := by omega
    refine ⟨b.insertCup K (n - Y.length) X, _, insEL K isDisc splitAt cutAt b (n-Y.length) X k E₁, ?_,
      .cup _ X k hb hc hn hX, hr.under X k hE, ?_, ?_⟩
    · rw [Disc.insertCup, ite_eq_right h₀, ite_eq_right (Nat.not_le.mpr h₁)]
    · intro j hj
      obtain ⟨hL,hR⟩ := hedges j hj
      rw [Function.comp_apply, hL, Function.comp_apply, hR, len_front_insertCup _ _ _ hc hn]
      simp only [insShift]
      split_ifs <;> omega
    · intro j hj
      rw [Function.comp_apply, hmid j hj, Function.comp_apply]
      simp only [insShift]
      split_ifs <;> omega

theorem DiscAfterE.wrapAt {G₀ G : Disc W A} {E₀ E : 𝓔} {σ : ℕ → ℕ}
    {P₀ : List Step} {i u : ℕ}
    (h : DiscAfterE K isDisc splitAt cutAt u G₀ E₀ G E σ) (hv : G₀.Valid K)
    (h₀ : FrontSeg K G₀ P₀ (.wrap p Y chi a) i) (hi : i ≤ u) :
    ∃ P b υ, FrontSync K G₀ P₀ (.wrap p Y chi a) i G P (.wrap p Y chi b) ∧ DiscInsAt K a b υ ∧
      (∀ j < Y.length, σ (i+j) = i+j ∧
        σ (i + (Y.length + (a.front K).length + j)) = i + (Y.length + (b.front K).length + j)) ∧
      ∀ j < (a.front K).length, σ (i + (Y.length + j)) = i + (Y.length + υ j) := by
  obtain ⟨P, F, Ea, τ, hs, hh, -, he⟩ :=
    DiscAfterE.project_sync (Ea0 := []) hv h₀ (by simp) hi h
  obtain ⟨b, υ, E₁, rfl, hb, -, hl, hm⟩ := DiscInnerE.wrap (Ea := []) (by simp) hh.toInner
  simp only [Disc.front, List.length_append, len_dualStr] at he
  refine ⟨P,b,υ,hs,hb.toAt,?_,?_⟩
  · intro j hj
    obtain ⟨hl',hr'⟩ := hl j hj
    rw [he j (by omega), he _ (by omega), hl', hr']
    exact ⟨rfl,rfl⟩
  · intro j hj
    rw [he _ (by omega), hm j hj]

end SymPlGH.Paper.Section14Composite
