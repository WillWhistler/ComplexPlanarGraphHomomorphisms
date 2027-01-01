module

public import SymPlGH.Paper.Section14PlusDiscFamilySyncWrap

/-!
# The cup and identity at a visible wrap, and the cap at its pairing

Strict interior insertions do not split these three entries. The history
projected to the wrap keeps the entry at the synchronized path.
-/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool}
    {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}

local notation "𝓔" => List (List Step × List W × (List Step × ℕ × π))

def EdgePart (q : List Step) : Prop :=
  q = [Step.compL, Step.tens_r] ∨ q = [Step.compR, Step.compR, Step.tens_l]

variable {e : List Step × List W × (List Step × ℕ × π)} {E₀ E : List (List Step × List W × (List Step × ℕ × π))} {σ : ℕ → ℕ}
    {a G₀ G : Disc W A} {w X Y R R' : List W} {chi : Term W A} {pp : A}

private theorem staticUnderE {D : Disc W A} {n : ℕ} {Z : List W} {k : List Step × ℕ × π}
    (he : UnderE [] e E)
    (ht : D.insT K n Z (e.1 ++ e.2.2.1) = e.1 ++ e.2.2.1)
    (hi : D.insId K n Z (e.1 ++ e.2.2.1) = none)
    (hc : D.insCut K n Z (e.1 ++ e.2.2.1) = none) :
    UnderE [] e (insEL K isDisc splitAt cutAt D n Z k E) := by
  obtain ⟨e₀, hm, h1, h2, h3⟩ := he
  have hs : insEnt K isDisc splitAt cutAt D n Z e₀ =
      [(e.1 ++ e.2.2.1, e.2.1, [], e.2.2.2)] := by
    by_cases hd : isDisc e.2.2.2.2 = true <;> simp [insEnt, h1, h2, h3, ht, hi, hc, hd]
  refine ⟨(e.1 ++ e.2.2.1, e.2.1, [], e.2.2.2), ?_, by simp, rfl, rfl⟩
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e₀, hm, by rw [hs]; exact List.mem_cons_self⟩)

theorem DiscInnerE.edge_entry (he : UnderE [] e E₀) (hq : EdgePart (e.1 ++ e.2.2.1)) :
    ∀ {D : Disc W A} {E : 𝓔} {σ : ℕ → ℕ}, DiscInnerE K isDisc splitAt cutAt (.wrap w X chi a) E₀ D E σ →
      ∃ b, D = .wrap w X chi b ∧ UnderE [] e E
  | _, _, _, .refl _ _ => ⟨a, rfl, he⟩
  | _, _, _, .cup n Z k h _ h₀ hn _ => by
    obtain ⟨b, rfl, hb⟩ := DiscInnerE.edge_entry he hq h
    have h₁ := Nat.not_le.mpr hn
    refine ⟨b.insertCup K (n - X.length) Z, ?_, staticUnderE hb ?_ ?_ ?_⟩
    · rw [Disc.insertCup, ite_eq_right h₀, ite_eq_right h₁]
    all_goals rcases hq with hq | hq <;> simp [hq, Disc.insT, Disc.insId, Disc.insCut, h₀, h₁]

private theorem capUnderE (he : UnderE [] e E₀)
    (hq : e.1 ++ e.2.2.1 = [Step.compR,Step.tens_r,Step.tens_l]) :
    ∀ {D : Disc W A} {E : 𝓔} {σ : ℕ → ℕ},
      DiscInnerE K isDisc splitAt cutAt (.pairing G₀ [] Y R pp) E₀ D E σ →
      (∃ b r, D = .pairing b [] Y r pp) ∧ UnderE [] e E
  | _, _, _, .refl _ _ => ⟨⟨G₀, R, rfl⟩, he⟩
  | _, _, _, .cup n Z k h _ h₀ hn _ => by
    obtain ⟨⟨b, r, rfl⟩, hb⟩ := capUnderE he hq h
    have h₁ := Nat.not_le.mpr hn
    refine ⟨?_, staticUnderE hb ?_ ?_ ?_⟩
    · rw [Disc.insertCup, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right (by simpa using h₀)]
      exact ⟨_, _, rfl⟩
    all_goals simp [hq, Disc.insT, Disc.insId, Disc.insCut, h₀, h₁]

theorem DiscInnerE.cap_entry
    (h : DiscInnerE K isDisc splitAt cutAt (.pairing G₀ [] Y R pp) E₀ (.pairing G [] Y R' pp) E σ)
    (he : UnderE [] e E₀) (hq : e.1 ++ e.2.2.1 = [Step.compR,Step.tens_r,Step.tens_l]) :
    UnderE [] e E := (capUnderE he hq h).2

theorem DiscInnerE.edge_sync {p₀ : List Step} {i : ℕ}
    (h : DiscInnerE K isDisc splitAt cutAt (.pairing G₀ [] Y R pp) E₀ (.pairing G [] Y R' pp) E σ)
    (hv : (Disc.pairing G₀ [] Y R pp).Valid K)
    (hs : FrontSeg K G₀ p₀ (.wrap w X chi a) i) (hi : i ≤ 2 * Y.length)
    (he : UnderE (.compL :: p₀) e E₀) (hq : EdgePart (e.1 ++ e.2.2.1)) :
    ∃ q b, FrontSync K G₀ p₀ (.wrap w X chi a) i G q (.wrap w X chi b) ∧ UnderE (.compL :: q) e E := by
  have hu : ∀ e' ∈ [(p₀ ++ e.1, e.2)], UnderE [.compL] e' E₀ := by
    intro e' he'
    obtain rfl := List.mem_singleton.mp he'
    obtain ⟨f, hf, h1, h2, h3⟩ := he
    exact ⟨f, hf, by simpa using h1, h2, h3⟩
  obtain ⟨D, r, Ea, hEq, hD, hE⟩ := DiscInnerE.pair hv hu h
  cases hEq
  have hu' : ∀ e' ∈ [e], UnderE p₀ e' [(p₀ ++ e.1, e.2)] := by
    intro e' he'
    obtain rfl := List.mem_singleton.mp he'
    exact underE_pref List.mem_cons_self
  rw [Disc.Valid] at hv
  obtain ⟨q, F, Eb, τ, hsync, hF, hEb, -⟩ := DiscAfterE.project_sync hv.1 hs hu' hi hD
  obtain ⟨b, rfl, hentry⟩ := DiscInnerE.edge_entry (underE_of_mem List.mem_cons_self) hq hF.toInner
  refine ⟨q, b, hsync, ?_⟩
  simpa using (hentry.trans hEb).trans hE


end SymPlGH.Paper.Section14Composite
