module

public import SymPlGH.Paper.Section14PlusDiscFamilySyncWrap
public import SymPlGH.Paper.Section14PlusDiscFamilyFrontMid

/-!
# Projecting a history through the adjoints of a rotation

The singleton body has the same front as its child. Every strict interior
placement passes through the body at the same index, preserving the prefix
and the entire map of positions.
-/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool}
    {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}

local notation "𝓔" W:arg => List (List Step × List W × (List Step × ℕ × π))
local notation "𝐒" => [Step.compR, Step.tens_l]

theorem DiscAfterE.under_self {a : Disc W A} {u : ℕ} {E0 Ea : 𝓔 W} (hu : ∀ e ∈ Ea, UnderE [] e E0) :
    ∀ {G : Disc W A} {E : 𝓔 W} {σ : ℕ → ℕ},
      DiscAfterE K isDisc splitAt cutAt u a E0 G E σ →
      ∃ Eb, DiscAfterE K isDisc splitAt cutAt u a Ea G Eb σ ∧ ∀ e ∈ Eb, UnderE [] e E
  | _, _, _, .refl _ _ => ⟨Ea, .refl _ _, hu⟩
  | _, _, _, .cup n X k h hp hlt hn hX => by
    obtain ⟨Eb, hb, hu'⟩ := DiscAfterE.under_self hu h
    exact ⟨_, .cup n X k hb hp hlt hn hX, InsRoute.here.under X k hu'⟩

theorem DiscAfterE.seam {w : List W} {l : Term W A} {a : Disc W A} {u : ℕ} {E0 Ea : 𝓔 W}
    (hu : ∀ e ∈ Ea, UnderE 𝐒 e E0) :
    ∀ {G : Disc W A} {E : 𝓔 W} {σ : ℕ → ℕ},
      DiscAfterE K isDisc splitAt cutAt u (.local w (some l) (.disc a .nil)) E0 G E σ →
      ∃ b Eb, G = .local w (some l) (.disc b .nil) ∧ DiscAfterE K isDisc splitAt cutAt u a Ea b Eb σ ∧
        ∀ e ∈ Eb, UnderE 𝐒 e E
  | _, _, _, .refl _ _ => ⟨a, Ea, rfl, .refl _ _, hu⟩
  | _, _, _, .cup n X k h hp hlt hn hX => by
    obtain ⟨b, Eb, rfl, hb, hu'⟩ := DiscAfterE.seam hu h
    have h0 : n ≠ 0 := by omega
    have h1 := Nat.not_le.mpr hn
    have hn' : n < (b.front K).length := by simpa [Disc.front, Body.front] using hn
    have hr : InsRoute K (.local w (some l) (.disc b .nil)) n 𝐒 b n :=
      .localS h0 h1 (.disc hn'.le .here)
    rw [Disc.Placeable] at hp
    have hp' := (hp.resolve_left h0).resolve_left h1
    rw [Body.Placeable] at hp'
    have hpa := (hp'.resolve_right (fun h => (Nat.not_lt.mpr hn'.le) h.1)).2
    refine ⟨_, _, ?_, .cup n X k hb hpa hlt hn' hX, hr.under X k hu'⟩
    simp only [Disc.insertCup, h0, h1, Body.insertCup, hn'.le, ite_true, ite_false]

theorem DiscAfterE.adj {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
    {oR oL : Option (RotSide P)} {a G : Disc Letter (Piece P)} {u : ℕ} {E0 Ea E : 𝓔 Letter} {σ : ℕ → ℕ}
    (hu : ∀ e ∈ Ea, UnderE (inclPre oL ++ inclPre oR) e E0)
    (h : DiscAfterE (plusKinds Cat ws) isDisc splitAt cutAt u (adjL Cat oR oL (adjR Cat oR oL a)) E0 G E σ) :
    ∃ b Eb, G = adjL Cat oR oL (adjR Cat oR oL b) ∧
      DiscAfterE (plusKinds Cat ws) isDisc splitAt cutAt u a Ea b Eb σ ∧
      ∀ e ∈ Eb, UnderE (inclPre oL ++ inclPre oR) e E := by
  cases oL <;> cases oR <;> simp only [adjL, adjR, inclPre, List.nil_append, List.append_nil] at hu h ⊢
  · obtain ⟨Eb, hb, he⟩ := DiscAfterE.under_self hu h
    exact ⟨G, Eb, rfl, hb, he⟩
  · exact DiscAfterE.seam hu h
  · exact DiscAfterE.seam hu h
  · have hpre : ∀ e ∈ prefG 𝐒 Ea, UnderE 𝐒 e E0 := by
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      obtain ⟨z, hz, h1, h2, h3⟩ := hu e' he'
      exact ⟨z, hz, by simpa using h1, h2, h3⟩
    have hsub : ∀ e ∈ Ea, UnderE 𝐒 e (prefG 𝐒 Ea) := by
      intro e he
      exact underE_pref (List.mem_map.mpr ⟨e, he, rfl⟩)
    obtain ⟨D, ED, rfl, hD, hED⟩ := DiscAfterE.seam hpre h
    obtain ⟨b, Eb, rfl, hb, hEb⟩ := DiscAfterE.seam hsub hD
    exact ⟨b, Eb, rfl, hb, fun e he => (hEb e he).trans hED⟩


end SymPlGH.Paper.Section14Composite
