module

public import SymPlGH.Paper.Section14PlusDiscFamilyAfterDef

/-! # Carrying the history of a pairing into its input disc -/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Paper.Section14Record

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool}
    {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}

local notation "𝓔" => List (List Step × List W × (List Step × ℕ × π))

theorem InsRoute.under {G F : Disc W A} {p : List Step} {n m : ℕ} {Ea E : 𝓔}
    (hr : InsRoute K G n p F m) (X : List W) (k : List Step × ℕ × π)
    (hu : ∀ e ∈ Ea, UnderE p e E) :
    ∀ e ∈ insEL K isDisc splitAt cutAt F m X k Ea,
      UnderE p e (insEL K isDisc splitAt cutAt G n X k E) := by
  intro e he
  simp only [insEL, List.mem_cons, List.mem_flatMap] at he
  rcases he with rfl | ⟨e1, he1, he⟩
  · refine ⟨(G.insNew K n X, X, k), List.mem_cons_self, ?_, rfl, rfl⟩
    simp [hr.insNew X]
  · obtain ⟨e0, he0, h1, h2, h3⟩ := hu e1 he1
    have hE : insEnt K isDisc splitAt cutAt G n X e0 =
        prefG p (insEnt K isDisc splitAt cutAt F m X e1) := by
      rw [← insEnt_normE, normE_of_underE h1 h2 h3, insEnt_route hr X, insEnt_normE]
    refine ⟨(p ++ e.1, e.2), ?_, by simp, rfl, rfl⟩
    simp only [insEL, List.mem_cons, List.mem_flatMap]
    exact Or.inr ⟨e0, he0, by rw [hE]; exact List.mem_map.mpr ⟨e, he, rfl⟩⟩

theorem tensorσ_refl (n : ℕ) : tensorσ n n id id = id := by
  funext j
  simp only [tensorσ, id_eq]
  split <;> omega

theorem tensorσ_shift_tail (w n u : ℕ) (σ : ℕ → ℕ) :
    tensorσ u u id (insShift n w ∘ σ) = insShift (n + u) w ∘ tensorσ u u id σ := by
  funext j
  simp only [Function.comp_apply, tensorσ, id_eq, insShift]
  split_ifs <;> omega

/-- Interior placements in a pairing with empty left remainder pass the
entire paired block. The child history has the actual shifted positions. -/
theorem DiscInnerE.pair {d : Disc W A} {Y R : List W} {pp : A} {E Ea : 𝓔}
    (hv : (Disc.pairing d [] Y R pp).Valid K)
    (hu : ∀ e ∈ Ea, UnderE [.compL] e E) :
    ∀ {F : Disc W A} {E' : 𝓔} {σ : ℕ → ℕ},
      DiscInnerE K isDisc splitAt cutAt (.pairing d [] Y R pp) E F E' σ →
      ∃ D R' Ea', F = .pairing D [] Y R' pp ∧
        DiscAfterE K isDisc splitAt cutAt (2 * Y.length) d Ea D Ea' (tensorσ (2 * Y.length) (2 * Y.length) id σ) ∧
        ∀ e ∈ Ea', UnderE [.compL] e E'
  | _, _, _, .refl _ _ => by
    refine ⟨d, R, Ea, rfl, ?_, hu⟩
    rw [tensorσ_refl]; exact .refl _ _
  | _, _, _, .cup n X k hi hp h0 hn hX => by
    have hv' := hi.toE.toAt.valid hv
    obtain ⟨D, R', E₁, rfl, hD, hE⟩ := DiscInnerE.pair hv hu hi
    have h1 := Nat.not_le.mpr hn
    have hr : InsRoute K (.pairing D [] Y R' pp) n [.compL] D (n + 2 * Y.length) :=
      .pairingR h0 h1 (by simpa using h0) .here
    obtain ⟨hpD, -, -⟩ := hr.placeable hv' hp hn.le
    have hnD : n + 2 * Y.length < (D.front K).length := by
      rw [Disc.Valid] at hv'
      rw [hv'.2.1]
      simp only [Disc.front, List.length_append, List.length_nil, len_dualStr] at hn ⊢
      omega
    refine ⟨D.insertCup K (n + 2 * Y.length) X, R'.take n ++ (X ++ dualStr K X) ++ R'.drop n,
      insEL K isDisc splitAt cutAt D (n + 2 * Y.length) X k E₁, ?_, ?_, hr.under X k hE⟩
    · simp [Disc.insertCup, h0, h1]
    · rw [tensorσ_shift_tail]
      exact .cup _ _ _ hD hpD (by omega) hnD hX


end SymPlGH.Paper.Section14Composite
