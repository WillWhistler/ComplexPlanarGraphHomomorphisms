module

public import SymPlGH.Paper.OfficialGadgets

/-!
# Condition F is finiteness of the rays of the period palette

`finite_rays_of_conditionFAt` (in `ConditionF`) reads Condition F at a side as
finiteness of the rays of the library gadgets of the period palette. Conversely
every gadget of the matrix at the period, with two terminals on that side, is a
library gadget with the same value (`officialGadget`), so finitely many rays give
Condition F (`conditionFAt_of_finite_rays`). Together: `conditionFAt_iff`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.TwoSorted
open scoped BigOperators Classical

/-- Vectors on one ray over a subfield have images on one line. -/
theorem span_map_eq_of_projectiveRay_eq {K K' X : Type*} [Field K] [Field K'] (ι : K →+* K')
    {a b : X → K} (h : SymPlGH.projectiveRay K a = SymPlGH.projectiveRay K b) :
    Submodule.span K' {fun x => ι (a x)} = Submodule.span K' {fun x => ι (b x)} := by
  obtain ⟨c, hc⟩ := (SymPlGH.projectiveRay_eq_iff K a b).1 h
  have : (fun x => ι (b x)) = ι c • fun x => ι (a x) := by
    rw [← hc]; funext x; simp [Units.smul_def]
  rw [this, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ ((map_ne_zero ι).2 c.ne_zero))]

/-- **Finitely many rays of the library gadgets of the period palette with two
terminals on a side give Condition F at that side.** -/
theorem conditionFAt_of_finite_rays {a b : ℕ} (F : ExactFieldPresentation) (B : Fin a → Fin b → F.K)
    {N : ℕ} (hN : 0 < N) (side : Bool)
    (finite : (ResidueBoundaryGadget.rays (periodPalette F B hN) (fun _ : Fin 2 => side)).Finite) :
    ConditionFAt (Matrix.of fun x y => F.intoQbar (B x y)) N (if side then 1 else 0) := by
  let R := periodPalette F B hN
  let ι := F.intoQbar
  let Φ : Submodule F.K ((Fin 2 → Fin a ⊕ Fin b) → F.K) →
      Submodule Qbar ((Fin 2 → Fin a ⊕ Fin b) → Qbar) := fun L =>
    if h : ∃ T, SymPlGH.projectiveRay F.K T = L then
      Submodule.span Qbar {fun x => ι (h.choose x)} else ⊥
  refine ((finite.image Φ).insert ⊥).subset ?_
  rintro _ ⟨f, ⟨V, E, _, _, G, ⟨dr⟩, sort, neutral, rfl⟩, rfl⟩
  by_cases bip : ∀ e, fullSort (fun _ : Fin 2 => side) sort (G.src e) ≠
      fullSort (fun _ : Fin 2 => side) sort (G.dst e)
  · let H := officialGadget R bip dr (fun _ => []) (fun _ => [])
      (fun v _ => by
        show 0 % N = vertexDegree G (.inr v) % N
        rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd (neutral v)])
      (fun v _ => by
        show 0 % N = vertexDegree G (.inr v) % N
        rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd (neutral v)])
    have value : blockGadgetValue (Matrix.of fun x y => F.intoQbar (B x y)) G
        (Sum.elim (fun _ : Fin 2 => if side then 1 else 0) sort) = fun c => ι (H.tensor c) := by
      funext c
      have t := officialGadget_tensor R bip dr (fun _ => []) (fun _ => [])
        (fun v _ => by
          show 0 % N = vertexDegree G (.inr v) % N
          rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd (neutral v)])
        (fun v _ => by
          show 0 % N = vertexDegree G (.inr v) % N
          rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd (neutral v)]) c
      have w1 : (fun (v : V) (u : Fin a ⊕ Fin b) => (noFieldsPresentation F B).field.intoQbar
          (officialWeight (P := noFieldsPresentation F B) (fun _ => []) (fun _ => []) v u)) =
          fun _ _ => 1 := by
        funext v u; rcases u with x | y <;> simp [officialWeight]
      rw [w1, blockWeightedGadgetValue_one] at t
      exact t.symm
    rw [value]
    by_cases zero : H.tensor = 0
    · left
      have : (fun c => ι (H.tensor c)) = 0 := by rw [zero]; funext c; simp
      show Submodule.span Qbar {_} = ⊥
      rw [this, Submodule.span_singleton_eq_bot.mpr rfl]
    · right
      refine ⟨SymPlGH.projectiveRay F.K H.tensor, ⟨H, zero, rfl⟩, ?_⟩
      have h : ∃ T, SymPlGH.projectiveRay F.K T = SymPlGH.projectiveRay F.K H.tensor := ⟨_, rfl⟩
      simp only [Φ, dite_eq_left h]
      exact span_map_eq_of_projectiveRay_eq ι h.choose_spec
  · push Not at bip
    obtain ⟨e, he⟩ := bip
    left
    have : blockGadgetValue (Matrix.of fun x y => F.intoQbar (B x y)) G
        (Sum.elim (fun _ : Fin 2 => if side then 1 else 0) sort) = 0 := by
      rw [← blockWeightedGadgetValue_one]
      exact blockWeightedGadgetValue_eq_zero _ G _ _ e he
    show Submodule.span Qbar {_} = ⊥
    rw [this, Submodule.span_singleton_eq_bot.mpr rfl]

/-- **Condition F at a side is finiteness of the rays of the library gadgets of
the period palette with two terminals on that side.** -/
theorem conditionFAt_iff {a b : ℕ} (F : ExactFieldPresentation) (B : Fin a → Fin b → F.K)
    {N : ℕ} (hN : 0 < N) (side : Bool) :
    ConditionFAt (Matrix.of fun x y => F.intoQbar (B x y)) N (if side then 1 else 0) ↔
      (ResidueBoundaryGadget.rays (periodPalette F B hN) (fun _ : Fin 2 => side)).Finite :=
  ⟨finite_rays_of_conditionFAt F B hN side, conditionFAt_of_finite_rays F B hN side⟩

end SymPlGH.Paper
