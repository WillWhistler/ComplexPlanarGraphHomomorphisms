module

public import SymPlGH.Evaluation.Odd.Chains.PairMidPtRead

/-!
# A map out of the unit into `A A`, `A = W Wᵛ`, read as the exchange of the letters (Lemma 15.17)

See Lemma 15.17.

Through a reading at the points (`PtRead`), if `Ω : 𝟙 → (W Wᵛ)(W Wᵛ)` reads at `(t; a₁ a₂, a₃ a₄)` as
`δ(a₂, e a₃) δ(a₄, e a₁)` for an identification `e` of the coordinates of `W` and `Wᵛ`, then it reads at `(t; Y₁, Y₂)`
as `δ(Y₂, sw Y₁)` with `sw` the exchange of the two letters (`rd_eq_ite_swap_of_pt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace PtRead

variable (K : PtRead C)

/-- The exchange of the two letters of a coordinate of `W Wᵛ` along an identification of their coordinates. -/
abbrev swapPt {W Wv : C} (e : K.ι W ≃ K.ι Wv) (Y : K.ι (W ⊗ Wv)) : K.ι (W ⊗ Wv) :=
  K.pt W Wv (e.symm (K.tens W Wv Y).2) (e (K.tens W Wv Y).1)

/-- **A map out of the unit read letterwise as the nested pairing reads as the exchange.** -/
theorem rd_eq_ite_swap_of_pt {W Wv : C} {Ω : 𝟙_ C ⟶ (W ⊗ Wv) ⊗ (W ⊗ Wv)} (e : K.ι W ≃ K.ι Wv) (o : K.ι (𝟙_ C))
    (t : K.Pt)
    (h : ∀ a₁ a₂ a₃ a₄, K.rd Ω (t, K.pt (W ⊗ Wv) (W ⊗ Wv) (K.pt W Wv a₁ a₂) (K.pt W Wv a₃ a₄)) (t, o) =
      if a₂ = e a₃ ∧ a₄ = e a₁ then 1 else 0) (Y₁ Y₂ : K.ι (W ⊗ Wv)) :
    K.rd Ω (t, K.pt (W ⊗ Wv) (W ⊗ Wv) Y₁ Y₂) (t, o) = if Y₂ = K.swapPt e Y₁ then 1 else 0 := by
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := (K.tens W Wv).symm.surjective Y₁
  obtain ⟨⟨a₃, a₄⟩, rfl⟩ := (K.tens W Wv).symm.surjective Y₂
  refine (h a₁ a₂ a₃ a₄).trans (if_congr ?_ rfl rfl)
  change _ ↔ K.pt W Wv a₃ a₄ =
    K.pt W Wv (e.symm (K.tens W Wv (K.pt W Wv a₁ a₂)).2) (e (K.tens W Wv (K.pt W Wv a₁ a₂)).1)
  rw [K.tens_pt, K.pt_inj]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, Equiv.symm_apply_apply], h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, Equiv.apply_symm_apply], h2⟩

end PtRead

end SymPlGH.Evaluation.Odd.Chains
