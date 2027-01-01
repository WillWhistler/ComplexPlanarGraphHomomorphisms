module

public import SymPlGH.Evaluation.Ordinary.FermionicPalette

/-!
# A letter with unitary cups on both sides has one left label over every right label

Lemma 17.8 (`R_w` is an actual unitary from the unit onto `L_wbar ⊗ L_w`, and `L_w` is
invertible), Lemma 17.16 (over each right unit `x` the line has one one-dimensional arrow fibre; for an
invertible simple `L` and each right label `b`, `F'(L)_(*,b)` is one dimensional) and Theorem 17.23 (the
restricted cups are unitary, so `tau` is a permutation of `J_0`).

In a regular fibre a generated map `f : X → Y` with `f† f = 1` and `f f† = 1` reads as a unitary on
every block, so `X` and `Y` have fibres of equal dimension at every pair of labels
(`RegularFibre.card_eq_of_unitaryMap`). The tensor structure `J` is unitary, so the fibre of `X ⊗ Y`
at `(a, c)` has dimension `Σ_b dim X_(a,b) · dim Y_(b,c)` (`RegularFibre.card_tensor_word`).

Let a letter `ℓ` have unitary cups `1 → ℓ ⊗ ℓ'` and `1 → ℓ' ⊗ ℓ`. The unit fibre is `k^{J₀}`, so the
label-count matrices `M(a, b) = dim ℓ_(a,b)` and `M'(a, b) = dim ℓ'_(a,b)` satisfy `M M' = I = M' M`
over the natural numbers. A matrix of natural numbers with an inverse of natural numbers has exactly
one entry `1` in each column and zeros elsewhere (`exists_unique_column_of_mul_eq_one`): `ℓ` has a
one-dimensional fibre over every right label, at exactly one left label
(`RegularFibre.line_dim_of_cups`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word
open scoped Matrix

/-- **A matrix of natural numbers with an inverse of natural numbers is a permutation matrix**: each
column has exactly one entry `1` and zeros elsewhere. -/
theorem exists_unique_column_of_mul_eq_one {J : Type*} [Fintype J] [DecidableEq J] (M M' : J → J → ℕ)
    (h : ∀ a c, ∑ m, M a m * M' m c = if a = c then 1 else 0)
    (h' : ∀ a c, ∑ m, M' a m * M m c = if a = c then 1 else 0) (b : J) :
    ∃! a, M a b = 1 ∧ ∀ a', a' ≠ a → M a' b = 0 := by
  have hb : ∑ m, M' b m * M m b = 1 := by simpa using h' b b
  obtain ⟨a₀, -, ha₀⟩ : ∃ a₀ ∈ Finset.univ, M' b a₀ * M a₀ b ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hb]; exact one_ne_zero)
  have hle : M' b a₀ * M a₀ b ≤ 1 :=
    hb ▸ Finset.single_le_sum (f := fun m => M' b m * M m b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a₀)
  have hone : M' b a₀ * M a₀ b = 1 := by omega
  obtain ⟨hM', hM⟩ := mul_eq_one.mp hone
  have hzero : ∀ a', a' ≠ a₀ → M a' b = 0 := by
    intro a' ne
    have hs : ∑ m, M a' m * M' m a₀ = 0 := by simpa [ne] using h a' a₀
    have hterm := (Finset.sum_eq_zero_iff.mp hs) b (Finset.mem_univ b)
    rw [hM', mul_one] at hterm
    exact hterm
  refine ⟨a₀, ⟨hM, hzero⟩, fun a ha => ?_⟩
  by_contra ne
  have := hzero a ne
  rw [ha.1] at this
  exact one_ne_zero this

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFibre F J₀)

/-- **A unitary generated map reads as a unitary on every block.** -/
theorem map_unitary {X Y : Word L} (f : F.homSpan X Y) (h₁ : f.1ᴴ * f.1 = 1) (h₂ : f.1 * f.1ᴴ = 1)
    (a b : J₀) : (R.map f a b)ᴴ * R.map f a b = 1 ∧ R.map f a b * (R.map f a b)ᴴ = 1 := by
  constructor
  · calc (R.map f a b)ᴴ * R.map f a b = R.map ⟨f.1ᴴ, F.adjoint_mem f.2⟩ a b * R.map f a b := by
          rw [R.map_adjoint]
      _ = R.map ⟨f.1ᴴ * f.1, F.comp_mem f.2 (F.adjoint_mem f.2)⟩ a b :=
          (R.map_comp f ⟨f.1ᴴ, F.adjoint_mem f.2⟩ a b).symm
      _ = R.map ⟨1, F.one_mem X⟩ a b := congrArg (fun g => R.map g a b) (Subtype.ext h₁)
      _ = 1 := R.map_one X a b
  · calc R.map f a b * (R.map f a b)ᴴ = R.map f a b * R.map ⟨f.1ᴴ, F.adjoint_mem f.2⟩ a b := by
          rw [R.map_adjoint]
      _ = R.map ⟨f.1 * f.1ᴴ, F.comp_mem (F.adjoint_mem f.2) f.2⟩ a b :=
          (R.map_comp ⟨f.1ᴴ, F.adjoint_mem f.2⟩ f a b).symm
      _ = R.map ⟨1, F.one_mem Y⟩ a b := congrArg (fun g => R.map g a b) (Subtype.ext h₂)
      _ = 1 := R.map_one Y a b

/-- **Words joined by a unitary generated map have fibres of equal dimension.** -/
theorem card_eq_of_unitaryMap {X Y : Word L} (f : F.homSpan X Y) (h₁ : f.1ᴴ * f.1 = 1)
    (h₂ : f.1 * f.1ᴴ = 1) (a b : J₀) : Fintype.card (R.Idx X a b) = Fintype.card (R.Idx Y a b) :=
  (RegularFermionFibre.card_eq_of_unitary (R.map f a b) (R.map_unitary f h₁ h₂ a b).1
    (R.map_unitary f h₁ h₂ a b).2).symm

/-- **The dimension of the fibre of a tensor word** is the sum over the middle label of the products
of the dimensions of the fibres of its factors. -/
theorem card_tensor_word (X Y : Word L) (a c : J₀) :
    Fintype.card (R.Idx (.tensor X Y) a c) =
      ∑ b, Fintype.card (R.Idx X a b) * Fintype.card (R.Idx Y b c) := by
  rw [RegularFermionFibre.card_eq_of_unitary (R.J X Y a c) (R.j_unitary X Y a c).1 (R.j_unitary X Y a c).2,
    Fintype.card_sigma]
  simp only [Fintype.card_prod]

end RegularFibre

end SymPlGH.Evaluation.Ordinary
