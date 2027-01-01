module

public import SymPlGH.Source.Permutation.PermutationMarkedOrbitReflect
public import SymPlGH.Source.Permutation.PermutationFreshSwapFold

/-!
# Orbit reflection along an injective permutation embedding

An injective map that commutes with two finite permutations preserves
and reflects their orbit relation. Surjectivity is unnecessary: the
image is automatically closed under every forward iterate.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open Equiv Equiv.Perm

/-- A transposition commutes with an injective embedding when both
targets are embedded. -/
theorem swap_embed
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (embed : α → β) (hinjective : Function.Injective embed)
    (first second point : α) :
    swap (embed first) (embed second) (embed point) =
      embed (swap first second point) := by
  by_cases hfirst : point = first
  · subst point
    simp
  by_cases hsecond : point = second
  · subst point
    simp
  have hfirstEmbed : embed point ≠ embed first :=
    fun heq => hfirst (hinjective heq)
  have hsecondEmbed : embed point ≠ embed second :=
    fun heq => hsecond (hinjective heq)
  rw [swap_apply_of_ne_of_ne hfirstEmbed hsecondEmbed,
    swap_apply_of_ne_of_ne hfirst hsecond]

/-- Output-swap folds preserve an injective permutation embedding
when each target pair is mapped through that embedding. -/
theorem swapFoldFrom_map_semiconjugacy
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (source : Equiv.Perm α) (target : Equiv.Perm β)
    (embed : α → β) (hinjective : Function.Injective embed)
    (hstep : ∀ point, target (embed point) = embed (source point))
    (packet : List (α × α)) (point : α) :
    swapFoldFrom target
        (packet.map fun pair => (embed pair.1, embed pair.2))
        (embed point) =
      embed (swapFoldFrom source packet point) := by
  induction packet generalizing source target with
  | nil => exact hstep point
  | cons pair rest ih =>
      have hnext : ∀ x,
          (swap (embed pair.1) (embed pair.2) * target)
            (embed x) =
          embed ((swap pair.1 pair.2 * source) x) := by
        intro x
        rw [Equiv.Perm.mul_apply, hstep, Equiv.Perm.mul_apply]
        exact swap_embed embed hinjective pair.1 pair.2 (source x)
      change swapFoldFrom
          (swap (embed pair.1) (embed pair.2) * target)
          (rest.map fun item => (embed item.1, embed item.2))
          (embed point) =
        embed (swapFoldFrom (swap pair.1 pair.2 * source) rest point)
      exact ih _ _ hnext

/-- An injective semiconjugacy preserves and reflects lying on the same cycle. -/
theorem sameCycle_iff_of_injective_semiconjugacy
    {α β : Type*} [Finite α] [Finite β]
    (source : Equiv.Perm α) (target : Equiv.Perm β)
    (embed : α → β) (hinjective : Function.Injective embed)
    (hstep : ∀ point, target (embed point) = embed (source point))
    (first second : α) :
    target.SameCycle (embed first) (embed second) ↔
      source.SameCycle first second := by
  have hpow : ∀ count : ℕ, ∀ point : α,
      (target ^ count) (embed point) =
        embed ((source ^ count) point) := by
    intro count
    induction count with
    | zero => intro point; rfl
    | succ count ih =>
        intro point
        rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep,
          pow_succ', Equiv.Perm.mul_apply]
  constructor
  · intro hcycle
    obtain ⟨count, hcount⟩ := hcycle.exists_nat_pow_eq
    have hsource : (source ^ count) first = second :=
      hinjective ((hpow count first).symm.trans hcount)
    exact ⟨(count : ℤ), by
      simpa only [zpow_natCast] using hsource⟩
  · intro hcycle
    obtain ⟨count, hcount⟩ := hcycle.exists_nat_pow_eq
    exact ⟨(count : ℤ), by
      simpa only [zpow_natCast, hpow, hcount]⟩

end SymPlGH.Source.Permutation
