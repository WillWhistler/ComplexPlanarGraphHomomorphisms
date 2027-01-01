module

public import SymPlGH.Paper.Section13CoordinatesRule

/-!
# Theorem 13.16 (the coordinate rule)

Let `Λ` be a label wire with label set `I`; its space is identified with `ℂ^I` by its orthonormal
basis `(e_a)`, so that its copying tensor, its vector `1` and its basis vectors are `cpM I`, `onesM I`
and `basisM I a`. A self-passage `P` of `Λ` (`IsSelfPassage`) is a unitary map of `Λ ⊗ Λ` that is a
passage of `Λ` through itself, whose inverse is a passage too (between label wires), with `P² = 1`
and the Yang–Baxter relation.

`coordinate_rule`: if `P` fixes the copying tensor, there is one linear map `Φ` from the diagrams of
the set `I` (in `cp₀`, `1₀`, their adjoints and the exchange `σ₀`) with `j` inputs and `k` outputs
to the linear maps from `Λ^{⊗ j}` to `Λ^{⊗ k}`, for all `j`, `k`, that respects composition,
juxtaposition and adjoints and carries `cp₀` to `cp`, `1₀` to `1` and `σ₀` to `P`. It is
injective and preserves `tr (f^* g)`, so that a linear relation holds among diagrams iff it holds
among their images; its values are linear combinations of realisable maps if the self-passage is
realisable.

`coordinate_rule_basis`: if a basis vector `e_a` is realisable and transparent for the
self-passage, the same holds with the basis vector of `a` among the generators of the diagrams,
carried to `e_a`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Coordinates

open Equiv
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

/-- **A self-passage** of the label wire: a unitary `P` of `Λ ⊗ Λ` with
`P (1 ⊗ x) = x ⊗ 1` and `P (cp^* ⊗ 1) = (1 ⊗ cp^*)(P ⊗ 1)(1 ⊗ P)` (a passage of `Λ` through
itself), whose inverse `P^*` satisfies the same two equations (a passage between label wires),
with `P² = 1` and the Yang–Baxter relation with all three passages equal to `P`. -/
structure IsSelfPassage (P : Mat I 2 2) : Prop where
  unitary : Pᴴ * P = 1
  ones : P * juxt (onesM I) (1 : Mat I 1 1) = juxt (1 : Mat I 1 1) (onesM I)
  copyAdj : P * juxt (cpM I)ᴴ (1 : Mat I 1 1) =
    juxt (1 : Mat I 1 1) (cpM I)ᴴ * juxt P (1 : Mat I 1 1) * juxt (1 : Mat I 1 1) P
  inv_ones : Pᴴ * juxt (onesM I) (1 : Mat I 1 1) = juxt (1 : Mat I 1 1) (onesM I)
  inv_copyAdj : Pᴴ * juxt (cpM I)ᴴ (1 : Mat I 1 1) =
    juxt (1 : Mat I 1 1) (cpM I)ᴴ * juxt Pᴴ (1 : Mat I 1 1) * juxt (1 : Mat I 1 1) Pᴴ
  square : P * P = 1
  braid : juxt P (1 : Mat I 1 1) * juxt (1 : Mat I 1 1) P * juxt P (1 : Mat I 1 1) =
    juxt (1 : Mat I 1 1) P * juxt P (1 : Mat I 1 1) * juxt (1 : Mat I 1 1) P

/-- A self-passage that fixes the copying tensor, with the basis vectors of the labels in `S`
transparent, has the properties (S1)–(S3). -/
theorem IsSelfPassage.isSymmetry {P : Mat I 2 2} (hP : IsSelfPassage P) (hcp : P * cpM I = cpM I)
    {S : Set I} (hS : ∀ a ∈ S, P * juxt (basisM I a) (1 : Mat I 1 1) = juxt (1 : Mat I 1 1) (basisM I a)) :
    IsSymmetry S P where
  square := hP.square
  selfAdjoint := by
    calc Pᴴ = Pᴴ * (P * P) := by rw [hP.square, Matrix.mul_one]
      _ = P := by rw [← Matrix.mul_assoc, hP.unitary, Matrix.one_mul]
  braid := hP.braid
  ones := hP.ones
  copyAdj := hP.copyAdj
  copy := hcp
  basis := hS

/-- The coordinate rule is the only linear map with its properties. -/
theorem existsUnique_isRule {S : Set I} {P : Mat I 2 2} (hP : IsSymmetry S P) :
    ∃! Φ : ∀ j k : ℕ, diagrams I S j k →ₗ[ℂ] Mat I k j, IsRule S P Φ :=
  ⟨rule hP, rule_isRule hP, fun _ hΨ => hΨ.eq_rule hP⟩

/-- The statement of Theorem 13.16 for a set `S` of labels whose basis vectors are among the
generators. -/
def CoordinateRuleStatement (S : Set I) (P : Mat I 2 2) : Prop :=
  ∃ Φ : ∀ j k : ℕ, diagrams I S j k →ₗ[ℂ] Mat I k j,
    IsRule S P Φ ∧ (∀ Ψ, IsRule S P Ψ → Ψ = Φ) ∧
    (∀ j k, Function.Injective (Φ j k)) ∧
    (∀ j k (A B : diagrams I S j k),
      ((Φ j k A)ᴴ * Φ j k B).trace = ((A : Mat I k j)ᴴ * (B : Mat I k j)).trace) ∧
    (∀ j k {ι : Type} (u : Finset ι) (c : ι → ℂ) (A : ι → diagrams I S j k),
      ∑ i ∈ u, c i • (A i : Mat I k j) = 0 ↔ ∑ i ∈ u, c i • Φ j k (A i) = 0) ∧
    (∀ R : RealisableMaps I, R.mem (cpM I) → R.mem (onesM I) → R.mem P →
      (∀ a ∈ S, R.mem (basisM I a)) →
      ∀ j k (A : diagrams I S j k), Φ j k A ∈ Submodule.span ℂ {M : Mat I k j | R.mem M})

theorem coordinateRuleStatement {S : Set I} {P : Mat I 2 2} (hP : IsSymmetry S P) :
    CoordinateRuleStatement S P :=
  ⟨rule hP, rule_isRule hP, fun _ hΨ => hΨ.eq_rule hP, rule_injective hP,
    fun _ _ A B => rule_trace hP A B, fun _ _ _ u c A => rule_relation_iff hP u c A,
    fun R hcp hones hPR hbasis _ _ A => rule_mem_span hP R hcp hones hPR hbasis A⟩

/-- **Theorem 13.16 (the coordinate rule).** Let `P` be a self-passage of a label wire with label
set `I` that fixes the copying tensor. There is one linear map `Φ` from the diagrams of the set `I`
with `j` inputs and `k` outputs to the linear maps from `Λ^{⊗ j}` to `Λ^{⊗ k}`, for all `j` and
`k`, that respects composition, juxtaposition and adjoints and carries `cp₀` to `cp`, `1₀` to `1`
and the exchange `σ₀` to `P`. It is injective and preserves `tr (f^* g)`, so that a linear relation
holds among diagrams iff it holds among their images; its values are linear combinations of
realisable maps if the self-passage is realisable. -/
theorem coordinate_rule {P : Mat I 2 2} (hP : IsSelfPassage P) (hcp : P * cpM I = cpM I) :
    CoordinateRuleStatement (∅ : Set I) P :=
  coordinateRuleStatement (hP.isSymmetry hcp (fun _ h => absurd h (Set.notMem_empty _)))

/-- **Theorem 13.16, with a basis vector among the generators.** If the basis vector `e_a` is
transparent for the self-passage, `P (e_a ⊗ v) = v ⊗ e_a` for all `v`, the same holds with the
basis vector of `a` among the generators of the diagrams, carried to `e_a`; the values are linear
combinations of realisable maps if moreover `e_a` is realisable. -/
theorem coordinate_rule_basis {P : Mat I 2 2} (hP : IsSelfPassage P) (hcp : P * cpM I = cpM I)
    (a : I) (ha : P * juxt (basisM I a) (1 : Mat I 1 1) = juxt (1 : Mat I 1 1) (basisM I a)) :
    CoordinateRuleStatement ({a} : Set I) P :=
  coordinateRuleStatement (hP.isSymmetry hcp (fun b hb => by rw [Set.mem_singleton_iff.mp hb]; exact ha))

end SymPlGH.Paper.Coordinates
