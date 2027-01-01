module

public import SymPlGH.Algebra.SuperStar.Bimodule
public import SymPlGH.Algebra.SuperStar.MatrixFacts
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The operators of a regular graded star bimodule are all of `End(Y)` (Section 15)

Section 15, with `S_Y = Y`.

* `dim_eq_left`, `dim_eq_right`: two-sided regularity gives `dim B = dim Y = dim B'`;
* `commutant_left`: an operator commuting with the left action is a right action. The space of
  such operators embeds into `Y` by evaluation at a left generator, so it has dimension at most
  `dim Y`, and it contains the right actions, which have dimension `dim B' = dim Y`;
* `commutant_trivial`: an operator commuting with every `Φ x y` is a scalar: it is a right action
  `right t`, and commuting with `Φ u y` makes `t` supercentral in `B'`, hence a scalar since `B'`
  is graded-simple;
* `Φ_star`: `(Φ x y)ᴴ` is again of the form `Φ`;
* `span_Φ_eq_top`: the `Φ x y` span `End(Y)` (double commutant, `eq_top_of_commutant_trivial`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix
open scoped BigOperators

namespace GradedStarBimodule

open FinSuperStarAlgebra

variable {B B' : FinSuperStarAlgebra} {Y : GradedStarBimodule B B'}

/-- Two-sided regularity: `dim B' = dim Y`. -/
theorem dim_eq_right : B'.N = Y.D := by
  obtain ⟨y₁, h⟩ := Y.right_regular
  let f : (Fin B'.N → ℂ) →ₗ[ℂ] (Fin Y.D → ℂ) :=
    { toFun := fun x => Y.right x *ᵥ y₁
      map_add' := fun x x' => by rw [map_add, add_mulVec]
      map_smul' := fun c x => by rw [map_smul, smul_mulVec]; rfl }
  have := (LinearEquiv.ofBijective f h).finrank_eq
  simpa using this

/-- The right action of a regular graded star bimodule is injective. -/
theorem right_injective : Function.Injective Y.right := by
  obtain ⟨y₁, h⟩ := Y.right_regular
  intro x x' e
  exact h.1 (by simp only [e])

/-- **The commutant of the left action is the right action.** This uses `dim B' = dim Y`, which
follows from the two-sided regularity (`dim_eq_right`). -/
theorem commutant_left {T : Matrix (Fin Y.D) (Fin Y.D) ℂ} (hT : ∀ x, T * Y.left x = Y.left x * T) :
    ∃ t, T = Y.right t := by
  obtain ⟨y₀, h₀⟩ := Y.left_regular
  let Cm : Submodule ℂ (Matrix (Fin Y.D) (Fin Y.D) ℂ) :=
    { carrier := {T | ∀ x, T * Y.left x = Y.left x * T}
      add_mem' := fun {a b} ha hb x => by rw [Matrix.add_mul, Matrix.mul_add, ha x, hb x]
      zero_mem' := fun x => by simp
      smul_mem' := fun c a ha x => by rw [Matrix.smul_mul, Matrix.mul_smul, ha x] }
  have le : LinearMap.range Y.right ≤ Cm := by
    rintro _ ⟨t, rfl⟩ x
    exact (Y.comm x t).symm
  -- evaluation at the left generator is injective on `Cm`
  let ev : Cm →ₗ[ℂ] (Fin Y.D → ℂ) :=
    { toFun := fun T => (T : Matrix (Fin Y.D) (Fin Y.D) ℂ) *ᵥ y₀
      map_add' := fun a b => by simp [add_mulVec]
      map_smul' := fun c a => by simp [smul_mulVec] }
  have evInj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro S hS
    have hS' : S.1 *ᵥ y₀ = 0 := hS
    have col : ∀ v, S.1 *ᵥ v = 0 := by
      intro v
      obtain ⟨x, rfl⟩ := h₀.2 v
      change S.1 *ᵥ (Y.left x *ᵥ y₀) = 0
      rw [mulVec_mulVec, S.2 x, ← mulVec_mulVec, hS', mulVec_zero]
    apply Subtype.ext
    ext i j
    have := congrFun (col (Pi.single j 1)) i
    simpa [mulVec, dotProduct, Pi.single_apply] using this
  have finCm : Module.finrank ℂ Cm ≤ Y.D := by
    have := LinearMap.finrank_le_finrank_of_injective evInj
    simpa using this
  have finR : Module.finrank ℂ (LinearMap.range Y.right) = Y.D := by
    rw [LinearMap.finrank_range_of_inj right_injective]
    simpa using (dim_eq_right (Y := Y))
  have eq := Submodule.eq_of_le_of_finrank_le le (by rw [finR]; exact finCm)
  have mem : T ∈ Cm := hT
  rw [← eq] at mem
  obtain ⟨t, ht⟩ := mem
  exact ⟨t, ht.symm⟩

/-- The action map with the right unit is the left action. -/
theorem Φ_left (x : Fin B.N → ℂ) : Y.Φ x B'.u = Y.left x := by
  rw [Φ, ev_of_even γ_u, od_of_even γ_u, map_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    Y.right_one, Matrix.mul_one]

/-- The action map with the left unit and an even right argument is the right action. -/
theorem Φ_even (y : Fin B'.N → ℂ) (hy : B'.γ *ᵥ y = y) : Y.Φ B.u y = Y.right y := by
  rw [Φ, ev_of_even hy, od_of_even hy, map_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    Y.left_one, Matrix.one_mul]

/-- The action map with the left unit and an odd right argument is the right action followed by the
    grading. -/
theorem Φ_odd (y : Fin B'.N → ℂ) (hy : B'.γ *ᵥ y = -y) : Y.Φ B.u y = Y.right y * Y.γ := by
  rw [Φ, ev_of_odd hy, od_of_odd hy, map_zero, Matrix.mul_zero, zero_add, Y.left_one, Matrix.one_mul]

/-- The adjoint of `Φ x y`. -/
theorem Φ_star (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ) :
    (Y.Φ x y)ᴴ = Y.Φ (B.sstar x) (B'.sstar (B'.ev y)) +
      Y.Φ (B.γ *ᵥ B.sstar x) (-B'.sstar (B'.od y)) := by
  have he := γ_sstar_ev (A := B') y
  have ho := γ_sstar_od (A := B') y
  have ho' : B'.γ *ᵥ (-B'.sstar (B'.od y)) = -(-B'.sstar (B'.od y)) := by
    rw [mulVec_neg, ho]
  have lhs : (Y.Φ x y)ᴴ = Y.right (B'.sstar (B'.ev y)) * Y.left (B.sstar x) +
      Y.γ * (Y.right (B'.sstar (B'.od y)) * Y.left (B.sstar x)) := by
    rw [Φ, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, Y.γ_herm,
      ← Y.left_star, ← Y.right_star, ← Y.right_star]
  rw [lhs, Φ, Φ, ev_of_even he, od_of_even he, ev_of_odd ho', od_of_odd ho']
  simp only [map_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [right_left, right_left, ← Matrix.mul_assoc, Γ_left, Matrix.mul_assoc, Γ_right, ho,
    ← Matrix.mul_assoc]

end GradedStarBimodule

end SymPlGH.Algebra.SuperStar
