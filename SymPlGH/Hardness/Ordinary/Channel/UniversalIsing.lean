module

public import SymPlGH.Hardness.Ordinary.Channel.Universal
public import SymPlGH.Problem.NonnegativeConstantDiagonalForm

/-!
# The stabilised binary of the universal case is a positive cube

Section 33, universal case: a positive definite, entrywise positive
binary `R` of a factor with constant diagonal `d`, whose lift lies in the
nonnegative class of Liu and Meng, is `d · T(ρ)` in coordinates `α ≃ F₂^e`,
with `0 < ρ_j < 1` (`Factor.exists_cube_of_nonnegativeClass`). The lift
`R ⊗ I_W` has the `W`-classes as support blocks; on one of them the class
gives a positive tensor block `Fin k × F₂^e`; no twins (definiteness) gives
`k = 1`, and definiteness again gives `ρ_j < 1` at every bit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix PlanarHom PlanarHom.Boolean PlanarHom.Structures
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Top : ChannelLevel ι}
variable {α : Type} [Fintype α] [DecidableEq α] (F : Factor Top α)

private theorem posDef_diag {R : Matrix α α ℝ} (pd : RealPosDef R) (a : α) : 0 < R a a := by
  have := pd (Pi.single a 1) (by simp)
  simpa [dotProduct, mulVec, Pi.single_apply] using this

private theorem posDef_rows {R : Matrix α α ℝ} (pd : RealPosDef R) (symm : ∀ x y, R x y = R y x)
    {a b : α} (rows : ∀ x, R a x = R b x) : a = b := by
  by_contra hab
  have hv : (Pi.single a (1 : ℝ) - Pi.single b 1 : α → ℝ) ≠ 0 := by
    intro h
    have := congrFun h a
    simp [hab] at this
  have zero : R *ᵥ (Pi.single a (1 : ℝ) - Pi.single b 1) = 0 := by
    funext x
    have : (R *ᵥ (Pi.single a (1 : ℝ) - Pi.single b 1)) x = R x a - R x b := by
      simp [mulVec, dotProduct, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
    rw [this, symm x a, symm x b, rows x, sub_self, Pi.zero_apply]
  have := pd _ hv
  rw [zero, dotProduct_zero] at this
  exact lt_irrefl _ this

/-- The quadratic form at the difference of two basis vectors. -/
private theorem posDef_pair {R : Matrix α α ℝ} (pd : RealPosDef R) (symm : ∀ x y, R x y = R y x)
    {a b : α} (hab : a ≠ b) : 2 * R a b < R a a + R b b := by
  have hv : (Pi.single a (1 : ℝ) - Pi.single b 1 : α → ℝ) ≠ 0 := by
    intro h
    have := congrFun h a
    simp [hab] at this
  have := pd _ hv
  have e1 : (Pi.single a (1 : ℝ) - Pi.single b 1) ⬝ᵥ (R *ᵥ (Pi.single a (1 : ℝ) - Pi.single b 1)) =
      R a a - R a b - R b a + R b b := by
    simp [dotProduct, mulVec, Pi.single_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e1, symm b a] at this
  linarith

/-- **The stabilised binary is a positive cube.** -/
theorem Factor.exists_cube_of_nonnegativeClass [Nonempty α] (R : Matrix α α ℝ)
    (symm : ∀ x y, R x y = R y x) (pd : RealPosDef R) (pos : ∀ a b, 0 < R a b)
    (d : ℝ) (diag : ∀ a, R a a = d) (classified : NonnegativeClass (F.lift R)) :
    ∃ (e : ℕ) (φ : α ≃ Cube e) (ρ : Fin e → ℝ), (∀ j, 0 < ρ j ∧ ρ j < 1) ∧
      ∀ a b, R a b = d * tensor ρ (φ a) (φ b) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hd : 0 < d := diag a₀ ▸ posDef_diag pd a₀
  have liftDiag : ∀ y, F.lift R y y = d := fun y => by rw [F.lift_apply, ite_eq_left rfl, diag]
  obtain ⟨t, block, -, cross, blocks⟩ :=
    SymPlGH.TwoSorted.nonnegativeClass_uniformPositiveTensor_of_constantDiagonal _ d hd liftDiag classified
  obtain ⟨w₀⟩ := (inferInstance : Nonempty F.W)
  let emb (a : α) : ι := F.form.φ.symm (a, w₀)
  have embRead (a : α) : F.form.φ (emb a) = (a, w₀) := F.form.φ.apply_symm_apply _
  let r := block (emb a₀)
  have liftEmb (a b : α) : F.lift R (emb a) (emb b) = R a b := by
    rw [F.lift_apply, embRead, embRead, ite_eq_left rfl]
  have inBlock (a : α) : block (emb a) = r := by
    by_contra h
    have := cross _ _ (Ne.symm h)
    rw [liftEmb] at this
    exact (pos a₀ a).ne' this
  obtain ⟨k, e, hk, ρ, hρ, chart, read⟩ := blocks r
  let ι' (a : α) : {v // block v = r} := ⟨emb a, inBlock a⟩
  let c (a : α) : Cube e := (chart (ι' a)).2
  have Rread (a b : α) : R a b = d * tensor ρ (c a) (c b) := by
    rw [← liftEmb]; exact read (ι' a) (ι' b)
  have cinj : Function.Injective c := by
    intro a b hab
    apply posDef_rows pd symm
    intro x
    rw [Rread, Rread, hab]
  have ι'surj : Function.Surjective ι' := by
    rintro ⟨v, hv⟩
    have hW : (F.form.φ v).2 = w₀ := by
      by_contra hne
      have hzero := F.lift_apply R (emb a₀) v
      rw [embRead, ite_eq_right (Ne.symm hne)] at hzero
      have hpos := read (ι' a₀) ⟨v, hv⟩
      change F.lift R (emb a₀) v = _ at hpos
      rw [hzero] at hpos
      exact (mul_pos hd (tensor_pos hρ _ _)).ne' hpos.symm
    refine ⟨(F.form.φ v).1, Subtype.ext ?_⟩
    change F.form.φ.symm ((F.form.φ v).1, w₀) = v
    rw [← hW]
    exact F.form.φ.symm_apply_apply v
  have csurj : Function.Surjective c := by
    intro z
    obtain ⟨a, ha⟩ := ι'surj (chart.symm (⟨0, hk⟩, z))
    refine ⟨a, ?_⟩
    change (chart (ι' a)).2 = z
    rw [ha, Equiv.apply_symm_apply]
  let φ := Equiv.ofBijective c ⟨cinj, csurj⟩
  refine ⟨e, φ, ρ, fun j => ⟨hρ j, ?_⟩, Rread⟩
  obtain ⟨b, hb⟩ := csurj (Function.update (c a₀) j (!(c a₀ j)))
  have hab : a₀ ≠ b := by
    intro h
    have := congrFun hb j
    rw [← h] at this
    simp at this
  have flip : tensor ρ (c a₀) (c b) = ρ j := by
    first | rw [hb, tensor, Finset.prod_eq_single j] | (rw [hb, tensor]; dsimp only; rw [Finset.prod_eq_single j])
    · simp only [Function.update_self]
      cases c a₀ j <;> simp [Boolean.W]
    · intro i _ hij
      simp [Function.update_of_ne hij]
    · simp
  have key := posDef_pair pd symm hab
  rw [Rread a₀ b, flip, diag, diag] at key
  nlinarith

end SymPlGH.Hardness.Ordinary.Channel
