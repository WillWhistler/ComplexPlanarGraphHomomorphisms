module

public import SymPlGH.Decision.Compile.Bal.OrdPal.PaletteSlots

/-!
# The odd sort encoded in `A A` by the presenting isometry

Theorem 43.4 (the encoding `J_f x =
T^* vec(x f^*)/‖f‖`). In the class chart the encoding of the odd sort in two letters of the carrier is the
presenting isometry `j` (`oddIso`) at the classes of the colours, divided by the gauge (`oddEncJ`):
`J_{(y₁,y₂),y} = j_{(E y₁, E y₂), E y} Γ(y)⁻¹`.

* The charts of `A` on the two letters of `J` give the encoding of a letter `X` (`oddEncJ_chart`): the chart of
  `A` is the relabelling `E`, so `J` read in the charts of `A` is `litEnc` on `X`.
* `J` is an isometry when the gauge is unimodular (`oddEncJ_iso`, from `oddIso_isometry`): the identity (I1) of
  the certificate with `κ⁻¹ = 1`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

open SymPlGH.Decision.Diagram SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Parity SymPlGH.Decision.Compile
open scoped BigOperators

variable {n : ℕ} (T : TriangleData n) (φ : Fin n → ℂ) {Col : Type} [Fintype Col] [DecidableEq Col] [ColNum Col]
  [Nonempty Col] (E : Col ≃ Fin n) (Γ : Col → ℂ)

local notation "q" => Fintype.card Col

/-- The entries of the encoding of `X` in `A A` on colour lists. -/
def oddEncT : List Col → List Col → ℂ
  | [y₁, y₂], [y] => oddIso T φ (E y₁, E y₂) (E y) * (Γ y)⁻¹
  | _, _ => 0

/-- **The encoding of the odd sort in `A A`** (E267): `J_{(y₁,y₂),y} = j_{(E y₁, E y₂), E y} Γ(y)⁻¹`. -/
def oddEncJ : FM := flat (C := Col) 2 1 (oddEncT T φ E Γ)

/-- The odd encoding matrix `oddEncJ` is boxed at `q² × q`. -/
theorem boxed_oddEncJ : Boxed (q * q) q (oddEncJ T φ E Γ) :=
  (boxed_flat 2 1 _).mono (sq q) (pow_one q)

/-- The odd encoding matrix at the pair `(y₁, y₂)` and the colour `y` is the odd isomorphism entry
    divided by the gauge `Γ y`. -/
theorem oddEncJ_apply (y₁ y₂ y : Col) :
    oddEncJ T φ E Γ (idx [y₁, y₂]) (idx [y]) = oddIso T φ (E y₁, E y₂) (E y) * (Γ y)⁻¹ :=
  flat_apply_idx _ _ _ rfl rfl

/-- The chart of `A` at a class is the relabelling of the colours. -/
theorem litEnc_false (h : Fin n) (y : Col) : litEnc T φ E Γ false h y = if y = E.symm h then 1 else 0 := by
  simp only [litEnc, chart, Matrix.one_apply, Bool.false_eq_true, ↓reduceIte, mul_one]
  exact if_congr (by rw [Equiv.eq_symm_apply]; exact eq_comm) rfl rfl

/-- **(I1) at the presenting isometry**: `J^† J = 1` for a unimodular gauge. -/
theorem oddEncJ_iso (hφ : ∑ b, star (φ b) * φ b = 1) (hΓ : ∀ y, star (Γ y) * Γ y = 1) :
    fmul q (q * q) q (fadj (q * q) q (oddEncJ T φ E Γ)) (oddEncJ T φ E Γ) = fid q := by
  have h := fmul_flat (C := Col) 1 2 1 (fun y x => star (oddEncT T φ E Γ x y)) (oddEncT T φ E Γ)
  rw [← fadj_flat] at h
  simp only [pow_one, sq] at h
  rw [show oddEncJ T φ E Γ = flat (C := Col) 2 1 (oddEncT T φ E Γ) from rfl, h,
    show fid q = fid (q ^ 1) by rw [pow_one], fid_flat]
  refine flat_congr fun y x hy hx => ?_
  obtain ⟨a, rfl⟩ : ∃ a, y = [a] := by
    match y, hy with
    | [a], _ => exact ⟨a, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b, x = [b] := by
    match x, hx with
    | [b], _ => exact ⟨b, rfl⟩
  simp only [lsum_succ, lsum_zero, oddEncT]
  have hiso := congrFun (congrFun (oddIso_isometry T hφ) (E a)) (E b)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type] at hiso
  have hre : ∑ c : Col, ∑ d : Col, star (oddIso T φ (E c, E d) (E a) * (Γ a)⁻¹) *
      (oddIso T φ (E c, E d) (E b) * (Γ b)⁻¹) = (star (Γ a)⁻¹ * (Γ b)⁻¹) *
        ∑ p₁ : Fin n, ∑ p₂ : Fin n, star (oddIso T φ (p₁, p₂) (E a)) * oddIso T φ (p₁, p₂) (E b) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv E _ _ fun c => ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv E _ _ fun d => ?_
    rw [star_mul']
    ring
  rw [hre, hiso]
  by_cases hab : a = b
  · rw [hab, ite_eq_left rfl, ite_eq_left rfl, mul_one, star_inv₀, ← mul_inv, hΓ b, inv_one]
  · rw [ite_eq_right (E.injective.ne hab), ite_eq_right fun h => hab (List.cons.inj h).1, mul_zero]

end SymPlGH.Decision.Compile.Bal.OrdPal
