module

public import SymPlGH.Paper.GadgetsBipartite
public import SymPlGH.Paper.OpeningPeriod
public import SymPlGH.Paper.Statement.LiftTransport

/-!
# The conjugate edge and the column equality path of a periodic lift at any period

For a twinned Hadamard block over the algebraic numbers, a period of the block
(`TwinnedHadamardBlock.IsPeriod`) is exactly a period of its periodic lift at
any complex embedding (`TwinnedHadamardBlock.isPeriod_toPeriodicLift_iff`).

For a periodic lift `P` of a block `B` and any period `g` of `P`
(`PeriodicLift.IsPeriod`), not only the full period:

* `g - 1` parallel edges carry the complex conjugate of every entry of the
  double table, times `c ^ (g - 1) / c̄` (`sorted_doubleTable_conj_at`);
* the equality path between two column terminals, through a row vertex, with
  the conjugate edge at the second, has the value
  `c ^ g l θ' y θ' y' ^ (g - 1) [b y = b y']` (`sorted_colPath_value_at`), the
  column companion of `sorted_rowPath_value_at`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.OpeningPeriod

open SymPlGH.Paper SymPlGH.FiniteType SymPlGH.Assembly
open scoped BigOperators

/-- **A period of a twinned Hadamard block is a period of its periodic lift**
at any complex embedding, and conversely. -/
theorem _root_.SymPlGH.Paper.TwinnedHadamardBlock.isPeriod_toPeriodicLift_iff {l r : ℕ}
    {B : Fin l → Fin r → PlanarCounting.Statement.Qbar} (T : TwinnedHadamardBlock B)
    (φ : PlanarCounting.Statement.Qbar →+* ℂ) (ℓ : ℕ) :
    (T.toPeriodicLift φ).IsPeriod ℓ ↔ T.IsPeriod ℓ := by
  constructor
  · intro h
    exact ⟨h.pos, h.even,
      fun x => φ.injective (by rw [map_pow, map_one]; exact h.rowPhase_pow x),
      fun y => φ.injective (by rw [map_pow, map_one]; exact h.colPhase_pow y),
      fun a b => φ.injective (by rw [map_pow, map_one]; exact h.core_pow a b)⟩
  · intro h
    exact ⟨h.pos, h.even,
      fun x => by show φ _ ^ ℓ = 1; rw [← map_pow, h.rowPhase_pow, map_one],
      fun y => by show φ _ ^ ℓ = 1; rw [← map_pow, h.colPhase_pow, map_one],
      fun a b => by
        show φ (T.core a b) ^ ℓ = 1
        rw [← map_pow, h.core_pow a b, map_one]⟩

variable {l r : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {B : Fin l → Fin r → K}
  (P : PeriodicLift fun x y => ι (B x y)) {g : ℕ} (hg : P.IsPeriod g)

include hg

/-- **The conjugate edge at any period**: every entry of the double table,
read in `ℂ`, raised to the power `g - 1` is `c ^ (g - 1) / c̄` times its complex
conjugate, the zero entries included. -/
theorem sorted_doubleTable_conj_at (u v : Fin l ⊕ Fin r) :
    ι (doubleTable (Matrix.of B) u v ^ (g - 1)) =
      (P.scale ^ (g - 1) / star P.scale) * star (ι (doubleTable (Matrix.of B) u v)) := by
  have hp := hg.pos
  have h1 : g - 1 ≠ 0 := by have := hg.two_le; omega
  have hs : star P.scale ≠ 0 := star_ne_zero.mpr P.scale_ne_zero
  have hstar : ∀ z : ℂ, z ^ g = 1 → z ^ (g - 1) = star z := fun z hz =>
    (star_eq_pow_pred_of_torsion hp hz).symm
  have entry : ∀ x y, ι (B x y) ^ (g - 1) =
      P.scale ^ (g - 1) / star P.scale * star (ι (B x y)) := by
    intro x y
    rw [P.entry, mul_pow, mul_pow, mul_pow, hstar _ (hg.rowPhase_pow x),
      hstar _ (hg.colPhase_pow y), hstar _ (hg.core_pow _ _), star_mul', star_mul', star_mul']
    field_simp
  rcases u with x | y <;> rcases v with x' | y'
  · simp [doubleTable, Matrix.fromBlocks_apply₁₁, zero_pow h1]
  · simpa [doubleTable, Matrix.fromBlocks_apply₁₂] using entry x y'
  · simpa [doubleTable, Matrix.fromBlocks_apply₂₁] using entry x' y
  · simp [doubleTable, Matrix.fromBlocks_apply₂₂, zero_pow h1]

/-- **The column equality path at any period**, through a row vertex: one
edge at the column `y`, `g - 1` parallel edges at the column `y'`; it
identifies column classes, with the phases of its ends. -/
theorem sorted_colPath_value_at (y y' : Fin r) :
    ι (∑ x, B x y * B x y' ^ (g - 1)) =
      P.scale ^ g * (l : ℂ) * P.colPhase y * P.colPhase y' ^ (g - 1) *
        if P.colClass y = P.colClass y' then 1 else 0 := by
  have hp := hg.pos
  have hstar : ∀ z : ℂ, z ^ g = 1 → z ^ (g - 1) = star z := fun z hz =>
    (star_eq_pow_pred_of_torsion hp hz).symm
  have hterm : ∀ x, ι (B x y * B x y' ^ (g - 1)) =
      P.scale ^ g * P.colPhase y * P.colPhase y' ^ (g - 1) *
        (star (P.core (P.rowClass x) (P.colClass y')) * P.core (P.rowClass x) (P.colClass y)) := by
    intro x
    rw [map_mul, map_pow, P.entry, P.entry, mul_pow, mul_pow, mul_pow,
      hstar _ (hg.core_pow _ _)]
    have hs : P.scale ^ g = P.scale * P.scale ^ (g - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hm : P.rowPhase x * P.rowPhase x ^ (g - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hp, hg.rowPhase_pow]
    rw [hs]
    linear_combination (P.scale * P.colPhase y * P.core (P.rowClass x) (P.colClass y) *
      (P.scale ^ (g - 1) * P.colPhase y' ^ (g - 1) *
        star (P.core (P.rowClass x) (P.colClass y')))) * hm
  rw [map_sum, Finset.sum_congr rfl fun x _ => hterm x, ← Finset.mul_sum]
  rw [P.sum_rowClass (fun a => star (P.core a (P.colClass y')) * P.core a (P.colClass y)),
    P.core_orthogonal_col, nsmul_eq_mul, sorted_card_row ι P]
  by_cases h : P.colClass y = P.colClass y'
  · rw [ite_eq_left h.symm, ite_eq_left h]; ring
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]; simp

end SymPlGH.Paper.OpeningPeriod
