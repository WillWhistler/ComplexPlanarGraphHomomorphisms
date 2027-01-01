module

public import SymPlGH.Evaluation.Odd.Record.FineCutRange

/-!
# The laws of the comparison code on the carriers without their scales (Lemma 15.17)

See Lemma 15.17.

The product of the comparison code is `d_B k²` times the product between the range projections, and its unit
`k′² / d_B` times the pair of host units; the two scales multiply to `(k k′)² = 1`. So the unit and associativity
laws of the comparison code hold without the scales:

* `FineCut.jScale_mul`: the product of the two scales is `1`; `FineCut.jMulScale_ne_zero`;
* `FineCut.cUnitPair_mulRaw`, `FineCut.mulRaw_cUnitPair`: the pair of host units is a two-sided unit of the product
  on the range;
* `FineCut.cPairMulRaw_assoc`: the product between the range projections is associative;
* the same with the compressed product (`…T`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

section Scales

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C]

/-- Scalars pass through a right whiskering followed by a map. -/
theorem whiskerRight_smul_comp {E X Y Z : C} (u : E ⟶ Y) (m : Y ⊗ X ⟶ Z) (a b : ℂ) :
    ((a • u) ▷ X) ≫ (b • m) = (b * a) • ((u ▷ X) ≫ m) := by
  rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp, smul_smul]

/-- Scalars pass through a left whiskering followed by a map. -/
theorem whiskerLeft_smul_comp {E X Y Z : C} (u : E ⟶ Y) (m : X ⊗ Y ⟶ Z) (a b : ℂ) :
    (X ◁ (a • u)) ≫ (b • m) = (b * a) • ((X ◁ u) ≫ m) := by
  rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp, smul_smul]

/-- Both sides of the associativity law of a scaled product carry the square of the scale. -/
theorem assoc_smul {X : C} (m : X ⊗ X ⟶ X) (b : ℂ) :
    ((b • m) ▷ X) ≫ (b • m) = (b * b) • ((m ▷ X) ≫ m) ∧
      (α_ X X X).hom ≫ (X ◁ (b • m)) ≫ (b • m) = (b * b) • ((α_ X X X).hom ≫ (X ◁ m) ≫ m) := by
  constructor
  · rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp, smul_smul]
  · rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
      smul_smul]

end Scales

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- The product between the range projections, on the carriers. -/
abbrev cJMulR : (c.cHost ⊗ c.cHost) ⊗ (c.cHost ⊗ c.cHost) ⟶ c.cHost ⊗ c.cHost :=
  (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRaw ≫ c.cJRange

/-- The two scales of the comparison code multiply to `1`. -/
theorem jScale_mul :
    ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) * (c.vacuum.k' ^ 2 * ((c.vacuum.V.dB : ℂ))⁻¹) = 1 := by
  have hk : (c.vacuum.k : ℂ) * c.vacuum.k' = 1 := c.vacuum.k_mul
  have hd := c.vacuum_dB_ne_zero
  calc ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) * (c.vacuum.k' ^ 2 * ((c.vacuum.V.dB : ℂ))⁻¹)
      = ((c.vacuum.k : ℂ) * c.vacuum.k') ^ 2 * ((c.vacuum.V.dB : ℂ) * ((c.vacuum.V.dB : ℂ))⁻¹) := by ring
    _ = 1 := by rw [hk, mul_inv_cancel₀ hd, one_pow, one_mul]

/-- The scale `d_B k²` of the product of the comparison code is nonzero. -/
theorem jMulScale_ne_zero : (c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2 ≠ 0 := by
  intro h
  have := c.jScale_mul
  rw [h, zero_mul] at this
  exact zero_ne_one this

/-- **The pair of host units is a left unit of the product on the range**, on the carriers. -/
theorem cUnitPair_mulRaw :
    (λ_ (c.cHost ⊗ c.cHost)).inv ≫ (c.cUnitPair ▷ (c.cHost ⊗ c.cHost)) ≫ c.cJMulR = c.cJRange := by
  have h := c.cJUnit_mul
  rw [FineCut.cJUnit, FineCut.cJMul] at h
  erw [whiskerRight_smul_comp, Linear.comp_smul, c.jScale_mul, one_smul] at h
  exact h

/-- **The pair of host units is a right unit of the product on the range**, on the carriers. -/
theorem mulRaw_cUnitPair :
    (ρ_ (c.cHost ⊗ c.cHost)).inv ≫ ((c.cHost ⊗ c.cHost) ◁ c.cUnitPair) ≫ c.cJMulR = c.cJRange := by
  have h := c.mul_cJUnit
  rw [FineCut.cJUnit, FineCut.cJMul] at h
  erw [whiskerLeft_smul_comp, Linear.comp_smul, c.jScale_mul, one_smul] at h
  exact h

/-- **The product between the range projections is associative**, on the carriers. -/
theorem cPairMulRaw_assoc :
    (c.cJMulR ▷ (c.cHost ⊗ c.cHost)) ≫ c.cJMulR =
      (α_ (c.cHost ⊗ c.cHost) (c.cHost ⊗ c.cHost) (c.cHost ⊗ c.cHost)).hom ≫ ((c.cHost ⊗ c.cHost) ◁ c.cJMulR) ≫
        c.cJMulR := by
  have h := c.cJMul_assoc
  rw [FineCut.cJMul, (assoc_smul _ _).1, (assoc_smul _ _).2] at h
  exact smul_right_injective _ (mul_ne_zero c.jMulScale_ne_zero c.jMulScale_ne_zero) h

/-- On the range, the product between the range projections is the compressed one. -/
theorem cJMulR_eq_T : c.cJMulR = (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫ c.cJRange := by
  rw [FineCut.cJMulR, ← Category.assoc, ← Category.assoc, c.cJRange_pairMulRawT]

end FineCut

end SymPlGH.Evaluation.Odd.Fine
