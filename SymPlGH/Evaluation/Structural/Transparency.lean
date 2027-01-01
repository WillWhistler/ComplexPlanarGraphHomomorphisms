module

public import SymPlGH.Evaluation.Structural.Rails

/-!
# Transparency of the code

See Lemma 17.6 and Theorem 17.5: for transparency the double pass around a pair fixes the cup. Its
end-rail factor is two-anchor with coefficients in `D`, so it commutes on that rail with every `X ∈ D`; applied
to the cup with that insertion it fixes the vectors `vec(Xᵗ)`, which span `K`.

The double passage `D' = c_(C,V) c_(V,C) = R₁₂ R₂₃ R₂₃ R₁₂` factors as `G M₁₂` with
`G = R₁₂ M₂₃ R₁₂*`, `M = R²`. The input from item 2 is `TwoAnchorRail3`: the third-rail
coefficients of `G` lie in `D` (Theorem 17.5 for the anchored unitary `G`, host rail 3, ancilla
rails 1, 2 marked `η ⊗ η`). So `D'` commutes on the third rail with every matrix `Y` commuting with
`D` (`doublePass_rail3`) and fixes `V ⊗ (1 ⊗ Y) ω` (`doublePass_cols`); the vectors of the code are
of this form since `Dᵗ = D`, so `D'` fixes `V ⊗ K` (`code_transparent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Structural

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames Matrix
open scoped Matrix Kronecker

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- The pair crossing as a product of rail four-cycles, reassociated. -/
theorem pairCross_eq : pairCross D PK =
    rail12 (fourCycle D) * rail23 (fourCycle D) * ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) := by
  rw [mul_ofEquiv]
  ext ⟨y, a₁, a₂⟩ ⟨⟨b₁, b₂⟩, y₀⟩
  rw [pairCross_apply]
  simp only [submatrix_apply, id, Equiv.prodAssoc_apply, Matrix.mul_apply, Fintype.sum_prod_type, rail12,
    rail23, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  conv_rhs => rw [Finset.sum_eq_single b₁ (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single a₂ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- The strand crossing as a product of rail four-cycles, reassociated. -/
theorem strandCross_eq : strandCross D PK =
    ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)).symm * rail23 (fourCycle D) * rail12 (fourCycle D) := by
  rw [ofEquiv_mul]
  ext ⟨⟨a₁, a₂⟩, e'⟩ ⟨e, b₁, b₂⟩
  rw [strandCross_apply]
  simp only [submatrix_apply, id, Equiv.prodAssoc_symm_apply, Equiv.symm_symm,
    Equiv.prodAssoc_apply, Matrix.mul_apply, Fintype.sum_prod_type, rail12, rail23, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul]
  conv_rhs => rw [Finset.sum_eq_single a₁ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single b₂ (fun b _ hb => by simp [hb]) (by simp)]
  simp [mul_comm]

/-- The end-rail factor `G = R₁₂ M₂₃ R₁₂*` of the double passage, `M = R²` Lemma 17.6. -/
def endRailFactor : Matrix (Fin n × (Fin n × Fin n)) (Fin n × (Fin n × Fin n)) ℂ :=
  rail12 (fourCycle D) * rail23 (fourCycle D * fourCycle D) * rail12 (fourCycle D)ᴴ

/-- `D' = c_(C,V) c_(V,C) = G M₁₂` Lemma 17.6. -/
theorem doublePass_eq : pairCross D PK * strandCross D PK =
    endRailFactor D * rail12 (fourCycle D * fourCycle D) := by
  rw [pairCross_eq, strandCross_eq, endRailFactor]
  have e : ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *
      ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)).symm = 1 := by
    rw [ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl]
  calc rail12 (fourCycle D) * rail23 (fourCycle D) * ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *
        (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)).symm * rail23 (fourCycle D) * rail12 (fourCycle D))
      = rail12 (fourCycle D) * (rail23 (fourCycle D) * rail23 (fourCycle D)) * rail12 (fourCycle D) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (ofEquiv _) (ofEquiv _), e, Matrix.one_mul]
    _ = _ := by
        rw [rail23_mul, Matrix.mul_assoc _ (rail12 (fourCycle D)ᴴ), rail12_mul,
          ← Matrix.mul_assoc (fourCycle D)ᴴ, fourCycle_unitary, Matrix.one_mul]

variable (C : CodeAtoms (Fin n))

/-- **Item 2 at the end-rail factor** (Theorem 17.5 for the anchored unitary `G`): its third-rail
coefficients lie in the code `D`. -/
def EndRailCoefficients : Prop := ∀ u v, rail3Coef (endRailFactor D) u v ∈ C.code

/-- Elements of the code commute. -/
theorem code_comm {X Z : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ C.code) (hZ : Z ∈ C.code) :
    X * Z = Z * X := by
  have expand : ∀ {X Z : Matrix (Fin n) (Fin n) ℂ}, X ∈ C.code → Z ∈ C.code →
      X * Z = ∑ a, (C.coef X a * C.coef Z a) • C.P a := by
    intro X Z hX hZ
    calc X * Z = X * (Z * ∑ a, C.P a) := by rw [C.total, Matrix.mul_one]
      _ = ∑ a, X * (Z * C.P a) := by rw [Matrix.mul_sum, Matrix.mul_sum]
      _ = _ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [(C.coefficient_mul_atom hZ a).1, Matrix.mul_smul, (C.coefficient_mul_atom hX a).1,
          smul_smul, mul_comm]
  rw [expand hX hZ, expand hZ hX]
  exact Finset.sum_congr rfl fun a _ => by rw [mul_comm]

/-- `rail3 Y` is `1 ⊗ₖ (1 ⊗ₖ Y)`. -/
theorem rail3_eq (Y : Matrix (Fin n) (Fin n) ℂ) :
    rail3 Y = (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Y) := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> simp [rail3, kroneckerMap_apply, Matrix.one_apply, h1, h2]

/-- `rail3 Y` applied to `v ⊗ w` is `v ⊗ ((1 ⊗ₖ Y) w)`. -/
theorem tensorVec_rail3 (v : Fin n → ℂ) (w : Fin n × Fin n → ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    tensorVec v (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Y) *ᵥ w) = rail3 Y *ᵥ tensorVec v w := by
  rw [rail3_eq, kronecker_mulVec_tensorVec, one_mulVec]

/-- The double passage of the strand past the pair fixes the tensor of a vector with the cup. -/
theorem doublePass_cup (v : Fin n → ℂ) :
    (pairCross D PK * strandCross D PK) *ᵥ tensorVec v cupVec = tensorVec v cupVec := by
  rw [← mulVec_mulVec, cable_cup, crossing_cup]

/-- The double passage commutes on the third rail with every matrix commuting with the code. -/
theorem doublePass_rail3 (coef : EndRailCoefficients D C) {Y : Matrix (Fin n) (Fin n) ℂ}
    (hY : ∀ X ∈ C.code, X * Y = Y * X) :
    (pairCross D PK * strandCross D PK) * rail3 Y = rail3 Y * (pairCross D PK * strandCross D PK) := by
  rw [doublePass_eq, Matrix.mul_assoc, rail12_rail3_comm, ← Matrix.mul_assoc,
    commute_rail3 _ _ (fun u v => hY _ (coef u v)), Matrix.mul_assoc]

/-- The vector `(x, z) ↦ Y z x` of a matrix is `(1 ⊗ Y) ω`. -/
theorem vec_eq_cup (Y : Matrix (Fin n) (Fin n) ℂ) :
    (fun p : Fin n × Fin n => Y p.2 p.1) = ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Y) *ᵥ cupVec := by
  funext ⟨x, z⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, cupVec]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- **Transparency on the vectors of the commutant** (Lemma 17.6 and Theorem 17.5): the double passage of
a strand around the pair is the identity on `V ⊗ (1 ⊗ Y) ω` for every `Y` commuting with the code, hence on
`V ⊗ B` for every matrix `B` whose columns are such vectors. -/
theorem doublePass_cols (coef : EndRailCoefficients D C) {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Matrix (Fin n × Fin n) ι ℂ)
    (hB : ∀ i, ∀ X ∈ C.code, X * Matrix.of (fun x z => B (z, x) i) = Matrix.of (fun x z => B (z, x) i) * X) :
    (pairCross D PK * strandCross D PK) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ B) =
      (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ B := by
  set Dp := pairCross D PK * strandCross D PK with hDp
  have col : ∀ (v : Fin n → ℂ) (i : ι), Dp *ᵥ tensorVec v (fun p => B p i) = tensorVec v (fun p => B p i) := by
    intro v i
    have e : (fun p : Fin n × Fin n => B p i) =
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Matrix.of (fun x z => B (z, x) i)) *ᵥ cupVec := by
      have e := vec_eq_cup (Matrix.of fun x z => B (z, x) i)
      simp only [Matrix.of_apply, Prod.mk.eta] at e
      exact e
    rw [e, tensorVec_rail3, mulVec_mulVec, doublePass_rail3 D PK C coef (hB i), ← mulVec_mulVec,
      doublePass_cup]
  ext q ⟨y, i⟩
  have h := congrFun (col (Pi.single y 1) i) q
  have lhs : (Dp * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ B)) q (y, i) =
      (Dp *ᵥ tensorVec (Pi.single y 1) (fun p => B p i)) q := by
    simp only [Matrix.mul_apply, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply, tensorVec, Pi.single_apply]
  rw [lhs, h]
  simp only [tensorVec, kroneckerMap_apply, Matrix.one_apply, Pi.single_apply]

/-- **Transparency** (Lemma 17.6 and Theorem 17.5): the double passage of a strand around the
pair is the identity on `V ⊗ K`. -/
theorem code_transparent (coef : EndRailCoefficients D C) (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) :
    (pairCross D (codePK C) * strandCross D (codePK C)) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C) =
      (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C := by
  have cols : ∀ a, Matrix.of (fun x z => codeIso C (z, x) a) = ((Real.sqrt C.d : ℂ))⁻¹ • (C.P a)ᵀ := by
    intro a; ext x z
    simp [codeIso, div_eq_inv_mul]
  set Dp := pairCross D (codePK C) * strandCross D (codePK C) with hDp
  have mat : Dp * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codeIso C) = (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codeIso C :=
    doublePass_cols D (codePK C) C coef (codeIso C) fun a X hX => by
      rw [cols, Matrix.mul_smul, Matrix.smul_mul, code_comm C hX (transpose a)]
  rw [codePK, ← Matrix.one_mul (1 : Matrix (Fin n) (Fin n) ℂ), mul_kronecker_mul,
    ← Matrix.mul_assoc, mat]

end SymPlGH.Evaluation.Structural
