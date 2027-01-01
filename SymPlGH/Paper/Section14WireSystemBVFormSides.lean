module

public import SymPlGH.Paper.Section14WireSystemBVFormMaps

/-!
# Bending and unbending a base vector (Lemma 14.20, the two sides)

For a map `J : 𝕹 → 𝕐` commuting with the passages `A_{zx}` of a colour through `𝕐` and `B_{zx}` through `𝕹`, the
bent vector `J^♭ = (J ⊗ 1)(cup of 𝕹)` on `𝕐 𝕹^∨`, with the entries `J^♭(μ, g) = J(μ, g)`, is transparent to that
colour (`baseBendVec_transparent`). For a map `j : 𝕹' → 𝕐 𝕹^∨` commuting with the passages of a colour, the unbent map
`(1 ⊗ pairing)(j ⊗ 1) : 𝕹' 𝕹 → 𝕐`, with the entries `(μ, (g', g)) ↦ j((μ, g), g')`, commutes with the passages of that
colour through `𝕐` and through `𝕹' 𝕹` (`unbent_comm`). Both identities use of the passage through `𝕹` only the
relations of an array of orthogonal projections with sum `1` in every row and column.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.StepsSystemBV

open Matrix SymPlGH.Paper.StepsSquareRange
open scoped Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y X Z : Type} [Fintype Y] [DecidableEq Y] [Fintype X]
  [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- The bent vector of a map `J : 𝕹 → 𝕐`, on `𝕐 𝕹^∨`. -/
def baseBendVec (J : Matrix Y X ℂ) : Y × X → ℂ := fun p => J p.1 p.2

/-- The unbent map of `j : 𝕹' → 𝕐 𝕹^∨`, from `𝕹' 𝕹` to `𝕐`. -/
def unbent (j : Matrix (Y × X) Z ℂ) : Matrix Y (Z × X) ℂ := Matrix.of fun μ p => j (μ, p.2) p.1

/-- **The bent vector is transparent** to the colour whose passages commute with `J`. -/
theorem baseBendVec_transparent {A : ι → ι → Matrix Y Y ℂ} {B : ι → ι → Matrix X X ℂ} (hB : PassageArray B)
    {J : Matrix Y X ℂ} (hc : ∀ z x, A z x * J = J * B z x) (z x : ι) :
    (∑ x₁, A x₁ x ⊗ₖ (B x₁ z)ᵀ) *ᵥ baseBendVec J = if z = x then baseBendVec J else 0 := by
  have key : ∀ x₁, (A x₁ x ⊗ₖ (B x₁ z)ᵀ) *ᵥ baseBendVec J = baseBendVec (J * (B x₁ x * B x₁ z)) := by
    intro x₁
    funext ⟨μ, g⟩
    rw [← Matrix.mul_assoc, ← hc x₁ x]
    simp only [baseBendVec, mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, transpose_apply,
      Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun ν _ => ?_
    ring
  have hs : ∑ x₁, B x₁ x * B x₁ z = if z = x then 1 else 0 := by
    simp only [hB.row]
    by_cases h : z = x
    · subst h; simp only [if_true]; exact hB.colSum z
    · rw [if_neg h]; simp [Ne.symm h]
  rw [Matrix.sum_mulVec]
  simp only [key]
  have e : (∑ x₁, baseBendVec (J * (B x₁ x * B x₁ z))) = baseBendVec (J * ∑ x₁, (B x₁ x * B x₁ z)) := by
    funext p
    simp [baseBendVec, Finset.sum_apply, Matrix.mul_sum, Matrix.sum_apply]
  rw [e, hs]
  split_ifs
  · rw [Matrix.mul_one]
  · funext p; simp [baseBendVec]

theorem sum_pull3 {M : Type} [AddCommMonoid M] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → M) : ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

theorem sum_pull5 {M : Type} [AddCommMonoid M] {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] (F : α → β → γ → δ → ε → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e = ∑ c, ∑ d, ∑ e, ∑ a, ∑ b, F a b c d e := by
  rw [sum_pull3 (fun a b c => ∑ d, ∑ e, F a b c d e)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_pull3 (fun a b d => ∑ e, F a b c d e)]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact sum_pull3 (fun a b e => F a b c d e)

theorem sum_rows_mul {B : ι → ι → Matrix X X ℂ} (hB : PassageArray B) (x₂ z : ι) :
    ∑ x₁, B x₂ x₁ * B z x₁ = if x₂ = z then 1 else 0 := by
  simp only [hB.col]
  by_cases h : x₂ = z
  · subst h; simp only [if_true]; exact hB.rowSum x₂
  · rw [if_neg h]; simp [h]

/-- **The unbent map commutes with the passages** of the colour whose passages commute with `j`. -/
theorem unbent_comm {A : ι → ι → Matrix Y Y ℂ} {B : ι → ι → Matrix X X ℂ} {Cm : ι → ι → Matrix Z Z ℂ}
    (hB : PassageArray B) {j : Matrix (Y × X) Z ℂ}
    (hc : ∀ z x, (∑ x₁, A x₁ x ⊗ₖ (B x₁ z)ᵀ) * j = j * Cm z x) (z x : ι) :
    A z x * unbent j = unbent j * ∑ x₁, Cm x₁ x ⊗ₖ B z x₁ := by
  have h1 : ∀ x₁ μ h' g', (j * Cm x₁ x) (μ, h') g' =
      ∑ x₂, ∑ ν, ∑ h'', A x₂ x μ ν * B x₂ x₁ h'' h' * j (ν, h'') g' := by
    intro x₁ μ h' g'
    rw [← hc x₁ x]
    simp only [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, kronecker_apply, transpose_apply,
      Finset.sum_mul]
    rw [StepsBaseVectorMap.jsum3_rev]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h2 : ∀ x₂ h'' h, ∑ x₁, ∑ h', B x₂ x₁ h'' h' * B z x₁ h' h = if x₂ = z ∧ h'' = h then 1 else 0 := by
    intro x₂ h'' h
    have e := congrFun (congrFun (sum_rows_mul hB x₂ z) h'') h
    simp only [Matrix.sum_apply, Matrix.mul_apply] at e
    rw [e]
    by_cases hx : x₂ = z <;> by_cases hh : h'' = h <;> simp [hx, hh, Matrix.one_apply]
  ext μ ⟨g', h⟩
  symm
  calc (unbent j * ∑ x₁, Cm x₁ x ⊗ₖ B z x₁) μ (g', h)
      = ∑ x₁, ∑ h', (j * Cm x₁ x) (μ, h') g' * B z x₁ h' h := by
        simp only [unbent, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, kronecker_apply,
          Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
        rw [StepsBaseVectorMap.jsum3_rev]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    _ = ∑ x₂, ∑ ν, ∑ h'', A x₂ x μ ν * j (ν, h'') g' * ∑ x₁, ∑ h', B x₂ x₁ h'' h' * B z x₁ h' h := by
        simp only [h1, Finset.sum_mul, Finset.mul_sum]
        rw [sum_pull5]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = (A z x * unbent j) μ (g', h) := by
        simp only [h2, mul_ite, mul_one, mul_zero, ite_and]
        simp [Finset.sum_ite_eq', unbent, Matrix.mul_apply]

section Bank

open SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.StepsEntranceBoxes

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **The bent vector of a realisable map is realisable.** -/
theorem baseBendVec_realisable [Nonempty X] (FN : ChargedWire D X) (Wy : ChargedWire D Y) {J : Matrix Y X ℂ} {e : ℂ}
    (he : e ≠ 0) (hJ : RealisableC FN Wy (e • J)) : RealisableVector (prodC Wy FN.dual) (baseBendVec J) := by
  have cup := FN.cupS_holds
  have Pj := RealisableC.prod hJ (realisableC_id FN.dual)
  have h := D.residuePalette.currentCodeMapBank_series (by convert FN.matrices.iso) cup Pj
  refine ⟨e, he, ?_⟩
  convert h using 1
  ext ⟨μ, g⟩ u
  simp only [Matrix.of_apply, baseBendVec, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, coordinateCupColumn]
  simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- The cup of `𝕹^∨ 𝕹` is realisable. -/
theorem cupDual_holds [Nonempty X] (FN : ChargedWire D X) :
    (coordinateCupColumn : Matrix (X × X) Unit ℂ) ∈ D.residuePalette.currentCodeMapBank Fin.elim0
      (prodC FN.dual FN).word Fin.elim0 (prodC FN.dual FN).cur emptyPacketChart (prodC FN.dual FN).chart := by
  have cup0 := FN.dual.cupS_holds
  have h := D.residuePalette.currentCodeMapBank_series (by
      rw [FN.dual.matrices.iso]
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) cup0
    (RealisableC.prod (realisableC_id FN.dual) (realisableC_dualDual FN))
  rw [one_kronecker_one, Matrix.one_mul] at h
  exact h

/-- **The unbent map of a realisable map is realisable.** -/
theorem unbaseBendVec_realisable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
    [Nonempty X] (FN : ChargedWire D X) (FN' : ChargedWire D Z) (Wy : ChargedWire D Y) {j : Matrix (Y × X) Z ℂ}
    {e : ℂ} (hj : RealisableC FN' (prodC Wy FN.dual) (e • j)) :
    RealisableC (prodC FN' FN) Wy (e • unbent j) := by
  have P1 := RealisableC.prod hj (realisableC_id FN)
  have A1 := realisableC_assocR Wy FN.dual FN
  have I2 : RealisableC Wy (prodC Wy (prodC FN.dual FN))
      (Matrix.of fun (o : Y × (X × X)) (μ : Y) => if o.1 = μ then coordinateCupColumn o.2 () else 0) :=
    StepsWeightChannel.insertRight_current Wy.unit (ψ := fun p => coordinateCupColumn p ()) (cupDual_holds FN)
  have Cap := D.residuePalette.currentCodeMapBank_adjoint c.mirror c.edge c.left c.right c.conjugate c.compatible I2
  have T := RealisableC.comp (RealisableC.comp P1 A1) Cap
  convert T using 1
  ext μ ⟨g', g⟩
  simp only [unbent, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, Matrix.one_apply, conjTranspose_apply, perm, Matrix.submatrix_apply,
    Equiv.prodAssoc_symm_apply, coordinateCupColumn, id]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite, ite_mul]

end Bank

end SymPlGH.Paper.StepsSystemBV
