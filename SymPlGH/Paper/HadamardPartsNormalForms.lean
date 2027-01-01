module

public import SymPlGH.Paper.HadamardPartsFactors
public import SymPlGH.Paper.Choices.TwoForms
public import SymPlGH.Paper.NormalForm.HardnessBipartitePositive
public import SymPlGH.Paper.NormalForm.TypesBlock

/-!
# Lemma 3.2(ii): every Hadamard part of one normal form is a Hadamard part of every other

Let `A` be a nonbipartite or a bipartite block of algebraic numbers, with two normal forms `F`
and `F'`. Every Hadamard part of `F` is, after a bijection of its indices on each side, a
Hadamard part of `F'` (`NormalForm.lemma_3_2_ii`, `BipartiteNormalForm.lemma_3_2_ii`): the
bijection is the one by which the indices of the colours change from `F` to `F'`, the matrix is
the same, and only its phases are multiplied by roots of unity that depend on the index. In
particular, any two Hadamard parts of two normal forms of `A` have the same type
(`NormalForm.lemma_3_2_ii_type`, `BipartiteNormalForm.lemma_3_2_ii_type`).

The proof follows Section 47. The combinatorial part of the theorem on what a block determines
(the bit vectors change by a permutation and translations, the indices by bijections, and the
partition of each side by magnitudes is the same) is read off the complex images of the two
forms. Then `PartsTwoForms.exists_partData` gives roots of unity `γ`, `γ'` with
`H(a, a') = γ_a γ'_{a'} H̃(α a, α' a')`, the same vanishing degrees, and multipliers related by
`ε̃_{α a}(d) = β_d γ_a^d ε_a(d)`. A Hadamard part `c ψ_x ψ'_y H(a_x, a_y)` of `F` is then
`c (ψ_x γ_{a_x}) (ψ'_y γ'_{a_y}) H̃(α a_x, α' a_y)`, a Hadamard part of `F'`. For a
nonbipartite block the two sides carry the same data, and a square root of the constant ratio
`γ_a / γ'_a` makes the phases of the two sides equal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Paper
open SymPlGH.Paper.PartsTwoForms SymPlGH.Paper.PartsTwoForms.Bip
open scoped BigOperators

/-- A twinned expansion `T` witnesses that its matrix is a Hadamard part for the multipliers `ε`
and the vanishing degrees `Z`. -/
def PartVia {K C I : Type} [Field K] [Fintype C] [Fintype I] [DecidableEq I] {H : Matrix I I K}
    (ε : I → ℕ → K) (Z : Set ℕ) {D : Matrix C C K} (T : TwinnedExpansion H D) : Prop :=
  ∃ c : ℕ → K, (∀ d, d ∉ Z → c d ≠ 0) ∧ (∀ d ∈ Z, ∀ b, T.powerSum b d = 0) ∧
    ∀ b d, T.powerSum b d = c d * ε b d

/-- A twinned block expansion `T` witnesses that its matrix is a Hadamard part of a bipartite
block, for the multipliers `ε`, `ε'` and the vanishing degrees `Z`, `Z'` of the two sides. -/
def BlockPartVia {K L R I J : Type} [Field K] [Fintype L] [Fintype R] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {H : Matrix I J K} (ε : I → ℕ → K) (ε' : J → ℕ → K)
    (Z Z' : Set ℕ) {B : Matrix L R K} (T : TwinnedBlockExpansion H B) : Prop :=
  ∃ c c' : ℕ → K,
    ((∀ d, d ∉ Z → c d ≠ 0) ∧ (∀ d ∈ Z, ∀ i, T.rowPowerSum i d = 0) ∧
      ∀ i d, T.rowPowerSum i d = c d * ε i d) ∧
    ((∀ d, d ∉ Z' → c' d ≠ 0) ∧ (∀ d ∈ Z', ∀ j, T.colPowerSum j d = 0) ∧
      ∀ j d, T.colPowerSum j d = c' d * ε' j d)

/-- The ratio of two magnitudes of one side of the complex images. -/
theorem magnitude_iff_of_scale {t t' : ℕ} {ρ : Fin t → Qbar} {ρ' : Fin t' → Qbar}
    (hρ : MagnitudesReduced ρ) {X : Type} (k : X → Fin t) (k' : X → Fin t')
    {c : ℂ} {w : ℂ → ℂ} (hc : c ≠ 0) (hw : ∀ v, IsOfFinOrder (w v))
    (h : ∀ x, qbarι (ρ' (k' x)) = w (qbarι (ρ (k x))) / c * qbarι (ρ (k x))) (x x' : X) :
    ρ (k x) = ρ (k x') ↔ ρ' (k' x) = ρ' (k' x') := by
  constructor
  · intro he
    apply qbarι.injective
    rw [h, h, he]
  · intro he
    have e : qbarι (ρ' (k' x)) = qbarι (ρ' (k' x')) := by rw [he]
    rw [h, h] at e
    have hw0 : ∀ v, w v ≠ 0 := fun v => ne_zero_of_isOfFinOrder (hw v)
    have hu0 : qbarι (ρ (k x')) ≠ 0 := (map_ne_zero _).2 (hρ.1 _)
    have hu : qbarι (ρ (k x) / ρ (k x')) = w (qbarι (ρ (k x'))) / w (qbarι (ρ (k x))) := by
      rw [map_div₀]
      have := hw0 (qbarι (ρ (k x)))
      field_simp
      field_simp at e
      linear_combination e
    have hfin : IsOfFinOrder (ρ (k x) / ρ (k x')) := by
      rw [← isOfFinOrder_map_iff qbarι qbarι.injective, hu]
      exact isOfFinOrder_div (hw _) (hw _)
    exact hρ.2 _ _ hfin

namespace BipartiteNormalForm

variable {l r : ℕ} {A : Fin l → Fin r → Qbar}

/-- **Lemma 3.2(ii), bipartite blocks.** Let `F` and `F'` be two bipartite normal forms of one
block of algebraic numbers, and let `α`, `α'` be the bijections by which the indices of the rows
and of the columns change from `F` to `F'`. Every Hadamard part of `F`, given by a twinned
expansion `T` of its Hadamard factor, is a Hadamard part of `F'`, given by a twinned expansion
`T'` of the Hadamard factor of `F'` with the indices of `T` renamed by `α` and `α'`. -/
theorem lemma_3_2_ii (F F' : BipartiteNormalForm A) :
    ∃ α α' : Fin F.order ≃ Fin F'.order, (∀ x, (F'.rowColour x).2.1 = α (F.rowColour x).2.1) ∧
      (∀ y, (F'.colColour y).2.1 = α' (F.colColour y).2.1) ∧
      ∀ {L' R' : Type} [Fintype L'] [Fintype R'] (D : Matrix L' R' Qbar)
        (T : TwinnedBlockExpansion F.hadamard D),
        BlockPartVia F.rowProfileLaw.multiplier F.colProfileLaw.multiplier
          (vanishingDegrees F.rowPhase F.rowMagnitude)
          (vanishingDegrees F.colPhase F.colMagnitude) T →
        ∃ T' : TwinnedBlockExpansion F'.hadamard D, (∀ x, T'.rowIndex x = α (T.rowIndex x)) ∧
          (∀ y, T'.colIndex y = α' (T.colIndex y)) ∧
          BlockPartVia F'.rowProfileLaw.multiplier F'.colProfileLaw.multiplier
            (vanishingDegrees F'.rowPhase F'.rowMagnitude)
            (vanishingDegrees F'.colPhase F'.colMagnitude) T' := by
  let FC := F.map qbarι qbarι.injective
  let FC' := F'.map qbarι qbarι.injective
  obtain ⟨σ, b, b', hb, hb'⟩ := FC.exists_bits_affine FC'
  obtain ⟨α, α', hα, hα'⟩ := FC.exists_index_equiv FC'
  obtain ⟨c, w, γ₀, hc, hw, -, -, hrow⟩ := FC.exists_rowMagnitude_rowPhase FC'
  obtain ⟨c', w', γ₁, hc', hw', -, -, hcol⟩ := FC.exists_colMagnitude_colPhase FC'
  have hmag : ∀ x x', rM F x = rM F x' ↔ rM F' x = rM F' x' :=
    magnitude_iff_of_scale F.rowMagnitude_reduced (fun x => (F.rowColour x).2.2)
      (fun x => (F'.rowColour x).2.2) hc hw (fun x => (hrow x).1)
  have hmag' : ∀ y y', cM F y = cM F y' ↔ cM F' y = cM F' y' :=
    magnitude_iff_of_scale F.colMagnitude_reduced (fun y => (F.colColour y).2.2)
      (fun y => (F'.colColour y).2.2) hc' hw' (fun y => (hcol y).1)
  obtain ⟨γ, γ', hγ, hγ', hH, ⟨hZ, hε⟩, ⟨hW, hν⟩⟩ :=
    exists_partData F F' σ b b' hb hb' α α' hα hα' hmag hmag'
  refine ⟨α, α', hα, hα', fun D T hT => ?_⟩
  obtain ⟨e, e', ⟨he, hZT, hT1⟩, ⟨he', hWT, hT2⟩⟩ := hT
  obtain ⟨T', hi, hj, c₁, c₂, h1, h2⟩ := isBlockHadamardPart_transfer α α' γ γ' hγ hγ' hH hZ hW
    hε hν T he hZT hT1 he' hWT hT2
  exact ⟨T', hi, hj, c₁, c₂, h1, h2⟩

/-- **Lemma 3.2(ii), bipartite blocks, without the expansions**: every Hadamard part of one
bipartite normal form of a block of algebraic numbers is a Hadamard part of every other. -/
theorem isHadamardPartOf_of_isHadamardPartOf (F F' : BipartiteNormalForm A) {L' R' : Type}
    [Fintype L'] [Fintype R'] {D : Matrix L' R' Qbar} (hD : F.IsHadamardPartOf D) :
    F'.IsHadamardPartOf D := by
  obtain ⟨α, α', -, -, h⟩ := lemma_3_2_ii F F'
  obtain ⟨T, hT⟩ := hD
  obtain ⟨T', -, -, hT'⟩ := h D T hT
  exact ⟨T', hT'⟩

/-- **Lemma 3.2(ii), in particular**: any two Hadamard parts of two bipartite normal forms of a
block of algebraic numbers have the same type. -/
theorem lemma_3_2_ii_type (F F' : BipartiteNormalForm A) {L₁ R₁ L₂ R₂ : Type} [Fintype L₁]
    [Fintype R₁] [Fintype L₂] [Fintype R₂] {D : Matrix L₁ R₁ Qbar} {D' : Matrix L₂ R₂ Qbar}
    (hD : F.IsHadamardPartOf D) (hD' : F'.IsHadamardPartOf D') :
    FiniteTypeBlock D ↔ FiniteTypeBlock D' :=
  F'.finiteTypeBlock_iff_of_isHadamardPartOf (isHadamardPartOf_of_isHadamardPartOf F F' hD) hD'

end BipartiteNormalForm

namespace NormalForm

variable {K : Type} [Field K] {X : Type} {A : X → X → K}

/-- A normal form as a bipartite normal form with equal sides. -/
def asBipartite (F : NormalForm A) : BipartiteNormalForm A where
  bits := F.bits
  order := F.order
  rowTwins := F.twins
  colTwins := F.twins
  order_pos := F.order_pos
  rowTwins_pos := F.twins_pos
  colTwins_pos := F.twins_pos
  rowColour := F.colour
  colColour := F.colour
  scale := F.scale
  scale_ne_zero := F.scale_ne_zero
  coupling := F.coupling
  coupling_ne_zero := F.coupling_ne_zero
  coupling_pow_four_ne_one := F.coupling_pow_four_ne_one
  hadamard := F.hadamard
  hadamard_isRootHadamard := F.hadamard_isRootHadamard
  rowMagnitude := F.magnitude
  colMagnitude := F.magnitude
  rowMagnitude_reduced := F.magnitude_reduced
  colMagnitude_reduced := F.magnitude_reduced
  rowPhase := F.phase
  colPhase := F.phase
  rowPhase_root := F.phase_root
  colPhase_root := F.phase_root
  entry := F.entry
  rowProfileLaw := F.profileLaw
  rowSignLaw := F.signLaw
  colProfileLaw := F.profileLaw
  colSignLaw := F.signLaw

theorem isOfFinOrder_of_sq {x : K} (h : IsOfFinOrder (x ^ 2)) : IsOfFinOrder x := by
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨2 * n, by omega, by rw [pow_mul, hxn]⟩

end NormalForm

namespace NormalForm

variable {q : ℕ} {A : Fin q → Fin q → Qbar}

/-- **Lemma 3.2(ii), nonbipartite blocks.** Let `F` and `F'` be two normal forms of one
nonbipartite block of algebraic numbers, and let `α` be the bijection by which the indices of
the colours change from `F` to `F'`. Every Hadamard part of `F`, given by a twinned expansion `T`
of its Hadamard factor, is a Hadamard part of `F'`, given by a twinned expansion `T'` of the
Hadamard factor of `F'` with the indices of `T` renamed by `α`. -/
theorem lemma_3_2_ii (F F' : NormalForm A) :
    ∃ α : Fin F.order ≃ Fin F'.order, (∀ x, (F'.colour x).2.1 = α (F.colour x).2.1) ∧
      ∀ {C : Type} [Fintype C] (D : Matrix C C Qbar) (T : TwinnedExpansion F.hadamard D),
        PartVia F.profileLaw.multiplier (vanishingDegrees F.phase F.magnitude) T →
        ∃ T' : TwinnedExpansion F'.hadamard D, (∀ x, T'.index x = α (T.index x)) ∧
          PartVia F'.profileLaw.multiplier (vanishingDegrees F'.phase F'.magnitude) T' := by
  let FC := F.map qbarι qbarι.injective
  let FC' := F'.map qbarι qbarι.injective
  obtain ⟨σ, b, hb⟩ := FC.exists_bits_affine FC'
  obtain ⟨α, hα⟩ := FC.exists_index_equiv FC'
  obtain ⟨c, w, γ₀, hc, hw, -, -, hrow⟩ := FC.exists_magnitude_phase FC'
  have hmag : ∀ x x', rM F.asBipartite x = rM F.asBipartite x' ↔
      rM F'.asBipartite x = rM F'.asBipartite x' :=
    magnitude_iff_of_scale F.magnitude_reduced (fun x => (F.colour x).2.2)
      (fun x => (F'.colour x).2.2) hc hw (fun x => (hrow x).1)
  obtain ⟨γ, γ', hγ, hγ', hH, ⟨hZ, hε⟩, -⟩ :=
    exists_partData F.asBipartite F'.asBipartite σ b b hb hb α α hα hα hmag hmag
  refine ⟨α, hα, fun D T hT => ?_⟩
  -- the phases of the two sides made equal
  set a₀ : Fin F.order := ⟨0, F.order_pos⟩
  have hγ0 : ∀ a, γ a ≠ 0 := fun a => ne_zero_of_isOfFinOrder (hγ a)
  have hγ'0 : ∀ a, γ' a ≠ 0 := fun a => ne_zero_of_isOfFinOrder (hγ' a)
  have hH' : ∀ a a', F.hadamard a a' = γ a * γ' a' * F'.hadamard (α a) (α a') := hH
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = γ a₀ / γ' a₀ := ⟨_, rfl⟩
  have hμ0 : μ ≠ 0 := by rw [hμ]; exact div_ne_zero (hγ0 a₀) (hγ'0 a₀)
  have hγμ : ∀ a, γ a = μ * γ' a := by
    intro a
    have h1 := hH' a a₀
    have h2 := hH' a₀ a
    rw [F.hadamard_symm a₀ a, F'.hadamard_symm (α a₀) (α a)] at h2
    have h0 := ne_zero_of_isOfFinOrder (F'.hadamard_isRootHadamard.1 (α a) (α a₀))
    have e : γ a * γ' a₀ = γ a₀ * γ' a := by
      apply mul_right_cancel₀ h0
      linear_combination -h1 + h2
    rw [hμ]
    field_simp [hγ'0 a₀]
    linear_combination e
  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq μ two_pos
  have hν0 : ν ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hν
    exact hμ0 hν.symm
  let γh : Fin F.order → Qbar := fun a => ν * γ' a
  have hγh_sq : ∀ a, γh a ^ 2 = γ a * γ' a := by
    intro a
    simp only [γh]
    rw [mul_pow, hν, hγμ a]
    ring
  have hγh : ∀ a, IsOfFinOrder (γh a) := fun a =>
    isOfFinOrder_of_sq (by rw [hγh_sq]; exact isOfFinOrder_mul (hγ a) (hγ' a))
  have hHh : ∀ a a', F.hadamard a a' = γh a * γh a' * F'.hadamard (α a) (α a') := by
    intro a a'
    rw [hH' a a', hγμ a]
    simp only [γh]
    rw [show ν * γ' a * (ν * γ' a') = ν ^ 2 * (γ' a * γ' a') by ring, hν]
    ring
  have hεh : ∀ d, d ∉ vanishingDegrees F.phase F.magnitude → ∃ β : Qbar, β ≠ 0 ∧
      ∀ a, F'.profileLaw.multiplier (α a) d = β * γh a ^ d * F.profileLaw.multiplier a d := by
    intro d hd
    obtain ⟨β, hβ, h⟩ := hε d hd
    refine ⟨β * (μ / ν) ^ d, mul_ne_zero hβ (pow_ne_zero _ (div_ne_zero hμ0 hν0)), fun a => ?_⟩
    have := h a
    change F'.profileLaw.multiplier (α a) d = β * γ a ^ d * F.profileLaw.multiplier a d at this
    rw [this, hγμ a]
    simp only [γh]
    rw [mul_pow, mul_pow, div_pow]
    field_simp
  obtain ⟨cT, hc1, hc2, hc3⟩ := hT
  obtain ⟨T', hi, c₁, h1⟩ := isHadamardPart_transfer α γh hγh hHh hZ hεh T hc1 hc2 hc3
  exact ⟨T', hi, c₁, h1⟩

/-- **Lemma 3.2(ii), nonbipartite blocks, without the expansions**: every Hadamard part of one
normal form of a nonbipartite block of algebraic numbers is a Hadamard part of every other. -/
theorem isHadamardPartOf_of_isHadamardPartOf (F F' : NormalForm A) {C : Type} [Fintype C]
    {D : Matrix C C Qbar} (hD : F.IsHadamardPartOf D) : F'.IsHadamardPartOf D := by
  obtain ⟨α, -, h⟩ := lemma_3_2_ii F F'
  obtain ⟨T, hT⟩ := hD
  obtain ⟨T', -, hT'⟩ := h D T hT
  exact ⟨T', hT'⟩

/-- **Lemma 3.2(ii), in particular**: any two Hadamard parts of two normal forms of a
nonbipartite block of algebraic numbers have the same type. -/
theorem lemma_3_2_ii_type (F F' : NormalForm A) {C C' : Type} [Fintype C] [Fintype C']
    {D : Matrix C C Qbar} {D' : Matrix C' C' Qbar} (hD : F.IsHadamardPartOf D)
    (hD' : F'.IsHadamardPartOf D') : FiniteType D ↔ FiniteType D' :=
  F'.finiteType_iff_of_isHadamardPartOf (isHadamardPartOf_of_isHadamardPartOf F F' hD) hD'

end NormalForm

end SymPlGH.Paper
