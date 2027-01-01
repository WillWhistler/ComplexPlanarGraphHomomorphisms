module

public import SymPlGH.Paper.Section15StepsLiftsPadFactors
public import SymPlGH.Paper.Section15StepsLiftsSecondWayRange

/-!
# Section 15.11, Lemma 15.48 ((10d)): the second way is a partial isometry onto `Z`

For the lift `P` at `c` of a single wire `D` and the passage `u = u_{Y,P}` of a lift `Y^♮` through it, with
`u^* u` and `u u^*` the two products over `𝒩` and `u` carrying the two actions, the padding
`c^Z_D = (1 ⊗ 1 ⊗ ψ_P)(1 ⊗ u^* ⊗ 1)(φ_P ⊗ 1 ⊗ 1)` satisfies `(c^Z_D)^* c^Z_D = 1 ⊗ Π` on `D ⊗ M ⊗ Y^♮ ⊗ H`, `Π` the
projection onto `M ⊗_𝒩 Y^♮ ⊗_𝒩 H` cut by the legs.

* `onLH_bal_padA3`, `srcLU_bal_padA4`: the products over `𝒩` carried through the factors of a padding.
* `secondPassRaw`, `secondPassRaw_gram`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool}
  {Mt Ut Lt Ht Xo : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
  [Fintype Lt] [DecidableEq Lt] [Fintype Ht] [DecidableEq Ht] [Fintype Xo] [DecidableEq Xo]

/-- **A product over `𝒩` of `L H` passes `1 ⊗ Y ⊗ 1`** as the product over `𝒩` of `U H`, when `Y` carries the right
action on `U` to that on `L`. -/
theorem onLH_bal_padA3 (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (rL : (F.Tup sort → ℂ) → Matrix Lt Lt ℂ)
    (rU : (F.Tup sort → ℂ) → Matrix Ut Ut ℂ) (aH : (F.Tup sort → ℂ) → Matrix Ht Ht ℂ)
    (hY : ∀ θ, ((1 : Matrix Ut Ut ℂ) ⊗ₖ rL θ) * Y = Y * ((1 : Matrix Lt Lt ℂ) ⊗ₖ rU θ)) :
    onLH (Mt := Mt) (Ut := Ut) (balanceWith sort rL aH) * padA3 Y =
      padA3 Y * srcUH (Mt := Mt) (Lt := Lt) (balanceWith sort rU aH) := by
  unfold balanceWith
  rw [onLH_lin, srcUH_lin, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, onLH_kron_padA3 Y _ _ _ (hY _)]

/-- **A product over `𝒩` of `L U` passes `φ ⊗ 1 ⊗ 1`** as the product over `𝒩` of `M U`, when `φ` carries the right
action on `M` to that on `L`. -/
theorem srcLU_bal_padA4 (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (rL : (F.Tup sort → ℂ) → Matrix Lt Lt ℂ)
    (lU : (F.Tup sort → ℂ) → Matrix Ut Ut ℂ) (rM : (F.Tup sort → ℂ) → Matrix Mt Mt ℂ)
    (hφ : ∀ θ, ((1 : Matrix Mt Mt ℂ) ⊗ₖ rL θ) * φ = φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ rM θ)) :
    srcLU (Mt := Mt) (Ht := Ht) (balanceWith sort rL lU) * padA4 φ =
      padA4 φ * inMU (Xo := Xo) (Ht := Ht) (balanceWith sort rM lU) := by
  unfold balanceWith
  rw [srcLU_lin, inMU_lin, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, srcLU_kron_padA4 φ _ _ _ (hφ _)]

end Generic

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Lt Ut : Type} [Fintype Xo] [DecidableEq Xo]
  [Fintype Lt] [DecidableEq Lt] [Fintype Ut] [DecidableEq Ut]

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **The adjoint of a map that carries a right action carries it back**: if `u (1 ⊗ r_P(η)) = (1 ⊗ r_Y(η)) u` for
all `η`, then `(1 ⊗ r_P(θ)) u^* = u^* (1 ⊗ r_Y(θ))` for all `θ`. -/
theorem adjoint_carries_right (BP : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) Lt)
    (BY : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) Ut)
    (u : Matrix (Lt × Ut) (Ut × Lt) ℂ)
    (hur : ∀ η, u * ((1 : Matrix Ut Ut ℂ) ⊗ₖ BP.r η) = ((1 : Matrix Lt Lt ℂ) ⊗ₖ BY.r η) * u) (θ : G → ℂ) :
    ((1 : Matrix Ut Ut ℂ) ⊗ₖ BP.r θ) * uᴴ = uᴴ * ((1 : Matrix Lt Lt ℂ) ⊗ₖ BY.r θ) := by
  obtain ⟨η, hη⟩ := listLeft_star (shoreFamily M) sort θ
  have h' : (listLeft (shoreFamily M) sort η)ᴴ = listLeft (shoreFamily M) sort θ := by
    have := congrArg conjTranspose hη
    rw [conjTranspose_conjTranspose] at this
    exact this.symm
  have eP : (BP.r η)ᴴ = BP.r θ := BP.r_adj η θ h'
  have eY : (BY.r η)ᴴ = BY.r θ := BY.r_adj η θ h'
  have k := congrArg conjTranspose (hur η)
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, eP, eY] at k
  exact k

/-- **The raw second way** `(1 ⊗ 1 ⊗ ψ)(1 ⊗ u^* ⊗ 1)(φ ⊗ 1 ⊗ 1)` for a lift `Λ` at the place and a map `u`. -/
def secondPassRaw {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Λ : LiftAt (shoreKindCharts M) sort pc Xo cX) (u : Matrix (Λ.L × Ut) (Ut × Λ.L) ℂ) :
    Matrix (((Gm × Ut) × Gh) × Xo) (Xo × ((Gm × Ut) × Gh)) ℂ :=
  padA2 (Mt := Gm) (Ut := Ut) Λ.ψ * padA3 (Mt := Gm) (Ht := Gh) uᴴ * padA4 (Ut := Ut) (Ht := Gh) Λ.φ

/-- **The Gram matrix of the raw second way**: for a passage `u` with `u u^* = r_P ⊗_𝒩 l_Y` that carries the right
actions, `(c^Z)^* c^Z = (1 ⊗ l(p_c) ⊗ 1 ⊗ 1)(r_M ⊗_𝒩 l_Y)(r_Y ⊗_𝒩 l_H)(1 ⊗ 1 ⊗ 1 ⊗ r(p_c))` on `X ⊗ M ⊗ Y ⊗ H`. -/
theorem secondPassRaw_gram {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Λ : LiftAt (shoreKindCharts M) sort pc Xo cX)
    (BY : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) Ut)
    (u : Matrix (Λ.L × Ut) (Ut × Λ.L) ℂ) (hu2 : u * uᴴ = balanceWith sort Λ.bim.r BY.l)
    (hur : ∀ η, u * ((1 : Matrix Ut Ut ℂ) ⊗ₖ Λ.bim.r η) = ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ BY.r η) * u) :
    (secondPassRaw Λ u)ᴴ * secondPassRaw Λ u =
      inXM ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) *
        inMU (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l) *
        inUH (balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)) *
        inUH ((1 : Matrix Ut Ut ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc) := by
  have hY := adjoint_carries_right Λ.bim BY u hur
  have hφ : ∀ θ, ((1 : Matrix Gm Gm ℂ) ⊗ₖ Λ.bim.r θ) * Λ.φ =
      Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) θ) :=
    fun θ => (Λ.φ_right θ).symm
  have h1 : onLH (Mt := Gm) (Ut := Ut) (balanceWith sort Λ.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)) *
      padA3 (Mt := Gm) (Ht := Gh) uᴴ = padA3 uᴴ * srcUH (Mt := Gm) (Lt := Λ.L)
        (balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)) :=
    onLH_bal_padA3 uᴴ Λ.bim.r BY.r _ hY
  have h2 : onLH (Mt := Gm) (Ut := Ut) ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc) *
      padA3 (Mt := Gm) (Ht := Gh) uᴴ = padA3 uᴴ * srcUH (Mt := Gm) (Lt := Λ.L)
        ((1 : Matrix Ut Ut ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc) :=
    onLH_kron_padA3 uᴴ 1 1 _ (by rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one])
  have h3 : srcLU (Mt := Gm) (Ht := Gh) (balanceWith sort Λ.bim.r BY.l) * padA4 (Ut := Ut) (Ht := Gh) Λ.φ =
      padA4 Λ.φ * inMU (Xo := Xo) (Ht := Gh)
        (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l) :=
    srcLU_bal_padA4 Λ.φ Λ.bim.r BY.l _ hφ
  unfold secondPassRaw
  set A2 := padA2 (Mt := Gm) (Ut := Ut) Λ.ψ
  set A3 := padA3 (Mt := Gm) (Ht := Gh) uᴴ
  set A4 := padA4 (Ut := Ut) (Ht := Gh) Λ.φ
  have e2 : A2ᴴ * A2 = onLH (balanceWith sort Λ.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)) *
      onLH ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc) := by
    rw [padA2_adjoint_mul, Λ.ψ_source, onLH_mul]
  have e3 : A3ᴴ * A3 = srcLU (balanceWith sort Λ.bim.r BY.l) := by
    rw [padA3_adjoint_mul, conjTranspose_conjTranspose, hu2]
  have e4 : A4ᴴ * A4 = inXM ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) := by
    rw [padA4_adjoint_mul', Λ.φ_source]
  have k1 : A2ᴴ * A2 * A3 = A3 * (srcUH (Mt := Gm) (Lt := Λ.L)
      (balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)) *
      srcUH (Mt := Gm) (Lt := Λ.L) ((1 : Matrix Ut Ut ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc)) := by
    rw [e2, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  have k2 : (srcUH (Mt := Gm) (Lt := Λ.L)
      (balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)) *
      srcUH (Mt := Gm) (Lt := Λ.L) ((1 : Matrix Ut Ut ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc)) * A4 =
      A4 * (inUH (balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)) *
        inUH ((1 : Matrix Ut Ut ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc)) := by
    rw [Matrix.mul_assoc, srcUH_padA4, ← Matrix.mul_assoc, srcUH_padA4, Matrix.mul_assoc]
  calc (A2 * A3 * A4)ᴴ * (A2 * A3 * A4) = A4ᴴ * (A3ᴴ * (A2ᴴ * A2 * A3)) * A4 := by
        rw [conjTranspose_mul, conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = A4ᴴ * ((A3ᴴ * A3) * ((srcUH (Mt := Gm) (Lt := Λ.L)
          (balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)) *
          srcUH (Mt := Gm) (Lt := Λ.L) ((1 : Matrix Ut Ut ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc)) * A4)) := by
        rw [k1]; simp only [Matrix.mul_assoc]
    _ = (A4ᴴ * A4) * inMU (Xo := Xo) (Ht := Gh)
          (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l) *
          (inUH (balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)) *
            inUH ((1 : Matrix Ut Ut ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc)) := by
        rw [k2, e3, ← Matrix.mul_assoc (srcLU _), h3]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [e4]; simp only [Matrix.mul_assoc]

/-- **The adjoint of a map that carries a left action carries it back**: if `u (l_Y(η) ⊗ 1) = (l_P(η) ⊗ 1) u` for
all `η`, then `u^* (l_P(θ) ⊗ 1) = (l_Y(θ) ⊗ 1) u^*` for all `θ`. -/
theorem adjoint_carries_left (BP : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) Lt)
    (BY : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) Ut)
    (u : Matrix (Lt × Ut) (Ut × Lt) ℂ)
    (hul : ∀ η, u * (BY.l η ⊗ₖ (1 : Matrix Lt Lt ℂ)) = (BP.l η ⊗ₖ (1 : Matrix Ut Ut ℂ)) * u) (θ : G → ℂ) :
    uᴴ * (BP.l θ ⊗ₖ (1 : Matrix Ut Ut ℂ)) = (BY.l θ ⊗ₖ (1 : Matrix Lt Lt ℂ)) * uᴴ := by
  obtain ⟨η, hη⟩ := listLeft_star (shoreFamily M) sort θ
  have h' : (listLeft (shoreFamily M) sort η)ᴴ = listLeft (shoreFamily M) sort θ := by
    have := congrArg conjTranspose hη
    rw [conjTranspose_conjTranspose] at this
    exact this.symm
  have eP : (BP.l η)ᴴ = BP.l θ := BP.l_adj η θ h'
  have eY : (BY.l η)ᴴ = BY.l θ := BY.l_adj η θ h'
  have k := congrArg conjTranspose (hul η)
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, eP, eY] at k
  exact k.symm

/-- `ψ` carries the product over `𝒩` of a right module `U` with the lift to that of `U` with `H`. -/
theorem psi_balance_gen {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Λ : LiftAt (shoreKindCharts M) sort pc Xo cX) (rU : (G → ℂ) → Matrix Ut Ut ℂ) :
    ((balanceWith sort rU (adjLeft (Y := strType q [false]) (shoreFamily M) sort) ⊗ₖ
        (1 : Matrix Xo Xo ℂ)).submatrix (Equiv.prodAssoc _ _ Xo).symm (Equiv.prodAssoc _ _ Xo).symm) *
      ((1 : Matrix Ut Ut ℂ) ⊗ₖ Λ.ψ) =
    ((1 : Matrix Ut Ut ℂ) ⊗ₖ Λ.ψ) *
      ((balanceWith sort rU Λ.bim.l ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) := by
  unfold balanceWith
  rw [sum_smul_kronecker_left, sum_smul_kronecker_left, submatrix_sum_smul, submatrix_sum_smul,
    Matrix.sum_mul, Matrix.mul_sum]
  simp only [Matrix.submatrix_smul, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← kron_kron_one_assoc, ← kron_kron_one_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Λ.ψ_left, Matrix.mul_one, Matrix.one_mul]
  rfl

theorem tgtHX_eq (A : Matrix Gh Gh ℂ) :
    tgtHX (Mt := Gm) (Ut := Ut) (A ⊗ₖ (1 : Matrix Xo Xo ℂ)) =
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ A) ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
  ext ⟨⟨⟨a, u⟩, h⟩, x⟩ ⟨⟨⟨a', u'⟩, h'⟩, x'⟩
  simp only [tgtHX, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases ha : a = a' <;> by_cases hu : u = u' <;> simp [ha, hu]

/-- **The co-Gram matrix of the raw second way**: for a passage `u` with `u^* u = r_Y ⊗_𝒩 l_P` that carries the
left actions, `c^Z (c^Z)^* = (l(p_c) ⊗ 1 ⊗ 1)(r_M ⊗_𝒩 l_Y)(r_Y ⊗_𝒩 l_H)(1 ⊗ 1 ⊗ r(p_c)) ⊗ 1` on `M ⊗ Y ⊗ H ⊗ X`. -/
theorem secondPassRaw_cogram {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Λ : LiftAt (shoreKindCharts M) sort pc Xo cX)
    (BY : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) Ut)
    (u : Matrix (Λ.L × Ut) (Ut × Λ.L) ℂ) (hu1 : uᴴ * u = balanceWith sort BY.r Λ.bim.l)
    (hul : ∀ η, u * (BY.l η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) = (Λ.bim.l η ⊗ₖ (1 : Matrix Ut Ut ℂ)) * u) :
    secondPassRaw Λ u * (secondPassRaw Λ u)ᴴ =
      ((((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l ⊗ₖ
          (1 : Matrix Gh Gh ℂ)) *
        (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix
          (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) *
        (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc)) ⊗ₖ
        (1 : Matrix Xo Xo ℂ)) := by
  have hYl := adjoint_carries_left Λ.bim BY u hul
  set A2 := padA2 (Mt := Gm) (Ut := Ut) Λ.ψ
  set A3 := padA3 (Mt := Gm) (Ht := Gh) uᴴ
  set A4 := padA4 (Ut := Ut) (Ht := Gh) Λ.φ
  have e4 : A4 * A4ᴴ = srcML (Ut := Ut) (Ht := Gh) (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) *
      srcML (Ut := Ut) (Ht := Gh)
        (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Λ.bim.l) := by
    rw [padA4_mul_adjoint, Λ.φ_range, srcML_mul]
  have e3 : A3 * A3ᴴ = onUL (Mt := Gm) (Ht := Gh) (balanceWith sort BY.r Λ.bim.l) := by
    rw [padA3_mul_adjoint, conjTranspose_conjTranspose, hu1]
  have e2 : A2 * A2ᴴ = (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) ⊗ₖ
      (1 : Matrix Xo Xo ℂ) := by
    rw [padA2_mul_adjoint, Λ.ψ_range, tgtHX_eq]
  have k1 : A3 * srcML (Ut := Ut) (Ht := Gh) (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) =
      onMU (Lt := Λ.L) (Ht := Gh) (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) * A3 :=
    padA3_srcML_kron uᴴ _ 1 1 (by rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one,
      Matrix.one_mul])
  have k2 : A3 * srcML (Ut := Ut) (Ht := Gh)
      (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Λ.bim.l) =
      onMU (Lt := Λ.L) (Ht := Gh) (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l) * A3 := by
    rw [balanceWith, balanceWith, onMU_sum, srcML_sum, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [onMU_smul, srcML_smul, Matrix.smul_mul, Matrix.mul_smul, padA3_srcML_kron uᴴ _ _ _ (hYl _)]
  have k3 : A2 * onUL (Mt := Gm) (Ht := Gh) (balanceWith sort BY.r Λ.bim.l) =
      ((((1 : Matrix Gm Gm ℂ) ⊗ₖ (balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort))).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) ⊗ₖ
        (1 : Matrix Xo Xo ℂ)) * A2 :=
    (padA2_onUL _ _ _ (psi_balance_gen Λ BY.r)).symm
  unfold secondPassRaw
  calc A2 * A3 * A4 * (A2 * A3 * A4)ᴴ = A2 * (A3 * (A4 * A4ᴴ) * A3ᴴ) * A2ᴴ := by
        rw [conjTranspose_mul, conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = A2 * (onMU (Lt := Λ.L) (Ht := Gh) (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) *
          onMU (Lt := Λ.L) (Ht := Gh) (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l) * (A3 * A3ᴴ)) * A2ᴴ := by
        rw [e4]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc A3 (srcML _), k1, Matrix.mul_assoc (onMU _) A3, ← Matrix.mul_assoc A3 (srcML _), k2]
        simp only [Matrix.mul_assoc]
    _ = ((((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
          (((balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) BY.l) ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
          ((((1 : Matrix Gm Gm ℂ) ⊗ₖ (balanceWith sort BY.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort))).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) ⊗ₖ
            (1 : Matrix Xo Xo ℂ))) * (A2 * A2ᴴ) := by
        rw [e3]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc A2 (onMU _), ← padA2_onMU, Matrix.mul_assoc _ A2, ← Matrix.mul_assoc A2 (onMU _),
          ← padA2_onMU, Matrix.mul_assoc _ A2, ← Matrix.mul_assoc A2 (onUL _), k3]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [e2]
        simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one]

end Shore

end SymPlGH.Paper.Section15Steps
