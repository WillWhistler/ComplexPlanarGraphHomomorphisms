module

public import SymPlGH.Evaluation.Odd.Structure.FineHostCentre
public import SymPlGH.Evaluation.Odd.Structure.SupportPairCharts
public import SymPlGH.Paper.Section15StepsFine

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.61: the doubled wire at a place, in terms of the fine classes (the chart `χ`)

At a support pair `(S, T)` with its two charts (`DoubleHadamardCharts`): the class numbering `C` of
`H` on `S` (the fine classes `φ ∈ S` of rows and the coarse classes `𝒥` of columns) and the class
numbering `D` of `Hᵀ` on `T` (the fine classes `ψ ∈ T` of columns and the coarse classes `ℐ` of
rows). The fine wires are `F_L = ℂ^S` and `F_R = ℂ^T`.

* `P_φ = fineRowCorner C φ`, the diagonal projection onto the rows of `φ`; `Q_ψ = fineColumnCorner D ψ`,
  the projection onto the columns of `ψ` carried to the rows by the edge; `P_ℐ = fineLeftOuter`,
  `Q_𝒥 = fineRightOuter` the same for the coarse classes (`fineLeftOuter_apply`,
  `fineRightOuter_apply`).
* `fnum`: the number `f = |S| |T| / n` of fine classes in a coarse class.
* `doubledAlgebra`: the algebra `𝖢 = ⊕_{ℐ,𝒥} P_ℐ Q_𝒥 End(V) P_ℐ Q_𝒥` (`classPairCorners`), the
  matrices fixed by `Y ↦ ∑_{ℐ,𝒥} P_ℐ Q_𝒥 Y P_ℐ Q_𝒥`.
* `doubledChart`: the chart `χ (e_ψ ⊗ e_φ) = √f Q_ψ P_φ` on `F_R ⊗ F_L` (vectors on `T × S`).
* `doubledMul`: the product `m = (μ ⊗ μ)(1 ⊗ τ ⊗ 1)` of `F_R ⊗ F_L`, `τ` the passage of `F_L` through
  `F_R` (`fineTwist`): `m((ψ₁,φ₁) ⊗ (ψ₂,φ₂)) = ∑ τ((ψ₁,φ₂),(φ₁,ψ₂)) e_(ψ₁,φ₂)`.

`doubledWire_chart`: **Lemma 15.61**, the chart: `χ` is a unitary from `F_R ⊗ F_L` onto `𝖢`; it carries
`m` to `f^{-1/2}` times the product of matrices; `m` is associative with the unit `𝟙 ⊗ 𝟙`, carried to
`√f` times the identity, and `‖𝟙 ⊗ 𝟙‖² = |S| |T|`; the `P_ℐ Q_𝒥` are orthogonal projections with the
sum `1`; and `τ` is the passage of the fine classes of rows through those of columns of every fine
code datum.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
open scoped Classical Matrix Kronecker

section Chart

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  (C : MaskedHadamardClassNumbering H S) (D : MaskedHadamardClassNumbering Hᵀ T)

/-- **The number `f`** of fine classes in a coarse class, `f = |S| |T| / n`. -/
def fnum (S T : Finset (Fin q)) : ℝ := (S.card : ℝ) * T.card / q

/-- **The passage `τ` of `F_L` through `F_R`**, the paid four-cycle compressed to the fine classes. -/
def fineTwist : Matrix (T × S) (S × T) ℂ := (doubleFineFourCycle C D).map (starRingEnd ℂ)

/-- **The product `m = (μ ⊗ μ)(1 ⊗ τ ⊗ 1)` of `F_R ⊗ F_L`**: `e_(ψ₁,φ₁) ⊗ e_(ψ₂,φ₂)` goes to
`∑_(ψ,φ) [ψ = ψ₁, φ = φ₂] τ((ψ,φ),(φ₁,ψ₂)) e_(ψ,φ)`. -/
abbrev doubledMul : Matrix (T × S) ((T × S) × (T × S)) ℂ := fineHostMultiplication C D

/-- The product of two vectors of `F_R ⊗ F_L`, `m (w ⊗ v)`. -/
abbrev doubledProd (w v : Matrix (T × S) Unit ℂ) : Matrix (T × S) Unit ℂ :=
  doubledMul C D * insertLeftUnit w * v

/-- **The unit `𝟙 ⊗ 𝟙`** of `F_R ⊗ F_L`. -/
def doubledUnit : Matrix (T × S) Unit ℂ := Matrix.of fun _ _ => 1

/-- **The algebra `𝖢 = ⊕_{ℐ,𝒥} P_ℐ Q_𝒥 End(V) P_ℐ Q_𝒥`.** -/
abbrev doubledAlgebra : Submodule ℂ (Matrix (Fin q) (Fin q) ℂ) := classPairCorners C D

/-- **The chart `χ`**: `χ(w) = √f ∑_(ψ,φ) w(ψ,φ) Q_ψ P_φ`. -/
def doubledChart (w : Matrix (T × S) Unit ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  fineHostRoot S T • fineHostMat C D w

/-- `q = (q / |U|) ⋅ |U|` for a class numbering. -/
theorem card_eq_width_mul {K : Matrix (Fin q) (Fin q) ℂ} {U : Finset (Fin q)}
    (A : MaskedHadamardClassNumbering K U) :
    (q : ℝ) = ((q / U.card : ℕ) : ℝ) * U.card := by
  have h := Fintype.card_congr A.row
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at h
  exact_mod_cast h

include C D in
/-- **The scale of the chart is `√f`.** -/
theorem fineHostRoot_eq_sqrt : fineHostRoot S T = ((Real.sqrt (fnum S T) : ℝ) : ℂ) := by
  have hS := card_eq_width_mul C
  have hT := card_eq_width_mul D
  have hq : (0 : ℝ) < q := by exact_mod_cast C.anchor.val.pos
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr ⟨C.anchor.val, C.anchor.property⟩
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr ⟨D.anchor.val, D.anchor.property⟩
  set a : ℝ := ((q / S.card : ℕ) : ℝ)
  set b : ℝ := ((q / T.card : ℕ) : ℝ)
  have apos : 0 < a := by
    by_contra h0
    have : a = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
    rw [this, zero_mul] at hS
    exact hq.ne' hS
  have bpos : 0 < b := by
    by_contra h0
    have : b = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
    rw [this, zero_mul] at hT
    exact hq.ne' hT
  have hf : fnum S T = q / (a * b) := by
    rw [fnum, div_eq_div_iff hq.ne' (mul_pos apos bpos).ne']
    calc (S.card : ℝ) * T.card * (a * b) = (a * S.card) * (b * T.card) := by ring
      _ = q * q := by rw [← hS, ← hT]
  have e1 : hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) = (((Real.sqrt a)⁻¹ : ℝ) : ℂ) := by
    rw [hadamardClassScale, Fintype.card_fin, Fintype.card_fin]
  have e2 : hadamardClassScale (Fin (Fintype.card (Fin q) / T.card)) = (((Real.sqrt b)⁻¹ : ℝ) : ℂ) := by
    rw [hadamardClassScale, Fintype.card_fin, Fintype.card_fin]
  rw [fineHostRoot]
  erw [e1, e2]
  rw [hf, Real.sqrt_div hq.le, Real.sqrt_mul apos.le]
  push_cast
  rw [div_eq_mul_inv, mul_inv]

/-- `χ(e_ψ ⊗ e_φ) = √f Q_ψ P_φ`. -/
theorem doubledChart_single (ψ : T) (φ : S) :
    doubledChart C D (Matrix.of fun u (_ : Unit) => if u = (ψ, φ) then 1 else 0) =
      ((Real.sqrt (fnum S T) : ℝ) : ℂ) • (fineColumnCorner D ψ * fineRowCorner C φ) := by
  rw [doubledChart, fineHostRoot_eq_sqrt C D, fineHostMat]
  congr 1
  rw [Finset.sum_eq_single (ψ, φ)]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

include C D in
theorem fnum_pos : 0 < fnum S T := by
  have hS : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr ⟨C.anchor.val, C.anchor.property⟩
  have hT : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr ⟨D.anchor.val, D.anchor.property⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast C.anchor.val.pos
  exact div_pos (mul_pos hS hT) hq

theorem trace_conjTranspose_mul_eq_vec (A B : Matrix (Fin q) (Fin q) ℂ) :
    (Aᴴ * B).trace = star A.vec ⬝ᵥ B.vec := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
    Fintype.sum_prod_type, Matrix.vec, Pi.star_apply]

variable (F : MaskedDoubleHadamardForm C) (G : MaskedDoubleHadamardForm D) (hadamard : H.IsHadamard)

include F G hadamard in
/-- `χ` is an isometry: `tr (χ(w)^* χ(v)) = ⟨w, v⟩`. -/
theorem doubledChart_isometry (w v : Matrix (T × S) Unit ℂ) :
    ((doubledChart C D w)ᴴ * doubledChart C D v).trace = (wᴴ * v) () () := by
  set J := projectionProductChart (fineHostRoot S T) (fineColumnCorner D) (fineRowCorner C)
  have iso : Jᴴ * J = 1 := (fineHostProductCharts F G hadamard (fineHostRoot S T) (fineHostRoot_sq S T)).1
  have hvec : ∀ u : Matrix (T × S) Unit ℂ, (doubledChart C D u).vec = fun x => (J * u) x () := by
    intro u
    funext x
    rw [doubledChart, Matrix.vec_smul, Pi.smul_apply, smul_eq_mul]
    exact vec_fineHostMat C D u x
  rw [trace_conjTranspose_mul_eq_vec, hvec, hvec]
  have e : (wᴴ * v) () () = ((J * w)ᴴ * (J * v)) () () := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, iso, Matrix.one_mul]
  rw [e]
  simp only [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.star_apply]

include F G hadamard in
/-- `χ` carries the product `m` to `f^{-1/2}` times the product of matrices. -/
theorem doubledChart_mul (w v : Matrix (T × S) Unit ℂ) :
    doubledChart C D (doubledProd C D w v) =
      (((Real.sqrt (fnum S T))⁻¹ : ℝ) : ℂ) • (doubledChart C D w * doubledChart C D v) := by
  have hs := fineHostRoot_ne_zero C D hadamard
  rw [doubledChart, doubledChart, doubledChart, fineHostMat_mul C D F G hadamard, smul_mul_smul_comm,
    smul_smul, Complex.ofReal_inv, ← fineHostRoot_eq_sqrt C D]
  congr 1
  rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]

include F G hadamard in
theorem doubledChart_injective : Function.Injective (doubledChart C D) := by
  intro w v h
  have hs := fineHostRoot_ne_zero C D hadamard
  exact fineHostMatLin_injective C D F G hadamard (smul_right_injective _ hs h)

include hadamard in
/-- The unit `𝟙 ⊗ 𝟙` goes to `√f` times the identity. -/
theorem doubledChart_unit :
    doubledChart C D (doubledUnit (S := S) (T := T)) =
      ((Real.sqrt (fnum S T) : ℝ) : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) := by
  have h := fineHostBasis_unit C D hadamard
  rw [doubledChart, ← fineHostRoot_eq_sqrt C D, ← h, fineHostMat]
  simp only [doubledUnit, Matrix.of_apply, one_smul, fineHostBasis, Finset.smul_sum]

include F G hadamard in
/-- `m` has the unit `𝟙 ⊗ 𝟙` on both sides. -/
theorem doubledProd_unit (v : Matrix (T × S) Unit ℂ) :
    doubledProd C D (doubledUnit (S := S) (T := T)) v = v ∧ doubledProd C D v (doubledUnit (S := S) (T := T)) = v := by
  have hs : ((Real.sqrt (fnum S T) : ℝ) : ℂ) ≠ 0 := by
    rw [← fineHostRoot_eq_sqrt C D]; exact fineHostRoot_ne_zero C D hadamard
  constructor <;> apply doubledChart_injective C D F G hadamard <;>
    rw [doubledChart_mul C D F G hadamard, doubledChart_unit C D hadamard] <;>
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul] <;>
    rw [Complex.ofReal_inv, inv_mul_cancel₀ hs, one_smul]

include F G hadamard in
/-- `m` is associative. -/
theorem doubledProd_assoc (u v w : Matrix (T × S) Unit ℂ) :
    doubledProd C D (doubledProd C D u v) w = doubledProd C D u (doubledProd C D v w) := by
  apply doubledChart_injective C D F G hadamard
  rw [doubledChart_mul C D F G hadamard, doubledChart_mul C D F G hadamard, doubledChart_mul C D F G hadamard,
    doubledChart_mul C D F G hadamard]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

theorem doubledUnit_normSq :
    ((doubledUnit (S := S) (T := T))ᴴ * doubledUnit (S := S) (T := T)) () () = (S.card : ℂ) * T.card := by
  simp only [doubledUnit, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_one, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, nsmul_eq_mul, mul_one]
  push_cast
  ring

variable (hC : ∀ a b, (C.row a).2 = (C.row b).2 → (D.column a).1 = (D.column b).1)
  (hD : ∀ a b, (D.row a).2 = (D.row b).2 → (C.column a).1 = (C.column b).1)

include hC hD F G hadamard in
/-- `χ` maps onto `𝖢`. -/
theorem doubledChart_range (Y : Matrix (Fin q) (Fin q) ℂ) :
    Y ∈ doubledAlgebra C D ↔ ∃ w, doubledChart C D w = Y := by
  have hs := fineHostRoot_ne_zero C D hadamard
  rw [doubledAlgebra, ← range_fineHostMatLin C D hC hD F G hadamard]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(fineHostRoot S T)⁻¹ • w, ?_⟩
    have e : fineHostMat C D ((fineHostRoot S T)⁻¹ • w) = (fineHostRoot S T)⁻¹ • fineHostMat C D w :=
      (fineHostMatLin C D).map_smul _ w
    rw [doubledChart, e, smul_smul, mul_inv_cancel₀ hs, one_smul]
    exact hw
  · rintro ⟨w, rfl⟩
    exact ⟨fineHostRoot S T • w, (fineHostMatLin C D).map_smul _ w⟩

/-- **The passage `τ` is the passage of the fine classes of rows through those of columns** of every
fine code datum. -/
theorem finePass_eq_fineTwist {X : SupportFinePalette H S T} (d : Fine.FineCodeData X C D) :
    finePass d false true = fineTwist C D :=
  d.twist

end Chart

section Pair

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (pair : OddSupportPair R)
  (X : DoubleHadamardCharts P pair.rightSupport pair.leftSupport)

/-- **Lemma 15.61**, the chart `χ` (first two sentences). At a support pair with its two charts, the
map `χ(e_ψ ⊗ e_φ) = √f Q_ψ P_φ` is a unitary from `F_R ⊗ F_L` onto the algebra
`𝖢 = ⊕_{ℐ,𝒥} P_ℐ Q_𝒥 End(V) P_ℐ Q_𝒥`: it keeps the inner products (`tr (χ(w)^* χ(v)) = ⟨w, v⟩`)
and its range is `𝖢`, where the `P_ℐ Q_𝒥` are orthogonal projections with the sum `1`, `P_ℐ` the
diagonal projection onto the rows of `ℐ` and `Q_𝒥 = n⁻¹ H P_𝒥 H^*` the projection onto the columns of
`𝒥` carried by the edge. It carries the product `m = (μ ⊗ μ)(1 ⊗ τ ⊗ 1)` to `f^{-1/2}` times the
product of matrices; `m` is associative with the unit `𝟙 ⊗ 𝟙`, which `χ` carries to `√f` times the
identity, with `‖𝟙 ⊗ 𝟙‖² = |S| |T|`, `f = |S| |T| / n > 0`; and `τ` is the passage of `F_L` through
`F_R` of every fine code datum. -/
theorem doubledWire_chart (had : (core P).IsHadamard) :
    -- `𝖢` and the projections `P_ℐ Q_𝒥`
    (∀ i x z, fineLeftOuter X.right X.left i x z = if x = z ∧ (X.left.column x).1 = i then 1 else 0) ∧
    (∀ j x z, fineRightOuter X.right X.left j x z = ((q : ℕ) : ℂ)⁻¹ *
      ∑ j' ∈ Finset.univ.filter (fun j' => (X.right.column j').1 = j), core P x j' * star (core P z j')) ∧
    (∀ c, fineClassPair X.right X.left c = fineLeftOuter X.right X.left c.1 * fineRightOuter X.right X.left c.2) ∧
    (∀ c, (fineClassPair X.right X.left c)ᴴ = fineClassPair X.right X.left c) ∧
    (∀ c c', fineClassPair X.right X.left c * fineClassPair X.right X.left c' =
      if c = c' then fineClassPair X.right X.left c else 0) ∧
    ∑ c, fineClassPair X.right X.left c = 1 ∧
    (∀ Y, Y ∈ doubledAlgebra X.right X.left ↔
      ∑ c, fineClassPair X.right X.left c * Y * fineClassPair X.right X.left c = Y) ∧
    -- `χ` is a unitary onto `𝖢`
    (∀ ψ φ, doubledChart X.right X.left (Matrix.of fun u (_ : Unit) => if u = (ψ, φ) then 1 else 0) =
      ((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ) •
        (fineColumnCorner X.left ψ * fineRowCorner X.right φ)) ∧
    (∀ w v, ((doubledChart X.right X.left w)ᴴ * doubledChart X.right X.left v).trace = (wᴴ * v) () ()) ∧
    (∀ Y, Y ∈ doubledAlgebra X.right X.left ↔ ∃ w, doubledChart X.right X.left w = Y) ∧
    -- the product
    (∀ w v, doubledChart X.right X.left (doubledProd X.right X.left w v) =
      (((Real.sqrt (fnum pair.rightSupport pair.leftSupport))⁻¹ : ℝ) : ℂ) •
        (doubledChart X.right X.left w * doubledChart X.right X.left v)) ∧
    (∀ u v w, doubledProd X.right X.left (doubledProd X.right X.left u v) w =
      doubledProd X.right X.left u (doubledProd X.right X.left v w)) ∧
    (∀ v, doubledProd X.right X.left doubledUnit v = v ∧ doubledProd X.right X.left v doubledUnit = v) ∧
    doubledChart X.right X.left doubledUnit =
      ((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) ∧
    ((doubledUnit (S := pair.rightSupport) (T := pair.leftSupport))ᴴ *
      doubledUnit (S := pair.rightSupport) (T := pair.leftSupport)) () () =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card ∧
    0 < fnum pair.rightSupport pair.leftSupport ∧
    (∀ (Xf : SupportFinePalette (core P) pair.rightSupport pair.leftSupport)
      (d : Fine.FineCodeData Xf X.right X.left), finePass d false true = fineTwist X.right X.left) := by
  obtain ⟨-, -, hC, hD, -, -⟩ := pair.classRefinement had X
  have hq : ((q : ℕ) : ℂ) = (Fintype.card (Fin q) : ℂ) := by rw [Fintype.card_fin]
  refine ⟨fineLeftOuter_apply hC, fun j x z => ?_, fun _ => rfl,
    fineClassPair_conjTranspose X.right X.left hC hD X.rightForm,
    fineClassPair_mul X.right X.left hC hD X.rightForm had, sum_fineClassPair X.right X.left hC had,
    fun _ => Iff.rfl, doubledChart_single X.right X.left,
    doubledChart_isometry X.right X.left X.rightForm X.leftForm had,
    doubledChart_range X.right X.left X.rightForm X.leftForm had hC hD,
    doubledChart_mul X.right X.left X.rightForm X.leftForm had,
    doubledProd_assoc X.right X.left X.rightForm X.leftForm had,
    doubledProd_unit X.right X.left X.rightForm X.leftForm had,
    doubledChart_unit X.right X.left had, doubledUnit_normSq, fnum_pos X.right X.left,
    fun _ d => finePass_eq_fineTwist X.right X.left d⟩
  rw [fineRightOuter_apply hD, hq]

end Pair

end SymPlGH.Paper.Section15Steps
