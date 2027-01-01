module

public import SymPlGH.Paper.Section15PiecesT2_1572Coords

/-!
# Lemma 15.75 (T2e): the reading of the algebra of `T₁ T′` from those of `T₁` and `T′`

Coordinates `X₁`, `X₂` with parities, their product `X ≃ X₁ × X₂`, and readings `Ξ₁`, `Ξ₂` of coordinate algebras as
the matrices of super spaces `S₁`, `S₂`. When the product of `X` is the graded product of those of `X₁` and `X₂` (the
second factor of the first argument passing the first factor of the second with the sign `(-1)^{|c₂| |d₁|}`, the signed
exchange), the **Koszul reading**
`Ξ(c₁ ⊗ c₂) = Ξ₁ c₁ γ^{|c₂|} ⊗ Ξ₂ c₂`
reads it as the algebra of all matrices of `S₁ × S₂`, with the parity and the unit.

* `tensV`, `evV`, `odV`, `gPow`, `mulBy`: the tensor of two coordinate vectors, the even and odd parts, `γ^{b}`, the
  product given by a matrix;
* `koszulRead`, `koszulRead_tens`: the Koszul reading, and its value at a tensor.

Paper: Lemma 15.75 (T2e) and its proof, *the algebra of a string* (the graded tensor product of the algebras
`End(S_i)`, the passages read as the signed exchanges).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Kronecker

variable {X₁ X₂ X S₁ S₂ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] [Fintype X]
  [DecidableEq X] [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]

/-- The tensor `c₁ ⊗ c₂` of two coordinate vectors, on `X ≃ X₁ × X₂`. -/
def tensV (sp : X ≃ X₁ × X₂) (c₁ : X₁ → ℂ) (c₂ : X₂ → ℂ) : X → ℂ := fun s => c₁ (sp s).1 * c₂ (sp s).2

/-- The even part of a coordinate vector. -/
def evV {Y : Type} (p : Y → ZMod 2) (c : Y → ℂ) : Y → ℂ := fun y => if p y = 0 then c y else 0

/-- The odd part of a coordinate vector. -/
def odV {Y : Type} (p : Y → ZMod 2) (c : Y → ℂ) : Y → ℂ := fun y => if p y = 0 then 0 else c y

/-- `γ^b`: the identity for `b = 0`, the parity operator for `b = 1`. -/
def gPow {S : Type} [Fintype S] [DecidableEq S] (q : S → ZMod 2) (b : ZMod 2) : Matrix S S ℂ :=
  if b = 0 then 1 else parityOpS q

/-- The product of two coordinate vectors given by a matrix on the coordinates of the pair. -/
def mulBy {Y YY : Type} [Fintype YY] (μ : Matrix Y YY ℂ) (spl : YY ≃ Y × Y) (c d : Y → ℂ) : Y → ℂ :=
  μ *ᵥ fun s => c (spl s).1 * d (spl s).2

/-- The slice of a coordinate vector of `X` at a coordinate of `X₂`. -/
def sliceV (sp : X ≃ X₁ × X₂) (c : X → ℂ) (x₂ : X₂) : X₁ → ℂ := fun x₁ => c (sp.symm (x₁, x₂))

/-- **The Koszul reading** of the coordinates of `X ≃ X₁ × X₂`:
`Ξ c = ∑_{x₂} Ξ₁(c(·, x₂)) γ^{|x₂|} ⊗ Ξ₂(δ_{x₂})`. -/
def koszulRead (sp : X ≃ X₁ × X₂) (p₂ : X₂ → ZMod 2) (q₁ : S₁ → ZMod 2)
    (Ξ₁ : (X₁ → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ) (Ξ₂ : (X₂ → ℂ) →ₗ[ℂ] Matrix S₂ S₂ ℂ) :
    (X → ℂ) →ₗ[ℂ] Matrix (S₁ × S₂) (S₁ × S₂) ℂ where
  toFun c := ∑ x₂, (Ξ₁ (sliceV sp c x₂) * gPow q₁ (p₂ x₂)) ⊗ₖ Ξ₂ (Pi.single x₂ 1)
  map_add' c d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    have h : sliceV sp (c + d) x₂ = sliceV sp c x₂ + sliceV sp d x₂ := rfl
    rw [h, map_add, Matrix.add_mul, Matrix.add_kronecker]
  map_smul' a c := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    have h : sliceV sp (a • c) x₂ = a • sliceV sp c x₂ := rfl
    rw [h, map_smul, Matrix.smul_mul, Matrix.smul_kronecker]

/-- `A ⊗ ∑ Bᵢ = ∑ A ⊗ Bᵢ`. -/
theorem kronecker_finsum {ι m n m' n' : Type} (s : Finset ι) (A : Matrix m n ℂ) (B : ι → Matrix m' n' ℂ) :
    A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, A ⊗ₖ B i := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- **The Koszul reading of a tensor**: `Ξ(c₁ ⊗ c₂) = Ξ₁ c₁ ⊗ Ξ₂(c₂⁺) + Ξ₁ c₁ γ ⊗ Ξ₂(c₂⁻)`. -/
theorem koszulRead_tens (sp : X ≃ X₁ × X₂) (p₂ : X₂ → ZMod 2) (q₁ : S₁ → ZMod 2)
    (Ξ₁ : (X₁ → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ) (Ξ₂ : (X₂ → ℂ) →ₗ[ℂ] Matrix S₂ S₂ ℂ) (c₁ : X₁ → ℂ) (c₂ : X₂ → ℂ) :
    koszulRead sp p₂ q₁ Ξ₁ Ξ₂ (tensV sp c₁ c₂) =
      Ξ₁ c₁ ⊗ₖ Ξ₂ (evV p₂ c₂) + (Ξ₁ c₁ * parityOpS q₁) ⊗ₖ Ξ₂ (odV p₂ c₂) := by
  have hsl : ∀ x₂, sliceV sp (tensV sp c₁ c₂) x₂ = c₂ x₂ • c₁ := by
    intro x₂; funext x₁; simp [sliceV, tensV, mul_comm]
  have hev : evV p₂ c₂ = ∑ x₂, (if p₂ x₂ = 0 then c₂ x₂ else 0) • Pi.single x₂ 1 := by
    funext y
    simp only [evV, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hod : odV p₂ c₂ = ∑ x₂, (if p₂ x₂ = 0 then 0 else c₂ x₂) • Pi.single x₂ 1 := by
    funext y
    simp only [odV, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change ∑ x₂, (Ξ₁ (sliceV sp (tensV sp c₁ c₂) x₂) * gPow q₁ (p₂ x₂)) ⊗ₖ Ξ₂ (Pi.single x₂ 1) = _
  rw [hev, hod, map_sum, map_sum, kronecker_finsum, kronecker_finsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [hsl, map_smul, map_smul, map_smul, Matrix.smul_mul, Matrix.smul_kronecker, Matrix.kronecker_smul,
    Matrix.kronecker_smul]
  unfold gPow
  by_cases h : p₂ x₂ = 0 <;> simp [h]


/-! ### Parities -/

/-- The parity operator squares to `1`. -/
theorem parityOpS_sq_koszul {S : Type} [Fintype S] [DecidableEq S] (q : S → ZMod 2) :
    parityOpS q * parityOpS q = 1 := by
  unfold parityOpS
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext s
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- `γ^{b}` commutes with `γ`. -/
theorem gPow_comm {S : Type} [Fintype S] [DecidableEq S] (q : S → ZMod 2) (b : ZMod 2) :
    gPow q b * parityOpS q = parityOpS q * gPow q b := by
  unfold gPow; split_ifs <;> simp

/-- A parity is `0` or `1`. -/
theorem zmod2_cases_koszul (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- `γ^{a} γ^{b} = γ^{a + b}`. -/
theorem gPow_mul {S : Type} [Fintype S] [DecidableEq S] (q : S → ZMod 2) (a b : ZMod 2) :
    gPow q a * gPow q b = gPow q (a + b) := by
  unfold gPow
  rcases zmod2_cases_koszul a with rfl | rfl <;> rcases zmod2_cases_koszul b with rfl | rfl <;>
    simp [parityOpS_sq_koszul, show (1 + 1 : ZMod 2) = 0 from rfl]

theorem zmod2_add_self_koszul (a : ZMod 2) : a + a = 0 := by rcases zmod2_cases_koszul a with rfl | rfl <;> decide

/-- The sign `(-1)^{a}` of a parity. -/
def zSign (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

theorem zSign_eq_pow (a : ZMod 2) : (-1 : ℂ) ^ a.val = zSign a := by
  rcases zmod2_cases_koszul a with rfl | rfl
  · simp [zSign]
  · rw [show ZMod.val (1 : ZMod 2) = 1 from rfl, pow_one]; simp [zSign]

theorem zSign_add (a b : ZMod 2) : zSign (a + b) = zSign a * zSign b := by
  rcases zmod2_cases_koszul a with rfl | rfl <;> rcases zmod2_cases_koszul b with rfl | rfl <;>
    simp [zSign, show (1 + 1 : ZMod 2) = 0 from rfl]

theorem zSign_mul_self (a : ZMod 2) : zSign a * zSign a = 1 := by
  rcases zmod2_cases_koszul a with rfl | rfl <;> simp [zSign]

/-- A coordinate vector of parity `a`: `γ c = (-1)^a c`. -/
def IsHomV {Y : Type} [Fintype Y] [DecidableEq Y] (p : Y → ZMod 2) (a : ZMod 2) (c : Y → ℂ) : Prop :=
  parityOpS p *ᵥ c = zSign a • c

theorem parityOpS_mulVec {Y : Type} [Fintype Y] [DecidableEq Y] (p : Y → ZMod 2) (c : Y → ℂ) :
    parityOpS p *ᵥ c = fun y => zSign (p y) * c y := by
  funext y; simp [parityOpS, Matrix.mulVec_diagonal, zSign_eq_pow]

theorem evV_isHom {Y : Type} [Fintype Y] [DecidableEq Y] (p : Y → ZMod 2) (c : Y → ℂ) : IsHomV p 0 (evV p c) := by
  unfold IsHomV; rw [parityOpS_mulVec]; funext y
  simp only [evV, Pi.smul_apply, smul_eq_mul]
  rcases zmod2_cases_koszul (p y) with h | h <;> simp [h, zSign]

theorem odV_isHom {Y : Type} [Fintype Y] [DecidableEq Y] (p : Y → ZMod 2) (c : Y → ℂ) : IsHomV p 1 (odV p c) := by
  unfold IsHomV; rw [parityOpS_mulVec]; funext y
  simp only [odV, Pi.smul_apply, smul_eq_mul]
  rcases zmod2_cases_koszul (p y) with h | h <;> simp [h, zSign]

theorem evV_add_odV {Y : Type} (p : Y → ZMod 2) (c : Y → ℂ) : evV p c + odV p c = c := by
  funext y; simp only [evV, odV, Pi.add_apply]; split_ifs <;> simp

/-- The even and odd parts of a vector of parity `a`. -/
theorem evV_odV_of_isHom {Y : Type} [Fintype Y] [DecidableEq Y] {p : Y → ZMod 2} {a : ZMod 2} {c : Y → ℂ}
    (h : IsHomV p a c) : evV p c = (if a = 0 then c else 0) ∧ odV p c = (if a = 0 then 0 else c) := by
  have h' := congrFun h
  rw [parityOpS_mulVec] at h'
  have key : ∀ y, p y ≠ a → c y = 0 := by
    intro y hy
    have e := h' y
    simp only [Pi.smul_apply, smul_eq_mul] at e
    have e2 : (zSign (p y) - zSign a) * c y = 0 := by rw [sub_mul, e, sub_self]
    have hd : zSign (p y) - zSign a ≠ 0 := by
      rcases zmod2_cases_koszul a with ha | ha <;> rcases zmod2_cases_koszul (p y) with hp | hp
      · exact absurd (hp.trans ha.symm) hy
      · rw [ha, hp]; norm_num [zSign]
      · rw [ha, hp]; norm_num [zSign]
      · exact absurd (hp.trans ha.symm) hy
    exact (mul_eq_zero.mp e2).resolve_left hd
  constructor <;> funext y <;> simp only [evV, odV] <;>
    rcases zmod2_cases_koszul a with ha | ha <;> rcases zmod2_cases_koszul (p y) with hp | hp
  · simp [ha, hp]
  · simp [ha, hp, key y (by rw [hp, ha]; decide)]
  · simp [ha, hp, key y (by rw [hp, ha]; decide)]
  · simp [ha, hp]
  · simp [ha, hp]
  · simp [ha, hp, key y (by rw [hp, ha]; decide)]
  · simp [ha, hp, key y (by rw [hp, ha]; decide)]
  · simp [ha, hp]

/-- **The Koszul reading of a tensor with a homogeneous second factor**: `Ξ(c₁ ⊗ c₂) = Ξ₁ c₁ γ^{b} ⊗ Ξ₂ c₂`. -/
theorem koszulRead_tens_hom (sp : X ≃ X₁ × X₂) (p₂ : X₂ → ZMod 2) (q₁ : S₁ → ZMod 2)
    (Ξ₁ : (X₁ → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ) (Ξ₂ : (X₂ → ℂ) →ₗ[ℂ] Matrix S₂ S₂ ℂ) (c₁ : X₁ → ℂ) {b : ZMod 2}
    {c₂ : X₂ → ℂ} (h : IsHomV p₂ b c₂) :
    koszulRead sp p₂ q₁ Ξ₁ Ξ₂ (tensV sp c₁ c₂) = (Ξ₁ c₁ * gPow q₁ b) ⊗ₖ Ξ₂ c₂ := by
  rw [koszulRead_tens, (evV_odV_of_isHom h).1, (evV_odV_of_isHom h).2]
  unfold gPow
  rcases zmod2_cases_koszul b with rfl | rfl
  · simp
  · simp [show (1 : ZMod 2) ≠ 0 from by decide]

/-- The parity operator of a product of super spaces. -/
theorem parityOpS_prod (q₁ : S₁ → ZMod 2) (q₂ : S₂ → ZMod 2) :
    parityOpS (fun s : S₁ × S₂ => q₁ s.1 + q₂ s.2) = parityOpS q₁ ⊗ₖ parityOpS q₂ := by
  unfold parityOpS
  rw [Matrix.diagonal_kronecker_diagonal]
  congr 1
  funext s
  rw [zSign_eq_pow, zSign_eq_pow, zSign_eq_pow, zSign_add]

/-- **The Koszul reading carries the parity of the coordinates to the parity of `S₁ × S₂`.** -/
theorem koszulRead_parity (sp : X ≃ X₁ × X₂) (p₁ : X₁ → ZMod 2) (p₂ : X₂ → ZMod 2) (q₁ : S₁ → ZMod 2)
    (q₂ : S₂ → ZMod 2) (Ξ₁ : (X₁ → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ) (Ξ₂ : (X₂ → ℂ) →ₗ[ℂ] Matrix S₂ S₂ ℂ)
    (hp₁ : ∀ c, Ξ₁ (parityOpS p₁ *ᵥ c) = parityOpS q₁ * Ξ₁ c * parityOpS q₁)
    (hp₂ : ∀ c, Ξ₂ (parityOpS p₂ *ᵥ c) = parityOpS q₂ * Ξ₂ c * parityOpS q₂) (c : X → ℂ) :
    koszulRead sp p₂ q₁ Ξ₁ Ξ₂ (parityOpS (fun x => p₁ (sp x).1 + p₂ (sp x).2) *ᵥ c) =
      parityOpS (fun s : S₁ × S₂ => q₁ s.1 + q₂ s.2) * koszulRead sp p₂ q₁ Ξ₁ Ξ₂ c *
        parityOpS (fun s : S₁ × S₂ => q₁ s.1 + q₂ s.2) := by
  have hsl : ∀ x₂, sliceV sp (parityOpS (fun x => p₁ (sp x).1 + p₂ (sp x).2) *ᵥ c) x₂ =
      zSign (p₂ x₂) • (parityOpS p₁ *ᵥ sliceV sp c x₂) := by
    intro x₂
    funext x₁
    simp only [sliceV, parityOpS_mulVec, Equiv.apply_symm_apply, zSign_add, Pi.smul_apply, smul_eq_mul]
    ring
  have hδ : ∀ x₂ : X₂, parityOpS q₂ * Ξ₂ (Pi.single x₂ 1) * parityOpS q₂ = zSign (p₂ x₂) • Ξ₂ (Pi.single x₂ 1) := by
    intro x₂
    rw [← hp₂, ← map_smul]
    congr 1
    funext y
    rw [parityOpS_mulVec]
    by_cases hy : y = x₂
    · subst hy; simp
    · simp [Pi.single_apply, hy]
  rw [parityOpS_prod]
  change ∑ x₂, _ = (parityOpS q₁ ⊗ₖ parityOpS q₂) * (∑ x₂, _) * (parityOpS q₁ ⊗ₖ parityOpS q₂)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [hsl, map_smul, hp₁, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hδ, Matrix.kronecker_smul,
    Matrix.smul_mul, Matrix.smul_kronecker]
  congr 2
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, gPow_comm]

/-! ### The product -/

section Product

variable {Y₁ Y₂ Y : Type} [Fintype Y₁] [Fintype Y₂] [Fintype Y]

theorem mulBy_add_left {Z ZZ : Type} [Fintype ZZ] (μ : Matrix Z ZZ ℂ) (spl : ZZ ≃ Z × Z) (c c' d : Z → ℂ) :
    mulBy μ spl (c + c') d = mulBy μ spl c d + mulBy μ spl c' d := by
  unfold mulBy; rw [← Matrix.mulVec_add]; congr 1; funext s; simp [add_mul]

theorem mulBy_add_right {Z ZZ : Type} [Fintype ZZ] (μ : Matrix Z ZZ ℂ) (spl : ZZ ≃ Z × Z) (c d d' : Z → ℂ) :
    mulBy μ spl c (d + d') = mulBy μ spl c d + mulBy μ spl c d' := by
  unfold mulBy; rw [← Matrix.mulVec_add]; congr 1; funext s; simp [mul_add]

theorem mulBy_smul_left {Z ZZ : Type} [Fintype ZZ] (μ : Matrix Z ZZ ℂ) (spl : ZZ ≃ Z × Z) (a : ℂ) (c d : Z → ℂ) :
    mulBy μ spl (a • c) d = a • mulBy μ spl c d := by
  unfold mulBy; rw [← Matrix.mulVec_smul]; congr 1; funext s; simp [mul_assoc]

theorem mulBy_smul_right {Z ZZ : Type} [Fintype ZZ] (μ : Matrix Z ZZ ℂ) (spl : ZZ ≃ Z × Z) (a : ℂ) (c d : Z → ℂ) :
    mulBy μ spl c (a • d) = a • mulBy μ spl c d := by
  unfold mulBy; rw [← Matrix.mulVec_smul]; congr 1; funext s; simp; ring

theorem mulBy_zero_left {Z ZZ : Type} [Fintype ZZ] (μ : Matrix Z ZZ ℂ) (spl : ZZ ≃ Z × Z) (d : Z → ℂ) :
    mulBy μ spl 0 d = 0 := by
  have h := mulBy_smul_left μ spl 0 0 d; simpa using h

theorem mulBy_zero_right {Z ZZ : Type} [Fintype ZZ] (μ : Matrix Z ZZ ℂ) (spl : ZZ ≃ Z × Z) (c : Z → ℂ) :
    mulBy μ spl c 0 = 0 := by
  have h := mulBy_smul_right μ spl 0 c 0; simpa using h

theorem tensV_add_left (sp : X ≃ X₁ × X₂) (c c' : X₁ → ℂ) (d : X₂ → ℂ) :
    tensV sp (c + c') d = tensV sp c d + tensV sp c' d := by funext s; simp [tensV, add_mul]

theorem tensV_add_right (sp : X ≃ X₁ × X₂) (c : X₁ → ℂ) (d d' : X₂ → ℂ) :
    tensV sp c (d + d') = tensV sp c d + tensV sp c d' := by funext s; simp [tensV, mul_add]

theorem tensV_zero_left (sp : X ≃ X₁ × X₂) (d : X₂ → ℂ) : tensV sp 0 d = 0 := by funext s; simp [tensV]

theorem tensV_zero_right (sp : X ≃ X₁ × X₂) (c : X₁ → ℂ) : tensV sp c 0 = 0 := by funext s; simp [tensV]

/-- A reading carrying the parity of the coordinates to the parity of `S` (anti)commutes a homogeneous element with
`γ`: `γ Ξ(d) = (-1)^{a} Ξ(d) γ`. -/
theorem read_parity_comm {Z S : Type} [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S] {p : Z → ZMod 2}
    {q : S → ZMod 2} {Ξ : (Z → ℂ) →ₗ[ℂ] Matrix S S ℂ}
    (hp : ∀ c, Ξ (parityOpS p *ᵥ c) = parityOpS q * Ξ c * parityOpS q) {a : ZMod 2} {d : Z → ℂ}
    (hd : IsHomV p a d) (b : ZMod 2) :
    gPow q b * Ξ d = zSign (a * b) • (Ξ d * gPow q b) := by
  rcases zmod2_cases_koszul b with rfl | rfl
  · simp [gPow, zSign]
  · have h := hp d
    rw [hd, map_smul] at h
    have h2 := congrArg (· * parityOpS q) h
    simp only [Matrix.smul_mul, Matrix.mul_assoc, parityOpS_sq_koszul, Matrix.mul_one] at h2
    simp only [gPow, show (1 : ZMod 2) ≠ 0 from by decide, if_false, mul_one]
    rw [← h2]

/-- The product of two homogeneous vectors is homogeneous when the product is even. -/
theorem mulBy_isHom {Z ZZ : Type} [Fintype Z] [DecidableEq Z] [Fintype ZZ] {p : Z → ZMod 2} {μ : Matrix Z ZZ ℂ}
    {spl : ZZ ≃ Z × Z} (hμ : ∀ c d, parityOpS p *ᵥ mulBy μ spl c d = mulBy μ spl (parityOpS p *ᵥ c) (parityOpS p *ᵥ d))
    {a b : ZMod 2} {c d : Z → ℂ} (hc : IsHomV p a c) (hd : IsHomV p b d) : IsHomV p (a + b) (mulBy μ spl c d) := by
  unfold IsHomV at *
  rw [hμ, hc, hd, mulBy_smul_left, mulBy_smul_right, smul_smul, zSign_add]

end Product

section Glue

variable {Y₁ Y₂ Y : Type} [Fintype Y₁] [Fintype Y₂] [Fintype Y]
  (sp : X ≃ X₁ × X₂) (p₁ : X₁ → ZMod 2) (p₂ : X₂ → ZMod 2) (q₁ : S₁ → ZMod 2) (q₂ : S₂ → ZMod 2)
  (Ξ₁ : (X₁ → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ) (Ξ₂ : (X₂ → ℂ) →ₗ[ℂ] Matrix S₂ S₂ ℂ)
  (μ₁ : Matrix X₁ Y₁ ℂ) (spl₁ : Y₁ ≃ X₁ × X₁) (μ₂ : Matrix X₂ Y₂ ℂ) (spl₂ : Y₂ ≃ X₂ × X₂)
  (μ : Matrix X Y ℂ) (spl : Y ≃ X × X) (V₁ : Submodule ℂ (X₁ → ℂ)) (V₂ : Submodule ℂ (X₂ → ℂ))

/-- **The graded product of two coordinate algebras**: the product of `X` on tensors is the product on the factors,
with the sign `(-1)^{|c₂| |d₁|}` of the signed exchange of `c₂` and `d₁`. -/
def GradedGlue : Prop :=
  ∀ c₁ c₂ d₁ d₂, mulBy μ spl (tensV sp c₁ c₂) (tensV sp d₁ d₂) =
    tensV sp (mulBy μ₁ spl₁ c₁ d₁) (mulBy μ₂ spl₂ c₂ d₂) -
      (2 : ℂ) • tensV sp (mulBy μ₁ spl₁ c₁ (odV p₁ d₁)) (mulBy μ₂ spl₂ (odV p₂ c₂) d₂)

/-- The product of `X` at tensors of homogeneous vectors. -/
theorem gradedGlue_hom (hg : GradedGlue sp p₁ p₂ μ₁ spl₁ μ₂ spl₂ μ spl) {a b : ZMod 2} (c₁ d₂ : _)
    {c₂ : X₂ → ℂ} {d₁ : X₁ → ℂ} (hc₂ : IsHomV p₂ b c₂) (hd₁ : IsHomV p₁ a d₁) :
    mulBy μ spl (tensV sp c₁ c₂) (tensV sp d₁ d₂) =
      zSign (a * b) • tensV sp (mulBy μ₁ spl₁ c₁ d₁) (mulBy μ₂ spl₂ c₂ d₂) := by
  rw [hg, (evV_odV_of_isHom hc₂).2, (evV_odV_of_isHom hd₁).2]
  rcases zmod2_cases_koszul a with rfl | rfl <;> rcases zmod2_cases_koszul b with rfl | rfl <;>
    simp [zSign, mulBy_zero_left, mulBy_zero_right, tensV_zero_left, tensV_zero_right,
      show (1 : ZMod 2) ≠ 0 from by decide]
  funext s; simp; ring

include sp in
/-- **The Koszul reading is multiplicative at tensors of homogeneous vectors of the two algebras.** -/
theorem koszulRead_mul_hom (hg : GradedGlue sp p₁ p₂ μ₁ spl₁ μ₂ spl₂ μ spl)
    (hm₁ : ∀ c ∈ V₁, ∀ d ∈ V₁, Ξ₁ (mulBy μ₁ spl₁ c d) = Ξ₁ c * Ξ₁ d)
    (hm₂ : ∀ c ∈ V₂, ∀ d ∈ V₂, Ξ₂ (mulBy μ₂ spl₂ c d) = Ξ₂ c * Ξ₂ d)
    (hp₁ : ∀ c, Ξ₁ (parityOpS p₁ *ᵥ c) = parityOpS q₁ * Ξ₁ c * parityOpS q₁)
    (hμ₂ : ∀ c d, parityOpS p₂ *ᵥ mulBy μ₂ spl₂ c d = mulBy μ₂ spl₂ (parityOpS p₂ *ᵥ c) (parityOpS p₂ *ᵥ d))
    {a b β : ZMod 2} {c₁ d₁ : X₁ → ℂ} {c₂ d₂ : X₂ → ℂ} (hc₁ : c₁ ∈ V₁) (hd₁ : d₁ ∈ V₁) (hc₂ : c₂ ∈ V₂)
    (hd₂ : d₂ ∈ V₂) (hc₂h : IsHomV p₂ b c₂) (hd₁h : IsHomV p₁ a d₁) (hd₂h : IsHomV p₂ β d₂) :
    koszulRead sp p₂ q₁ Ξ₁ Ξ₂ (mulBy μ spl (tensV sp c₁ c₂) (tensV sp d₁ d₂)) =
      koszulRead sp p₂ q₁ Ξ₁ Ξ₂ (tensV sp c₁ c₂) * koszulRead sp p₂ q₁ Ξ₁ Ξ₂ (tensV sp d₁ d₂) := by
  rw [gradedGlue_hom sp p₁ p₂ μ₁ spl₁ μ₂ spl₂ μ spl hg c₁ d₂ hc₂h hd₁h, map_smul,
    koszulRead_tens_hom sp p₂ q₁ Ξ₁ Ξ₂ _ (mulBy_isHom hμ₂ hc₂h hd₂h),
    koszulRead_tens_hom sp p₂ q₁ Ξ₁ Ξ₂ _ hc₂h, koszulRead_tens_hom sp p₂ q₁ Ξ₁ Ξ₂ _ hd₂h,
    ← Matrix.mul_kronecker_mul, hm₁ _ hc₁ _ hd₁, hm₂ _ hc₂ _ hd₂, ← gPow_mul,
    Matrix.mul_assoc (Ξ₁ c₁) (gPow q₁ b), ← Matrix.mul_assoc (gPow q₁ b), read_parity_comm hp₁ hd₁h b,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_kronecker]
  simp only [Matrix.mul_assoc]

end Glue

/-- The tensors of the vectors of two spaces of coordinates span the space of `X`. -/
def tensSpan (sp : X ≃ X₁ × X₂) (V₁ : Submodule ℂ (X₁ → ℂ)) (V₂ : Submodule ℂ (X₂ → ℂ)) : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ {c | ∃ c₁ ∈ V₁, ∃ c₂ ∈ V₂, c = tensV sp c₁ c₂}

theorem odV_eq_sub {Z : Type} (p : Z → ZMod 2) (c : Z → ℂ) : odV p c = c - evV p c := by
  rw [← evV_add_odV p c]; funext y; simp only [evV, odV, Pi.add_apply, Pi.sub_apply]; split_ifs <;> simp

section GlueMul

variable {Y₁ Y₂ Y : Type} [Fintype Y₁] [Fintype Y₂] [Fintype Y]
  (sp : X ≃ X₁ × X₂) (p₁ : X₁ → ZMod 2) (p₂ : X₂ → ZMod 2) (q₁ : S₁ → ZMod 2) (q₂ : S₂ → ZMod 2)
  (Ξ₁ : (X₁ → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ) (Ξ₂ : (X₂ → ℂ) →ₗ[ℂ] Matrix S₂ S₂ ℂ)
  (μ₁ : Matrix X₁ Y₁ ℂ) (spl₁ : Y₁ ≃ X₁ × X₁) (μ₂ : Matrix X₂ Y₂ ℂ) (spl₂ : Y₂ ≃ X₂ × X₂)
  (μ : Matrix X Y ℂ) (spl : Y ≃ X × X) (V₁ : Submodule ℂ (X₁ → ℂ)) (V₂ : Submodule ℂ (X₂ → ℂ))

include sp in
/-- **The Koszul reading is multiplicative** on the span of the tensors of the two coordinate algebras, when the
product of `X` is their graded product (Lemma 15.75 (T2e): the graded tensor product of the algebras `End(S_i)`). -/
theorem koszulRead_mul (hg : GradedGlue sp p₁ p₂ μ₁ spl₁ μ₂ spl₂ μ spl)
    (hm₁ : ∀ c ∈ V₁, ∀ d ∈ V₁, Ξ₁ (mulBy μ₁ spl₁ c d) = Ξ₁ c * Ξ₁ d)
    (hm₂ : ∀ c ∈ V₂, ∀ d ∈ V₂, Ξ₂ (mulBy μ₂ spl₂ c d) = Ξ₂ c * Ξ₂ d)
    (hp₁ : ∀ c, Ξ₁ (parityOpS p₁ *ᵥ c) = parityOpS q₁ * Ξ₁ c * parityOpS q₁)
    (hμ₂ : ∀ c d, parityOpS p₂ *ᵥ mulBy μ₂ spl₂ c d = mulBy μ₂ spl₂ (parityOpS p₂ *ᵥ c) (parityOpS p₂ *ᵥ d))
    (hev₁ : ∀ c ∈ V₁, evV p₁ c ∈ V₁) (hev₂ : ∀ c ∈ V₂, evV p₂ c ∈ V₂) :
    ∀ c ∈ tensSpan sp V₁ V₂, ∀ d ∈ tensSpan sp V₁ V₂,
      koszulRead sp p₂ q₁ Ξ₁ Ξ₂ (mulBy μ spl c d) =
        koszulRead sp p₂ q₁ Ξ₁ Ξ₂ c * koszulRead sp p₂ q₁ Ξ₁ Ξ₂ d := by
  set Ξ := koszulRead sp p₂ q₁ Ξ₁ Ξ₂
  let Pr : (X → ℂ) → (X → ℂ) → Prop := fun c d => Ξ (mulBy μ spl c d) = Ξ c * Ξ d
  have addL : ∀ c c' d, Pr c d → Pr c' d → Pr (c + c') d := by
    intro c c' d h h'; simp only [Pr] at *; rw [mulBy_add_left, map_add, map_add, h, h', Matrix.add_mul]
  have addR : ∀ c d d', Pr c d → Pr c d' → Pr c (d + d') := by
    intro c d d' h h'; simp only [Pr] at *; rw [mulBy_add_right, map_add, map_add, h, h', Matrix.mul_add]
  have smulL : ∀ (a : ℂ) c d, Pr c d → Pr (a • c) d := by
    intro a c d h; simp only [Pr] at *; rw [mulBy_smul_left, map_smul, map_smul, h, Matrix.smul_mul]
  have smulR : ∀ (a : ℂ) c d, Pr c d → Pr c (a • d) := by
    intro a c d h; simp only [Pr] at *; rw [mulBy_smul_right, map_smul, map_smul, h, Matrix.mul_smul]
  have zeroL : ∀ d, Pr 0 d := by intro d; simp only [Pr]; rw [mulBy_zero_left, map_zero, Matrix.zero_mul]
  have zeroR : ∀ c, Pr c 0 := by intro c; simp only [Pr]; rw [mulBy_zero_right, map_zero, Matrix.mul_zero]
  have hod₁ : ∀ c ∈ V₁, odV p₁ c ∈ V₁ := fun c hc => by rw [odV_eq_sub]; exact V₁.sub_mem hc (hev₁ c hc)
  have hod₂ : ∀ c ∈ V₂, odV p₂ c ∈ V₂ := fun c hc => by rw [odV_eq_sub]; exact V₂.sub_mem hc (hev₂ c hc)
  have hom : ∀ {a b β : ZMod 2} {c₁ d₁ : X₁ → ℂ} {c₂ d₂ : X₂ → ℂ}, c₁ ∈ V₁ → d₁ ∈ V₁ → c₂ ∈ V₂ → d₂ ∈ V₂ →
      IsHomV p₂ b c₂ → IsHomV p₁ a d₁ → IsHomV p₂ β d₂ → Pr (tensV sp c₁ c₂) (tensV sp d₁ d₂) :=
    fun hc₁ hd₁ hc₂ hd₂ h1 h2 h3 =>
      koszulRead_mul_hom sp p₁ p₂ q₁ Ξ₁ Ξ₂ μ₁ spl₁ μ₂ spl₂ μ spl V₁ V₂ hg hm₁ hm₂ hp₁ hμ₂ hc₁ hd₁ hc₂ hd₂ h1 h2 h3
  have gen : ∀ c₁ ∈ V₁, ∀ c₂ ∈ V₂, ∀ d₁ ∈ V₁, ∀ d₂ ∈ V₂, Pr (tensV sp c₁ c₂) (tensV sp d₁ d₂) := by
    intro c₁ hc₁ c₂ hc₂ d₁ hd₁ d₂ hd₂
    have hR : ∀ c₂' ∈ V₂, ∀ {b : ZMod 2}, IsHomV p₂ b c₂' → Pr (tensV sp c₁ c₂') (tensV sp d₁ d₂) := by
      intro c₂' hc₂' b hb
      rw [← evV_add_odV p₁ d₁, tensV_add_left]
      refine addR _ _ _ ?_ ?_ <;> rw [← evV_add_odV p₂ d₂, tensV_add_right] <;> refine addR _ _ _ ?_ ?_
      · exact hom hc₁ (hev₁ _ hd₁) hc₂' (hev₂ _ hd₂) hb (evV_isHom _ _) (evV_isHom _ _)
      · exact hom hc₁ (hev₁ _ hd₁) hc₂' (hod₂ _ hd₂) hb (evV_isHom _ _) (odV_isHom _ _)
      · exact hom hc₁ (hod₁ _ hd₁) hc₂' (hev₂ _ hd₂) hb (odV_isHom _ _) (evV_isHom _ _)
      · exact hom hc₁ (hod₁ _ hd₁) hc₂' (hod₂ _ hd₂) hb (odV_isHom _ _) (odV_isHom _ _)
    rw [← evV_add_odV p₂ c₂, tensV_add_right]
    exact addL _ _ _ (hR _ (hev₂ _ hc₂) (evV_isHom _ _)) (hR _ (hod₂ _ hc₂) (odV_isHom _ _))
  have step1 : ∀ d₁ ∈ V₁, ∀ d₂ ∈ V₂, ∀ c ∈ tensSpan sp V₁ V₂, Pr c (tensV sp d₁ d₂) := by
    intro d₁ hd₁ d₂ hd₂ c hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hx
      exact gen c₁ hc₁ c₂ hc₂ d₁ hd₁ d₂ hd₂
    | zero => exact zeroL _
    | add x y _ _ hx hy => exact addL _ _ _ hx hy
    | smul a x _ hx => exact smulL _ _ _ hx
  intro c hc d hd
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := hx
    exact step1 d₁ hd₁ d₂ hd₂ c hc
  | zero => exact zeroR _
  | add x y _ _ hx hy => exact addR _ _ _ hx hy
  | smul a x _ hx => exact smulR _ _ _ hx

end GlueMul

/-! ### The bijection onto all matrices -/

/-- The dimension of a space read bijectively as all matrices of `S`. -/
theorem finrank_of_bijOn {Z S : Type} [Fintype Z] [Fintype S] [DecidableEq S] {Ξ : (Z → ℂ) →ₗ[ℂ] Matrix S S ℂ}
    {V : Submodule ℂ (Z → ℂ)} (h : Set.BijOn Ξ V Set.univ) :
    Module.finrank ℂ V = Fintype.card S * Fintype.card S := by
  have hb : Function.Bijective (Ξ.domRestrict V) := by
    refine ⟨fun x y hxy => Subtype.ext (h.injOn x.2 y.2 hxy), fun M => ?_⟩
    obtain ⟨x, hx, rfl⟩ := h.surjOn (Set.mem_univ M)
    exact ⟨⟨x, hx⟩, rfl⟩
  rw [(LinearEquiv.ofBijective _ hb).finrank_eq, Module.finrank_matrix, Module.finrank_self, mul_one]

/-- The even part `c⁺ = ½(c + γ c)`. -/
theorem evV_eq_half {Z : Type} [Fintype Z] [DecidableEq Z] (p : Z → ZMod 2) (c : Z → ℂ) :
    evV p c = (1 / 2 : ℂ) • (c + parityOpS p *ᵥ c) := by
  rw [parityOpS_mulVec]; funext y
  simp only [evV, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rcases zmod2_cases_koszul (p y) with h | h <;> simp [h, zSign] <;> ring

/-- The odd part `c⁻ = ½(c - γ c)`. -/
theorem odV_eq_half {Z : Type} [Fintype Z] [DecidableEq Z] (p : Z → ZMod 2) (c : Z → ℂ) :
    odV p c = (1 / 2 : ℂ) • (c - parityOpS p *ᵥ c) := by
  rw [parityOpS_mulVec]; funext y
  simp only [odV, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rcases zmod2_cases_koszul (p y) with h | h <;> simp [h, zSign] <;> ring

/-- A matrix unit of a super space has the parity of its two indices. -/
theorem parityOpS_single_conj {S : Type} [Fintype S] [DecidableEq S] (q : S → ZMod 2) (a b : S) :
    parityOpS q * Matrix.single a b (1 : ℂ) * parityOpS q = zSign (q a + q b) • Matrix.single a b (1 : ℂ) := by
  ext i j
  simp only [parityOpS, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply, Matrix.smul_apply,
    smul_eq_mul, zSign_eq_pow, zSign_add]
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp [h]

/-- **A homogeneous matrix is the reading of a homogeneous vector of the space.** -/
theorem exists_hom_read {Z S : Type} [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S] {p : Z → ZMod 2}
    {q : S → ZMod 2} {Ξ : (Z → ℂ) →ₗ[ℂ] Matrix S S ℂ} {V : Submodule ℂ (Z → ℂ)} (hb : Set.BijOn Ξ V Set.univ)
    (hp : ∀ c, Ξ (parityOpS p *ᵥ c) = parityOpS q * Ξ c * parityOpS q) (hev : ∀ c ∈ V, evV p c ∈ V)
    {π : ZMod 2} {E : Matrix S S ℂ} (hE : parityOpS q * E * parityOpS q = zSign π • E) :
    ∃ c ∈ V, IsHomV p π c ∧ Ξ c = E := by
  obtain ⟨c, hc, hcE⟩ := hb.surjOn (Set.mem_univ E)
  have hod : odV p c ∈ V := by rw [odV_eq_sub]; exact V.sub_mem hc (hev c hc)
  rcases zmod2_cases_koszul π with rfl | rfl
  · refine ⟨evV p c, hev c hc, evV_isHom _ _, ?_⟩
    rw [evV_eq_half, map_smul, map_add, hp, hcE, hE]
    simp [zSign]; rw [← add_smul]; norm_num
  · refine ⟨odV p c, hod, odV_isHom _ _, ?_⟩
    rw [odV_eq_half, map_smul, map_sub, hp, hcE, hE]
    simp [zSign]; rw [← add_smul]; norm_num

/-- **The Koszul reading is onto all matrices of `S₁ × S₂`.** -/
theorem koszulRead_surj (sp : X ≃ X₁ × X₂) (p₁ : X₁ → ZMod 2) (p₂ : X₂ → ZMod 2) (q₁ : S₁ → ZMod 2) (q₂ : S₂ → ZMod 2)
    {Ξ₁ : (X₁ → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ} {Ξ₂ : (X₂ → ℂ) →ₗ[ℂ] Matrix S₂ S₂ ℂ}
    {V₁ : Submodule ℂ (X₁ → ℂ)} {V₂ : Submodule ℂ (X₂ → ℂ)}
    (hb₁ : Set.BijOn Ξ₁ V₁ Set.univ) (hb₂ : Set.BijOn Ξ₂ V₂ Set.univ)
    (hp₂ : ∀ c, Ξ₂ (parityOpS p₂ *ᵥ c) = parityOpS q₂ * Ξ₂ c * parityOpS q₂) (hev₂ : ∀ c ∈ V₂, evV p₂ c ∈ V₂)
    (M : Matrix (S₁ × S₂) (S₁ × S₂) ℂ) :
    ∃ c ∈ tensSpan sp V₁ V₂, koszulRead sp p₂ q₁ Ξ₁ Ξ₂ c = M := by
  have hunit : ∀ a a' : S₁, ∀ b b' : S₂, ∃ c ∈ tensSpan sp V₁ V₂,
      koszulRead sp p₂ q₁ Ξ₁ Ξ₂ c = Matrix.single a a' (1 : ℂ) ⊗ₖ Matrix.single b b' (1 : ℂ) := by
    intro a a' b b'
    obtain ⟨c₂, hc₂, hh, hE⟩ := exists_hom_read hb₂ hp₂ hev₂ (parityOpS_single_conj q₂ b b')
    obtain ⟨c₁, hc₁, hE₁⟩ := hb₁.surjOn (Set.mem_univ (Matrix.single a a' (1 : ℂ) * gPow q₁ (q₂ b + q₂ b')))
    refine ⟨tensV sp c₁ c₂, Submodule.subset_span ⟨c₁, hc₁, c₂, hc₂, rfl⟩, ?_⟩
    rw [koszulRead_tens_hom sp p₂ q₁ Ξ₁ Ξ₂ c₁ hh, hE₁, hE, Matrix.mul_assoc, gPow_mul,
      zmod2_add_self_koszul]
    simp [gPow]
  have hM : M = ∑ i : S₁ × S₂, ∑ j : S₁ × S₂, M i j • (Matrix.single i.1 j.1 (1 : ℂ) ⊗ₖ Matrix.single i.2 j.2 (1 : ℂ)) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
    · simp
    · intro j _ hj; simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, true_and]
      split_ifs with h1 h2 <;> simp_all [Prod.ext_iff]
    · simp
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ => ?_
      simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, true_and]
      split_ifs with h1 h2 <;> simp_all [Prod.ext_iff]
    · simp
  choose c hc hcM using hunit
  refine ⟨∑ i : S₁ × S₂, ∑ j : S₁ × S₂, M i j • c i.1 j.1 i.2 j.2,
    Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hc _ _ _ _), ?_⟩
  rw [map_sum]
  simp only [map_sum, map_smul, hcM]
  exact hM.symm

/-- The tensor of two combinations. -/
theorem tensV_sum_sum (sp : X ≃ X₁ × X₂) {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → ℂ) (x : ι → X₁ → ℂ)
    (b : κ → ℂ) (y : κ → X₂ → ℂ) :
    tensV sp (∑ i, a i • x i : X₁ → ℂ) (∑ j, b j • y j : X₂ → ℂ) =
      ∑ i, ∑ j, (a i * b j) • (tensV sp (x i) (y j) : X → ℂ) := by
  funext s
  simp only [tensV, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

/-- The dimension of the span of the tensors is at most the product of the dimensions. -/
theorem finrank_tensSpan_le (sp : X ≃ X₁ × X₂) (V₁ : Submodule ℂ (X₁ → ℂ)) (V₂ : Submodule ℂ (X₂ → ℂ)) :
    Module.finrank ℂ (tensSpan sp V₁ V₂) ≤ Module.finrank ℂ V₁ * Module.finrank ℂ V₂ := by
  set b₁ := Module.finBasis ℂ V₁
  set b₂ := Module.finBasis ℂ V₂
  have hle : tensSpan sp V₁ V₂ ≤
      Submodule.span ℂ (Set.range fun ij : Fin (Module.finrank ℂ V₁) × Fin (Module.finrank ℂ V₂) =>
        tensV sp (b₁ ij.1 : X₁ → ℂ) (b₂ ij.2 : X₂ → ℂ)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩
    have e₁ : c₁ = ∑ i, b₁.repr ⟨c₁, hc₁⟩ i • (b₁ i : X₁ → ℂ) := by
      have := congrArg Subtype.val (b₁.sum_repr ⟨c₁, hc₁⟩)
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    have e₂ : c₂ = ∑ j, b₂.repr ⟨c₂, hc₂⟩ j • (b₂ j : X₂ → ℂ) := by
      have := congrArg Subtype.val (b₂.sum_repr ⟨c₂, hc₂⟩)
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    rw [e₁, e₂, tensV_sum_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  calc Module.finrank ℂ (tensSpan sp V₁ V₂) ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range fun ij :
        Fin (Module.finrank ℂ V₁) × Fin (Module.finrank ℂ V₂) => tensV sp (b₁ ij.1 : X₁ → ℂ) (b₂ ij.2 : X₂ → ℂ))) :=
        Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin (Module.finrank ℂ V₁) × Fin (Module.finrank ℂ V₂)) := finrank_range_le_card _
    _ = _ := by simp

/-- **The Koszul reading is a bijection of the span of the tensors onto all matrices of `S₁ × S₂`.** -/
theorem koszulRead_bijOn (sp : X ≃ X₁ × X₂) (p₁ : X₁ → ZMod 2) (p₂ : X₂ → ZMod 2) (q₁ : S₁ → ZMod 2)
    (q₂ : S₂ → ZMod 2) {Ξ₁ : (X₁ → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ} {Ξ₂ : (X₂ → ℂ) →ₗ[ℂ] Matrix S₂ S₂ ℂ}
    {V₁ : Submodule ℂ (X₁ → ℂ)} {V₂ : Submodule ℂ (X₂ → ℂ)}
    (hb₁ : Set.BijOn Ξ₁ V₁ Set.univ) (hb₂ : Set.BijOn Ξ₂ V₂ Set.univ)
    (hp₂ : ∀ c, Ξ₂ (parityOpS p₂ *ᵥ c) = parityOpS q₂ * Ξ₂ c * parityOpS q₂) (hev₂ : ∀ c ∈ V₂, evV p₂ c ∈ V₂) :
    Set.BijOn (koszulRead sp p₂ q₁ Ξ₁ Ξ₂) (tensSpan sp V₁ V₂) Set.univ := by
  set Ξ := koszulRead sp p₂ q₁ Ξ₁ Ξ₂
  set f := Ξ.domRestrict (tensSpan sp V₁ V₂)
  have hs : Function.Surjective f := by
    intro M
    obtain ⟨c, hc, hcM⟩ := koszulRead_surj sp p₁ p₂ q₁ q₂ hb₁ hb₂ hp₂ hev₂ M
    exact ⟨⟨c, hc⟩, hcM⟩
  have hdim : Module.finrank ℂ (tensSpan sp V₁ V₂) = Module.finrank ℂ (Matrix (S₁ × S₂) (S₁ × S₂) ℂ) := by
    refine le_antisymm ?_ ?_
    · refine (finrank_tensSpan_le sp V₁ V₂).trans ?_
      rw [finrank_of_bijOn hb₁, finrank_of_bijOn hb₂, Module.finrank_matrix, Module.finrank_self, Fintype.card_prod]
      ring_nf; exact le_rfl
    · exact LinearMap.finrank_le_finrank_of_surjective hs
  have hi : Function.Injective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs
  refine ⟨fun _ _ => Set.mem_univ _, fun x hx y hy hxy => ?_, fun M _ => ?_⟩
  · have := hi (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy
    exact congrArg Subtype.val this
  · obtain ⟨⟨c, hc⟩, hcM⟩ := hs M
    exact ⟨c, hc, hcM⟩

/-! ### The unit, the range of the product projection, and the trace -/

/-- **The Koszul reading carries the tensor of the units to the unit.** -/
theorem koszulRead_unit (sp : X ≃ X₁ × X₂) (p₂ : X₂ → ZMod 2) (q₁ : S₁ → ZMod 2)
    (Ξ₁ : (X₁ → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ) (Ξ₂ : (X₂ → ℂ) →ₗ[ℂ] Matrix S₂ S₂ ℂ) {u₁ : X₁ → ℂ} {u₂ : X₂ → ℂ}
    (hu₂ : IsHomV p₂ 0 u₂) (h₁ : Ξ₁ u₁ = 1) (h₂ : Ξ₂ u₂ = 1) :
    koszulRead sp p₂ q₁ Ξ₁ Ξ₂ (tensV sp u₁ u₂) = 1 := by
  rw [koszulRead_tens_hom sp p₂ q₁ Ξ₁ Ξ₂ u₁ hu₂, h₁, h₂]
  simp [gPow, Matrix.one_kronecker_one]

/-- The product of two coordinate projections acts on tensors factor by factor. -/
theorem kron_mulVec_tensV (sp : X ≃ X₁ × X₂) (Q₁ : Matrix X₁ X₁ ℂ) (Q₂ : Matrix X₂ X₂ ℂ) (x : X₁ → ℂ) (y : X₂ → ℂ) :
    (Q₁ ⊗ₖ Q₂).submatrix sp sp *ᵥ tensV sp x y = tensV sp (Q₁ *ᵥ x) (Q₂ *ᵥ y) := by
  funext s
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, tensV]
  rw [← Equiv.sum_comp sp.symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

/-- **The range of the product of two coordinate projections is the span of the tensors of their ranges.** -/
theorem tensSpan_range_kron (sp : X ≃ X₁ × X₂) (Q₁ : Matrix X₁ X₁ ℂ) (Q₂ : Matrix X₂ X₂ ℂ) :
    tensSpan sp (LinearMap.range (Matrix.toLin' Q₁)) (LinearMap.range (Matrix.toLin' Q₂)) =
      LinearMap.range (Matrix.toLin' ((Q₁ ⊗ₖ Q₂).submatrix sp sp)) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact ⟨tensV sp x y, by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, kron_mulVec_tensV]⟩
  · rintro _ ⟨z, rfl⟩
    have hz : z = ∑ a : X₁, ∑ b : X₂, z (sp.symm (a, b)) • tensV sp (Pi.single a 1) (Pi.single b 1) := by
      funext s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensV, Pi.single_apply, mul_ite, mul_one, mul_zero,
        ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single (sp s).1, Finset.sum_eq_single (sp s).2] <;> simp
    rw [hz, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨_, ⟨Pi.single a 1, rfl⟩, _, ⟨Pi.single b 1, rfl⟩, by
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, kron_mulVec_tensV]⟩

/-- The inner product of two tensors. -/
theorem dot_tensV (sp : X ≃ X₁ × X₂) (u₁ c₁ : X₁ → ℂ) (u₂ c₂ : X₂ → ℂ) :
    star (tensV sp u₁ u₂) ⬝ᵥ tensV sp c₁ c₂ = (star u₁ ⬝ᵥ c₁) * (star u₂ ⬝ᵥ c₂) := by
  simp only [dotProduct, tensV, Pi.star_apply, star_mul']
  rw [← Equiv.sum_comp sp.symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

/-- An even and an odd vector are orthogonal. -/
theorem dot_even_odd {Y : Type} [Fintype Y] [DecidableEq Y] {p : Y → ZMod 2} {u c : Y → ℂ} (hu : IsHomV p 0 u)
    (hc : IsHomV p 1 c) : star u ⬝ᵥ c = 0 := by
  have h1 := (evV_odV_of_isHom hu).1
  have h2 := (evV_odV_of_isHom hc).2
  simp only [ite_true, show (1 : ZMod 2) ≠ 0 from by decide, ite_false] at h1 h2
  rw [← h1, ← h2]
  simp only [dotProduct, evV, odV, Pi.star_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  split_ifs <;> simp

/-- An odd matrix has trace `0`. -/
theorem trace_odd {S : Type} [Fintype S] [DecidableEq S] {q : S → ZMod 2} {M : Matrix S S ℂ}
    (h : parityOpS q * M * parityOpS q = -M) : Matrix.trace M = 0 := by
  have e : Matrix.trace M = Matrix.trace (parityOpS q * M * parityOpS q) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, parityOpS_sq_koszul, Matrix.one_mul]
  rw [h, Matrix.trace_neg] at e
  linear_combination e / 2

/-- **The adjoint of the unit is the trace on the even part**, for the Koszul reading, from the two factors (Lemma
15.75 (T2e), *the closure from the left*: the adjoint of the unit of each factor is the trace of `End(S_i)`). -/
theorem koszulRead_unit_trace (sp : X ≃ X₁ × X₂) (p₁ : X₁ → ZMod 2) (p₂ : X₂ → ZMod 2) (q₁ : S₁ → ZMod 2)
    (q₂ : S₂ → ZMod 2) {Ξ₁ : (X₁ → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ} {Ξ₂ : (X₂ → ℂ) →ₗ[ℂ] Matrix S₂ S₂ ℂ}
    {V₁ : Submodule ℂ (X₁ → ℂ)} {V₂ : Submodule ℂ (X₂ → ℂ)} {u₁ : X₁ → ℂ} {u₂ : X₂ → ℂ}
    (hu₁ : IsHomV p₁ 0 u₁) (hu₂ : IsHomV p₂ 0 u₂)
    (hp₂ : ∀ c, Ξ₂ (parityOpS p₂ *ᵥ c) = parityOpS q₂ * Ξ₂ c * parityOpS q₂)
    (hev₁ : ∀ c ∈ V₁, evV p₁ c ∈ V₁) (hev₂ : ∀ c ∈ V₂, evV p₂ c ∈ V₂)
    (hN₁ : ∀ c ∈ V₁, parityOpS p₁ *ᵥ c = c → star u₁ ⬝ᵥ c = Matrix.trace (Ξ₁ c))
    (hN₂ : ∀ c ∈ V₂, parityOpS p₂ *ᵥ c = c → star u₂ ⬝ᵥ c = Matrix.trace (Ξ₂ c)) :
    ∀ c ∈ tensSpan sp V₁ V₂, parityOpS (fun x => p₁ (sp x).1 + p₂ (sp x).2) *ᵥ c = c →
      star (tensV sp u₁ u₂) ⬝ᵥ c = Matrix.trace (koszulRead sp p₂ q₁ Ξ₁ Ξ₂ c) := by
  set p : X → ZMod 2 := fun x => p₁ (sp x).1 + p₂ (sp x).2
  set Ξ := koszulRead sp p₂ q₁ Ξ₁ Ξ₂
  -- both sides are linear; it suffices to compare them on the even parts of the generators
  let L : (X → ℂ) → ℂ := fun c => star (tensV sp u₁ u₂) ⬝ᵥ evV p c - Matrix.trace (Ξ (evV p c))
  have hLadd : ∀ c d, L (c + d) = L c + L d := by
    intro c d
    have : evV p (c + d) = evV p c + evV p d := by funext y; simp only [evV, Pi.add_apply]; split_ifs <;> simp
    simp only [L, this, dotProduct_add, map_add, Matrix.trace_add]; ring
  have hLsmul : ∀ (a : ℂ) c, L (a • c) = a * L c := by
    intro a c
    have : evV p (a • c) = a • evV p c := by funext y; simp only [evV, Pi.smul_apply]; split_ifs <;> simp
    simp only [L, this, dotProduct_smul, map_smul, Matrix.trace_smul, smul_eq_mul]; ring
  have hL0 : L 0 = 0 := by
    have := hLsmul 0 0; simpa using this
  have hod₁ : ∀ c ∈ V₁, odV p₁ c ∈ V₁ := fun c hc => by rw [odV_eq_sub]; exact V₁.sub_mem hc (hev₁ c hc)
  have hod₂ : ∀ c ∈ V₂, odV p₂ c ∈ V₂ := fun c hc => by rw [odV_eq_sub]; exact V₂.sub_mem hc (hev₂ c hc)
  have hpt : ∀ {a b : ZMod 2} {c₁ : X₁ → ℂ} {c₂ : X₂ → ℂ}, IsHomV p₁ a c₁ → IsHomV p₂ b c₂ →
      IsHomV p (a + b) (tensV sp c₁ c₂) := by
    intro a b c₁ c₂ h1 h2
    unfold IsHomV at *
    rw [parityOpS_mulVec] at *
    funext s
    have e1 := congrFun h1 (sp s).1
    have e2 := congrFun h2 (sp s).2
    simp only [Pi.smul_apply, smul_eq_mul, tensV] at *
    rw [zSign_add, zSign_add]
    calc zSign (p₁ (sp s).1) * zSign (p₂ (sp s).2) * (c₁ (sp s).1 * c₂ (sp s).2) =
        (zSign (p₁ (sp s).1) * c₁ (sp s).1) * (zSign (p₂ (sp s).2) * c₂ (sp s).2) := by ring
      _ = _ := by rw [e1, e2]; ring
  have hgen : ∀ {a b : ZMod 2} {c₁ : X₁ → ℂ} {c₂ : X₂ → ℂ}, c₁ ∈ V₁ → c₂ ∈ V₂ → IsHomV p₁ a c₁ →
      IsHomV p₂ b c₂ → L (tensV sp c₁ c₂) = 0 := by
    intro a b c₁ c₂ hc₁ hc₂ h1 h2
    have hh := hpt h1 h2
    rw [show L (tensV sp c₁ c₂) = star (tensV sp u₁ u₂) ⬝ᵥ evV p (tensV sp c₁ c₂) -
      Matrix.trace (Ξ (evV p (tensV sp c₁ c₂))) from rfl, (evV_odV_of_isHom hh).1]
    rcases zmod2_cases_koszul a with rfl | rfl <;> rcases zmod2_cases_koszul b with rfl | rfl
    · simp only [add_zero, if_true]
      rw [dot_tensV, koszulRead_tens_hom sp p₂ q₁ Ξ₁ Ξ₂ c₁ h2, Matrix.trace_kronecker,
        hN₁ c₁ hc₁ (by rw [h1]; simp [zSign]), hN₂ c₂ hc₂ (by rw [h2]; simp [zSign])]
      simp [gPow]
    · simp [show (0 + 1 : ZMod 2) ≠ 0 from by decide]
    · simp [show (1 + 0 : ZMod 2) ≠ 0 from by decide]
    · simp only [show (1 + 1 : ZMod 2) = 0 from by decide, if_true]
      rw [dot_tensV, dot_even_odd hu₁ h1, zero_mul, koszulRead_tens_hom sp p₂ q₁ Ξ₁ Ξ₂ c₁ h2,
        Matrix.trace_kronecker]
      have hodd : parityOpS q₂ * Ξ₂ c₂ * parityOpS q₂ = -Ξ₂ c₂ := by
        rw [← hp₂, h2, map_smul]; simp [zSign]
      rw [trace_odd hodd, mul_zero, sub_zero]
  have hgen' : ∀ c₁ ∈ V₁, ∀ c₂ ∈ V₂, L (tensV sp c₁ c₂) = 0 := by
    intro c₁ hc₁ c₂ hc₂
    rw [← evV_add_odV p₁ c₁, tensV_add_left, hLadd, ← evV_add_odV p₂ c₂, tensV_add_right, tensV_add_right,
      hLadd, hLadd, hgen (hev₁ _ hc₁) (hev₂ _ hc₂) (evV_isHom _ _) (evV_isHom _ _),
      hgen (hev₁ _ hc₁) (hod₂ _ hc₂) (evV_isHom _ _) (odV_isHom _ _),
      hgen (hod₁ _ hc₁) (hev₂ _ hc₂) (odV_isHom _ _) (evV_isHom _ _),
      hgen (hod₁ _ hc₁) (hod₂ _ hc₂) (odV_isHom _ _) (odV_isHom _ _)]
    ring
  have hall : ∀ c ∈ tensSpan sp V₁ V₂, L c = 0 := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem x hx => obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hx; exact hgen' c₁ hc₁ c₂ hc₂
    | zero => exact hL0
    | add x y _ _ hx hy => rw [hLadd, hx, hy, add_zero]
    | smul a x _ hx => rw [hLsmul, hx, mul_zero]
  intro c hc hceven
  have hev : evV p c = c := by
    have := (evV_odV_of_isHom (a := 0) (by unfold IsHomV; rw [hceven]; simp [zSign])).1
    simpa using this
  have := hall c hc
  simp only [L, hev] at this
  exact sub_eq_zero.mp this

end SymPlGH.Paper.Section15Steps
