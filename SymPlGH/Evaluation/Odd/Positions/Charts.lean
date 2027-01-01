module

public import SymPlGH.Evaluation.Odd.Structure.BankVectors
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym

/-!
# The two charts of a flat double-Hadamard form

Section 15 (the charts `√k H_t B_f` and `√k B_f H_t`
are orthonormal with common range, closed under products; the chart
`G_L(e_λ ⊗ e_y) = a^{1/2} P_λ Q_y`, `Tr(P_λ Q_y) = 1/a`, the
expansion of `Q_y P_λ` over the `P_κ Q_z` with `z` in the class of `y`, and closure of
`Z_R` under composition).

Coordinates. Rows (own coordinates) are `Λ × ρ`: a fine class `t` and a position `r`
in it, `|ρ| = h`. Columns are `𝒥 × σ`: an outer class `J` and a position `s`,
`|σ| = k = q / h`. The normalized matrix is
`L((t,r),(J,s)) = c K_t(r,J) A_J(t,s)` with `c² h k = 1` (`c = q^{-1/2}`) and flat complex
Hadamard factors (Section 15, the table: `L` is `U` in the first construction and `U^*`
in the second, with conjugated arrays). The fine projection `H_t` is the diagonal
projection on the rows of `t`; `B_f = |L f⟩⟨L f|` is the transported coordinate projection.

The Hilbert–Schmidt form is `⟨X, Y⟩ = Tr(X^* Y)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Positions

open Matrix
open scoped BigOperators ComplexConjugate

variable {Λ ρ 𝒥 σ : Type} [Fintype Λ] [Fintype ρ] [Fintype 𝒥] [Fintype σ]
  [DecidableEq Λ] [DecidableEq ρ] [DecidableEq 𝒥] [DecidableEq σ]

/-- A flat, normalized double-Hadamard form (Corollary 15.10 with the flatness of Lemma 15.8, normalized by
`c = q^{-1/2}`): `L((t,r),(J,s)) = c K_t(r,J) A_J(t,s)` with unimodular entries and
orthogonal rows and columns of every `K_t` and `A_J`. -/
structure FlatForm (L : Matrix (Λ × ρ) (𝒥 × σ) ℂ) where
  K : Λ → Matrix ρ 𝒥 ℂ
  A : 𝒥 → Matrix Λ σ ℂ
  c : ℝ
  factor : ∀ t r J s, L (t,r) (J,s) = (c : ℂ) * (K t r J * A J t s)
  flatK : ∀ t r J, K t r J * conj (K t r J) = 1
  flatA : ∀ J t s, A J t s * conj (A J t s) = 1
  rowK : ∀ t r r', ∑ J, K t r J * conj (K t r' J) = if r = r' then (Fintype.card 𝒥 : ℂ) else 0
  colK : ∀ t J J', ∑ r, conj (K t r J) * K t r J' = if J = J' then (Fintype.card ρ : ℂ) else 0
  rowA : ∀ J t t', ∑ s, A J t s * conj (A J t' s) = if t = t' then (Fintype.card σ : ℂ) else 0
  colA : ∀ J s s', ∑ t, conj (A J t s) * A J t s' = if s = s' then (Fintype.card Λ : ℂ) else 0
  card_ρ : Fintype.card ρ = Fintype.card 𝒥
  card_Λ : Fintype.card Λ = Fintype.card σ
  scale : (c : ℂ) ^ 2 * (Fintype.card ρ * Fintype.card σ) = 1

/-- The diagonal projection `H_t` onto the rows of the fine class `t`. -/
def fineP (t : Λ) : Matrix (Λ × ρ) (Λ × ρ) ℂ :=
  diagonal fun x => if x.1 = t then 1 else 0

/-- The column `L e_y`. -/
def col (L : Matrix (Λ × ρ) (𝒥 × σ) ℂ) (y : 𝒥 × σ) : Λ × ρ → ℂ := fun x => L x y

/-- The transported coordinate projection `B_y = |L e_y⟩⟨L e_y|` (`Q_y = U E_{yy} U^*`). -/
def coordP (L : Matrix (Λ × ρ) (𝒥 × σ) ℂ) (y : 𝒥 × σ) : Matrix (Λ × ρ) (Λ × ρ) ℂ :=
  vecMulVec (col L y) (star (col L y))

/-- The first chart `H_t B_y` (unscaled). -/
def chartL (L : Matrix (Λ × ρ) (𝒥 × σ) ℂ) (t : Λ) (y : 𝒥 × σ) : Matrix (Λ × ρ) (Λ × ρ) ℂ :=
  fineP t * coordP L y

/-- The second chart `B_y H_t` (unscaled). -/
def chartR (L : Matrix (Λ × ρ) (𝒥 × σ) ℂ) (y : 𝒥 × σ) (t : Λ) : Matrix (Λ × ρ) (Λ × ρ) ℂ :=
  coordP L y * fineP t

section entries

variable (L : Matrix (Λ × ρ) (𝒥 × σ) ℂ)

/-- Entries of the coordinate projection at `y` are `L x y conj(L x' y)`. -/
theorem coordP_apply (y : 𝒥 × σ) (x x' : Λ × ρ) : coordP L y x x' = L x y * conj (L x' y) := by
  simp [coordP,col,vecMulVec_apply,Complex.star_def]

/-- The entry of the left chart at `(x, x')` is `L x y * conj (L x' y)` when the first coordinate
    of `x` is `t`, and `0` otherwise. -/
theorem chartL_apply (t : Λ) (y : 𝒥 × σ) (x x' : Λ × ρ) :
    chartL L t y x x' = if x.1 = t then L x y * conj (L x' y) else 0 := by
  simp only [chartL,fineP,diagonal_mul,coordP_apply]
  split_ifs <;> simp

/-- The entry of the right chart at `(x, x')` is `L x y * conj (L x' y)` when the first coordinate
    of `x'` is `t`, and `0` otherwise. -/
theorem chartR_apply (y : 𝒥 × σ) (t : Λ) (x x' : Λ × ρ) :
    chartR L y t x x' = if x'.1 = t then L x y * conj (L x' y) else 0 := by
  simp only [chartR,fineP,mul_diagonal,coordP_apply]
  split_ifs <;> simp

/-- The fine projections are orthogonal idempotents. -/
theorem fineP_mul (t t' : Λ) :
    fineP (ρ := ρ) t * fineP t' = if t = t' then fineP t else 0 := by
  simp only [fineP,diagonal_mul_diagonal]
  split_ifs with h
  · subst h
    congr 1
    funext x
    split_ifs <;> simp
  · rw [← diagonal_zero]
    congr 1
    funext x
    split_ifs with a b <;> simp_all

/-- Each fine projection is self-adjoint. -/
theorem fineP_conjTranspose (t : Λ) : (fineP (ρ := ρ) t)ᴴ = fineP t := by
  simp only [fineP,diagonal_conjTranspose]
  congr 1
  funext x
  by_cases h : x.1 = t <;> simp [h]

/-- Each coordinate projection is self-adjoint. -/
theorem coordP_conjTranspose (y : 𝒥 × σ) : (coordP L y)ᴴ = coordP L y := by
  ext x x'
  simp [coordP_apply,conjTranspose_apply,Complex.star_def,mul_comm]

/-- The adjoint of the left chart matrix unit is the right chart matrix unit. -/
theorem chartL_conjTranspose (t : Λ) (y : 𝒥 × σ) : (chartL L t y)ᴴ = chartR L y t := by
  simp [chartL,chartR,conjTranspose_mul,fineP_conjTranspose,coordP_conjTranspose]

/-- The adjoint of the right chart matrix unit is the left chart matrix unit. -/
theorem chartR_conjTranspose (y : 𝒥 × σ) (t : Λ) : (chartR L y t)ᴴ = chartL L t y := by
  simp [chartL,chartR,conjTranspose_mul,fineP_conjTranspose,coordP_conjTranspose]

end entries

namespace FlatForm

variable {L : Matrix (Λ × ρ) (𝒥 × σ) ℂ} (F : FlatForm L)
include F

/-- The constant `c` of the flat form is real. -/
theorem conj_c : conj (F.c : ℂ) = F.c := Complex.conj_ofReal _

/-- Columns of `L` are orthonormal: `L^* L = 1`. -/
theorem col_inner (y z : 𝒥 × σ) : star (col L y) ⬝ᵥ col L z = if y = z then 1 else 0 := by
  obtain ⟨J,s⟩ := y
  obtain ⟨J',s'⟩ := z
  simp only [dotProduct,col,Pi.star_apply,Complex.star_def,Fintype.sum_prod_type,F.factor,
    map_mul,F.conj_c]
  have inner (t : Λ) : ∑ r, (F.c : ℂ) * (conj (F.K t r J) * conj (F.A J t s)) *
      ((F.c : ℂ) * (F.K t r J' * F.A J' t s')) =
      (F.c : ℂ) ^ 2 * (conj (F.A J t s) * F.A J' t s') * ∑ r, conj (F.K t r J) * F.K t r J' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  simp only [inner,F.colK]
  by_cases hJ : J = J'
  · subst hJ
    simp only [ite_true]
    have : ∑ t, (F.c : ℂ) ^ 2 * (conj (F.A J t s) * F.A J t s') * (Fintype.card ρ : ℂ) =
        (F.c : ℂ) ^ 2 * Fintype.card ρ * ∑ t, conj (F.A J t s) * F.A J t s' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [this,F.colA]
    by_cases hs : s = s'
    · subst hs
      simp only [ite_true]
      rw [F.card_Λ]
      linear_combination F.scale
    · simp [hs]
  · simp [hJ]

/-- `B_y B_z = [y = z] B_y`. -/
theorem coordP_mul (y z : 𝒥 × σ) : coordP L y * coordP L z = if y = z then coordP L y else 0 := by
  ext x x'
  have key : (coordP L y * coordP L z) x x' =
      L x y * (star (col L y) ⬝ᵥ col L z) * conj (L x' z) := by
    simp only [Matrix.mul_apply,coordP_apply,dotProduct,col,Pi.star_apply,Complex.star_def,
      Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [key,F.col_inner]
  split_ifs with h
  · subst h; simp [coordP_apply]
  · simp

/-- The transition coefficient `⟨√k B_z H_κ, √k H_t B_y⟩`-type expansion coefficient of
Section 15: `B_{(J,s)} H_t = ∑_κ ∑_{s'} θ · H_κ B_{(J,s')}` with
`θ = c² h · conj A_J(t,s) A_J(t,s') A_J(κ,s) conj A_J(κ,s')`. -/
def expandCoeff (t : Λ) (J : 𝒥) (s : σ) (κ : Λ) (s' : σ) : ℂ :=
  (F.c : ℂ) ^ 2 * Fintype.card ρ *
    (conj (F.A J t s) * F.A J t s' * (F.A J κ s * conj (F.A J κ s')))

/-- **Section 15 (the second chart in the first).** `B_y H_t` is a combination of the
`H_κ B_z` with `z` in the outer class of `y`: split the ket by the `H_κ`, expand the bra in
the basis `L e_z`; only `z` in the class of `y` contribute, and `H_κ L e_z` is
proportional to `H_κ L e_y`. -/
theorem chartR_expand (J : 𝒥) (s : σ) (t : Λ) :
    chartR L (J,s) t = ∑ κ, ∑ s', F.expandCoeff t J s κ s' • chartL L κ (J,s') := by
  ext ⟨l1,r1⟩ ⟨l2,r2⟩
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,chartL_apply,chartR_apply,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  -- the sum over `κ` has collapsed to `κ = l1`
  have term (s' : σ) : F.expandCoeff t J s l1 s' * (L (l1,r1) (J,s') * conj (L (l2,r2) (J,s'))) =
      (F.c : ℂ) ^ 2 * (F.c : ℂ) ^ 2 * Fintype.card ρ * (F.K l1 r1 J * conj (F.K l2 r2 J)) *
        (conj (F.A J t s) * F.A J l1 s) * (F.A J t s' * conj (F.A J l2 s')) := by
    simp only [expandCoeff,F.factor,map_mul,F.conj_c]
    linear_combination (F.c : ℂ) ^ 2 * (F.c : ℂ) ^ 2 * Fintype.card ρ *
      (F.K l1 r1 J * conj (F.K l2 r2 J)) * (conj (F.A J t s) * F.A J l1 s) *
      (F.A J t s' * conj (F.A J l2 s')) * F.flatA J l1 s'
  rw [Finset.sum_congr rfl fun s' _ => term s',← Finset.mul_sum,F.rowA]
  simp only [F.factor,map_mul,F.conj_c]
  by_cases ht : l2 = t
  · subst ht
    simp only [ite_true]
    linear_combination -((F.c : ℂ) ^ 2 * (F.K l1 r1 J * conj (F.K l2 r2 J)) *
      (conj (F.A J l2 s) * F.A J l1 s)) * F.scale
  · simp [ht,Ne.symm ht]

/-- **Section 15 (the first chart in the second).** The adjoint of `chartR_expand`. -/
theorem chartL_expand (J : 𝒥) (s : σ) (t : Λ) :
    chartL L t (J,s) = ∑ κ, ∑ s', conj (F.expandCoeff t J s κ s') • chartR L (J,s') κ := by
  rw [← chartR_conjTranspose,F.chartR_expand]
  simp only [conjTranspose_sum,conjTranspose_smul,chartL_conjTranspose,Complex.star_def]

/-- **Section 15 (composition in the chart).** `H_t B_{(J,s)} H_{t'} B_{(J',s')} =
[J = J'] θ · H_t B_{(J,s')}`: `Z_R` is closed under composition, with explicit structure
constants. -/
theorem chartL_mul (t t' : Λ) (J J' : 𝒥) (s s' : σ) :
    chartL L t (J,s) * chartL L t' (J',s') =
      if J = J' then F.expandCoeff t' J s t s' • chartL L t (J,s') else 0 := by
  have assoc : chartL L t (J,s) * chartL L t' (J',s') =
      fineP t * chartR L (J,s) t' * coordP L (J',s') := by
    simp only [chartL,chartR,Matrix.mul_assoc]
  rw [assoc,F.chartR_expand]
  simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,chartL]
  have piece (κ : Λ) (s'' : σ) : fineP t * (fineP κ * coordP L (J,s'')) * coordP L (J',s') =
      if κ = t ∧ (J,s'') = (J',s') then fineP t * coordP L (J,s'') else 0 := by
    rw [← Matrix.mul_assoc,fineP_mul,Matrix.mul_assoc,F.coordP_mul]
    by_cases hκ : t = κ
    · subst hκ
      by_cases hy : (J,s'') = (J',s')
      · simp [hy]
      · simp [hy]
    · simp [hκ,Ne.symm hκ]
  simp only [piece,smul_ite,smul_zero]
  rw [Finset.sum_eq_single t]
  · rw [Finset.sum_eq_single s']
    · by_cases hJ : J = J'
      · subst hJ; simp
      · simp [hJ]
    · intro s'' _ h
      simp [Prod.mk.injEq,h]
    · simp
  · intro κ _ h
    simp [h]
  · simp

/-! ## The transition `T` -/

/-- The transition `T = G_R^* G_L` of Section 15, as a matrix from `D_L ⊗ A_R` to
`A_R ⊗ D_L`: `H_t B_y = ∑_{z,κ} T((z,κ),(t,y)) B_z H_κ`. -/
def transit : Matrix ((𝒥 × σ) × Λ) (Λ × (𝒥 × σ)) ℂ := fun zκ ty =>
  if zκ.1.1 = ty.2.1 then conj (F.expandCoeff ty.1 ty.2.1 ty.2.2 zκ.2 zκ.1.2) else 0

/-- Entries of the transit matrix between the charts. -/
theorem transit_apply (J J' : 𝒥) (s s' : σ) (κ t : Λ) :
    F.transit ((J',s'),κ) (t,(J,s)) =
      if J' = J then (F.c : ℂ) ^ 2 * Fintype.card ρ *
        (F.A J t s * conj (F.A J t s') * (conj (F.A J κ s) * F.A J κ s')) else 0 := by
  simp only [transit,expandCoeff,map_mul,map_natCast,Complex.conj_conj,map_pow,F.conj_c]

/-- **Section 15.** `H_t B_y = ∑_{z,κ} T((z,κ),(t,y)) B_z H_κ`. -/
theorem chartL_eq_transit (t : Λ) (y : 𝒥 × σ) :
    chartL L t y = ∑ z, ∑ κ, F.transit (z,κ) (t,y) • chartR L z κ := by
  obtain ⟨J,s⟩ := y
  rw [F.chartL_expand,Finset.sum_comm,Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single J]
  · apply Finset.sum_congr rfl
    intro s' _
    apply Finset.sum_congr rfl
    intro κ _
    simp [transit]
  · intro J' hJ'
    apply Finset.sum_eq_zero
    intro s' _
    apply Finset.sum_eq_zero
    intro κ _
    simp [transit,hJ']

/-- **Section 15, the first unit flip of `T`** (from `∑_y B_y = 1`):
`∑_y T((z,κ),(t,y)) = [κ = t]`. -/
theorem transit_unit_right (z : 𝒥 × σ) (κ t : Λ) :
    ∑ y, F.transit (z,κ) (t,y) = if κ = t then 1 else 0 := by
  obtain ⟨J',s'⟩ := z
  rw [Fintype.sum_prod_type,Fintype.sum_eq_single J' (fun J h => by
    simp [F.transit_apply,Ne.symm h])]
  simp only [F.transit_apply,ite_true]
  have h (s : σ) : (F.c : ℂ) ^ 2 * Fintype.card ρ *
      (F.A J' t s * conj (F.A J' t s') * (conj (F.A J' κ s) * F.A J' κ s')) =
      ((F.c : ℂ) ^ 2 * Fintype.card ρ * (conj (F.A J' t s') * F.A J' κ s')) *
        (F.A J' t s * conj (F.A J' κ s)) := by ring
  simp only [h,← Finset.mul_sum,F.rowA]
  by_cases ht : κ = t
  · subst ht
    simp only [ite_true,mul_one]
    linear_combination F.scale + (F.c : ℂ) ^ 2 * Fintype.card ρ * Fintype.card σ *
      (by simpa [mul_comm] using F.flatA J' κ s' : conj (F.A J' κ s') * F.A J' κ s' = 1)
  · simp [ht,Ne.symm ht]

/-- The entries `A J t s` of a flat form have modulus one. -/
theorem flat_a' (J : 𝒥) (t : Λ) (s : σ) : conj (F.A J t s) * F.A J t s = 1 := by
  rw [mul_comm]; exact F.flatA J t s

/-- The columns of `A J` are orthogonal of squared norm `|σ|`. -/
theorem colA' (J : 𝒥) (s s' : σ) :
    ∑ t, F.A J t s * conj (F.A J t s') = if s = s' then (Fintype.card σ : ℂ) else 0 := by
  rw [show (∑ t, F.A J t s * conj (F.A J t s')) = ∑ t, conj (F.A J t s') * F.A J t s from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _,F.colA,F.card_Λ]
  by_cases hs : s = s'
  · subst hs; simp
  · have hs' : ¬ s' = s := fun h => hs h.symm
    simp [hs,hs']

/-- **Section 15, the second unit flip of `T`** (from `∑_t H_t = 1`):
`∑_t T((z,κ),(t,y)) = [z = y]`. -/
theorem transit_unit_left (z y : 𝒥 × σ) (κ : Λ) :
    ∑ t, F.transit (z,κ) (t,y) = if z = y then 1 else 0 := by
  obtain ⟨J',s'⟩ := z
  obtain ⟨J,s⟩ := y
  simp only [F.transit_apply]
  by_cases hJ : J' = J
  · subst hJ
    simp only [ite_true]
    have h (t : Λ) : (F.c : ℂ) ^ 2 * Fintype.card ρ *
        (F.A J' t s * conj (F.A J' t s') * (conj (F.A J' κ s) * F.A J' κ s')) =
        ((F.c : ℂ) ^ 2 * Fintype.card ρ * (conj (F.A J' κ s) * F.A J' κ s')) *
          (conj (F.A J' t s') * F.A J' t s) := by ring
    simp only [h,← Finset.mul_sum,F.colA]
    by_cases hs : s' = s
    · subst hs
      simp only [ite_true]
      rw [F.flat_a',F.card_Λ]
      linear_combination F.scale
    · simp [hs]
  · simp [hJ]

/-- **Section 15, product naturality of `T` on the fine strand** (from
`H_t H_{t'} = [t = t'] H_t`): in coordinates with the COPY products,
`∑_{z'} T((z,κ),(t,z')) T((z',κ),(t',y)) = [t = t'] T((z,κ),(t,y))`. -/
theorem transit_mul_fine (z y : 𝒥 × σ) (κ t t' : Λ) :
    ∑ z', F.transit (z,κ) (t,z') * F.transit (z',κ) (t',y) =
      if t = t' then F.transit (z,κ) (t,y) else 0 := by
  obtain ⟨J,s⟩ := z
  obtain ⟨J',s'⟩ := y
  rw [Fintype.sum_prod_type,Fintype.sum_eq_single J (fun J'' h => by
    apply Finset.sum_eq_zero; intro _ _; simp [F.transit_apply,Ne.symm h])]
  simp only [F.transit_apply,ite_true]
  by_cases hJ : J = J'
  · subst hJ
    simp only [ite_true]
    have h (s'' : σ) : (F.c : ℂ) ^ 2 * Fintype.card ρ *
          (F.A J t s'' * conj (F.A J t s) * (conj (F.A J κ s'') * F.A J κ s)) *
        ((F.c : ℂ) ^ 2 * Fintype.card ρ *
          (F.A J t' s' * conj (F.A J t' s'') * (conj (F.A J κ s') * F.A J κ s''))) =
        ((F.c : ℂ) ^ 2 * Fintype.card ρ * ((F.c : ℂ) ^ 2 * Fintype.card ρ *
          (conj (F.A J t s) * F.A J κ s * F.A J t' s' * conj (F.A J κ s')))) *
          (F.A J t s'' * conj (F.A J t' s'')) := by
      linear_combination ((F.c : ℂ) ^ 2 * Fintype.card ρ * ((F.c : ℂ) ^ 2 * Fintype.card ρ *
          (conj (F.A J t s) * F.A J κ s * F.A J t' s' * conj (F.A J κ s')))) *
          (F.A J t s'' * conj (F.A J t' s'')) * F.flat_a' J κ s''
    simp only [h,← Finset.mul_sum,F.rowA]
    by_cases ht : t = t'
    · subst ht
      simp only [ite_true]
      linear_combination ((F.c : ℂ) ^ 2 * Fintype.card ρ *
          (conj (F.A J t s) * F.A J κ s * F.A J t s' * conj (F.A J κ s'))) * F.scale
    · simp [ht]
  · simp [hJ]

/-- **Section 15, product naturality of `T` on the opposite strand** (from
`B_y B_{y'} = [y = y'] B_y`):
`∑_κ T((z,κ),(t,y)) T((z,κ'),(κ,y')) = [y = y'] T((z,κ'),(t,y))`. -/
theorem transit_mul_outer (z y y' : 𝒥 × σ) (t κ' : Λ) :
    ∑ κ, F.transit (z,κ) (t,y) * F.transit (z,κ') (κ,y') =
      if y = y' then F.transit (z,κ') (t,y) else 0 := by
  obtain ⟨J'',s''⟩ := z
  obtain ⟨J,s⟩ := y
  obtain ⟨J',s'⟩ := y'
  simp only [F.transit_apply]
  by_cases hJ : J'' = J
  · subst hJ
    by_cases hJ' : J'' = J'
    · subst hJ'
      simp only [ite_true]
      have h (κ : Λ) : (F.c : ℂ) ^ 2 * Fintype.card ρ *
            (F.A J'' t s * conj (F.A J'' t s'') * (conj (F.A J'' κ s) * F.A J'' κ s'')) *
          ((F.c : ℂ) ^ 2 * Fintype.card ρ *
            (F.A J'' κ s' * conj (F.A J'' κ s'') * (conj (F.A J'' κ' s') * F.A J'' κ' s''))) =
          ((F.c : ℂ) ^ 2 * Fintype.card ρ * ((F.c : ℂ) ^ 2 * Fintype.card ρ *
            (F.A J'' t s * conj (F.A J'' t s'') * conj (F.A J'' κ' s') * F.A J'' κ' s''))) *
            (conj (F.A J'' κ s) * F.A J'' κ s') := by
        linear_combination ((F.c : ℂ) ^ 2 * Fintype.card ρ * ((F.c : ℂ) ^ 2 * Fintype.card ρ *
            (F.A J'' t s * conj (F.A J'' t s'') * conj (F.A J'' κ' s') * F.A J'' κ' s''))) *
            (conj (F.A J'' κ s) * F.A J'' κ s') * F.flatA J'' κ s''
      simp only [h,← Finset.mul_sum,F.colA]
      by_cases hs : s = s'
      · subst hs
        simp only [ite_true,F.card_Λ]
        linear_combination ((F.c : ℂ) ^ 2 * Fintype.card ρ *
            (F.A J'' t s * conj (F.A J'' t s'') * conj (F.A J'' κ' s) * F.A J'' κ' s'')) * F.scale
      · simp [hs]
    · simp [hJ',Ne.symm hJ']
  · by_cases hJ' : J'' = J'
    · subst hJ'
      simp [hJ,Ne.symm hJ]
    · simp [hJ,hJ']

/-- **Section 15: `T` is unitary**, first half: `T^* T = 1`. -/
theorem transit_inner (t t' : Λ) (y y' : 𝒥 × σ) :
    ∑ zκ, conj (F.transit zκ (t,y)) * F.transit zκ (t',y') =
      if t = t' ∧ y = y' then 1 else 0 := by
  obtain ⟨J,s⟩ := y
  obtain ⟨J',s'⟩ := y'
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_eq_single J (fun J'' h => by
    apply Finset.sum_eq_zero; intro _ _; apply Finset.sum_eq_zero; intro _ _
    simp [F.transit_apply,h])]
  simp only [F.transit_apply,ite_true]
  by_cases hJ : J = J'
  · subst hJ
    simp only [ite_true,map_mul,map_natCast,map_pow,F.conj_c,Complex.conj_conj]
    have h (s'' : σ) (κ : Λ) : (F.c : ℂ) ^ 2 * Fintype.card ρ *
          (conj (F.A J t s) * F.A J t s'' * (F.A J κ s * conj (F.A J κ s''))) *
        ((F.c : ℂ) ^ 2 * Fintype.card ρ *
          (F.A J t' s' * conj (F.A J t' s'') * (conj (F.A J κ s') * F.A J κ s''))) =
        ((F.c : ℂ) ^ 2 * Fintype.card ρ * ((F.c : ℂ) ^ 2 * Fintype.card ρ *
          (conj (F.A J t s) * F.A J t' s'))) *
          ((F.A J t s'' * conj (F.A J t' s'')) * (F.A J κ s * conj (F.A J κ s'))) := by
      linear_combination ((F.c : ℂ) ^ 2 * Fintype.card ρ * ((F.c : ℂ) ^ 2 * Fintype.card ρ *
          (conj (F.A J t s) * F.A J t' s'))) *
          ((F.A J t s'' * conj (F.A J t' s'')) * (F.A J κ s * conj (F.A J κ s'))) * F.flat_a' J κ s''
    simp only [h,← Finset.mul_sum]
    simp only [← Finset.sum_mul,F.rowA,ite_mul,zero_mul,mul_ite,mul_zero]
    by_cases ht : t = t'
    · subst ht
      simp only [ite_true,true_and,← Finset.mul_sum,F.colA']
      by_cases hs : s = s'
      · subst hs
        simp only [ite_true]
        linear_combination ((F.c : ℂ) ^ 2 * Fintype.card ρ * Fintype.card σ + 1) * F.scale +
          (F.c : ℂ) ^ 2 * Fintype.card ρ * ((F.c : ℂ) ^ 2 * Fintype.card ρ) *
            Fintype.card σ * Fintype.card σ * F.flat_a' J t s
      · simp [hs]
    · simp [ht]
  · simp [hJ]

/-- **Section 15: `T` is unitary**, second half: `T T^* = 1`. -/
theorem transit_outer (z z' : 𝒥 × σ) (κ κ' : Λ) :
    ∑ ty, F.transit (z,κ) ty * conj (F.transit (z',κ') ty) =
      if z = z' ∧ κ = κ' then 1 else 0 := by
  obtain ⟨J,s'⟩ := z
  obtain ⟨J',s''⟩ := z'
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Fintype.sum_eq_single J (fun J0 h => by
    apply Finset.sum_eq_zero; intro _ _; apply Finset.sum_eq_zero; intro _ _
    simp [F.transit_apply,Ne.symm h])]
  simp only [F.transit_apply,ite_true]
  by_cases hJ : J' = J
  · subst hJ
    simp only [ite_true,map_mul,map_natCast,map_pow,F.conj_c,Complex.conj_conj]
    have h (s : σ) (t : Λ) : (F.c : ℂ) ^ 2 * Fintype.card ρ *
          (F.A J' t s * conj (F.A J' t s') * (conj (F.A J' κ s) * F.A J' κ s')) *
        ((F.c : ℂ) ^ 2 * Fintype.card ρ *
          (conj (F.A J' t s) * F.A J' t s'' * (F.A J' κ' s * conj (F.A J' κ' s'')))) =
        ((F.c : ℂ) ^ 2 * Fintype.card ρ * ((F.c : ℂ) ^ 2 * Fintype.card ρ *
          (F.A J' κ s' * conj (F.A J' κ' s'')))) *
          ((conj (F.A J' t s') * F.A J' t s'') * (F.A J' κ' s * conj (F.A J' κ s))) := by
      linear_combination ((F.c : ℂ) ^ 2 * Fintype.card ρ * ((F.c : ℂ) ^ 2 * Fintype.card ρ *
          (F.A J' κ s' * conj (F.A J' κ' s'')))) *
          ((conj (F.A J' t s') * F.A J' t s'') * (F.A J' κ' s * conj (F.A J' κ s))) * F.flatA J' t s
    simp only [h,← Finset.mul_sum]
    simp only [← Finset.sum_mul,F.colA,ite_mul,zero_mul,mul_ite,mul_zero]
    by_cases hs : s' = s''
    · subst hs
      simp only [ite_true,true_and,← Finset.mul_sum,F.rowA]
      by_cases hk : κ' = κ
      · subst hk
        simp only [ite_true,F.card_Λ]
        linear_combination ((F.c : ℂ) ^ 2 * Fintype.card ρ * Fintype.card σ + 1) * F.scale +
          (F.c : ℂ) ^ 2 * Fintype.card ρ * ((F.c : ℂ) ^ 2 * Fintype.card ρ) *
            Fintype.card σ * Fintype.card σ * F.flatA J' κ' s'
      · have hk' : ¬ κ = κ' := fun h => hk h.symm
        simp [hk,hk']
    · simp [hs]
  · have hJ' : ¬ J = J' := fun h => hJ h.symm
    simp [hJ,hJ']

/-! ## The masked space (Section 15) -/

/-- The projection onto the masked space `Y_0 = L ℂ^{J}` of the outer class `J`. -/
def maskP (L : Matrix (Λ × ρ) (𝒥 × σ) ℂ) (J : 𝒥) : Matrix (Λ × ρ) (Λ × ρ) ℂ :=
  ∑ s, coordP L (J,s)

/-! ## Section 15: the coordinate products before opening -/

end FlatForm

end SymPlGH.Evaluation.Odd.Positions
