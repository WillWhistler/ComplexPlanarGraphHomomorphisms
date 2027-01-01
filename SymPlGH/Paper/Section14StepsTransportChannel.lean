module

public import SymPlGH.Paper.Section14StepsFiveWireCrossing
public import SymPlGH.Paper.Section14StepsTransportWire
public import SymPlGH.Paper.Section14StepsChannelLeft
public import SymPlGH.Paper.Section14StepsBaseVectorMap

/-!
# The channel of the transport (Section 14.6, "Carrying a base vector past a wire", `The wire 𝕹')

Let the colour of a side pass a string `𝕏` by `f` (blocks `L_{zx}`), and let `H_k` be a Kraus family on the colour
wire. Letting `𝕏` pass both legs of the channel, in and out (the cup of `𝕏` after the colour wire, the inverse
passage `f^*`, the family, the passage back) and closing `𝕏` with the factor `1/dim 𝕏` gives the family
`Q_{(μ, k, μ'')} = |𝕏|^{-1/2} ∑_{μ'} P_{μμ'}[f^*] H_k P_{μ''μ'}[f^*]^*` (`sandwichFamily`). For a unital,
trace-preserving family with `H_g 𝟙 = [g = 0] 𝟙` it is unital, trace-preserving and fixes `𝟙𝟙^*`
(`sandwich_unital`, `sandwich_tp`, `sandwich_ones`). Its entries are
`|𝕏|^{-1/2} ∑_{a,b} H_k(a, b) (L_{ax} L_{bz})(μ, μ'')` with `L_{xz} = P_{xz}[f]` (`sandwich_apply`), and for
`H_k = conj Z_k` its conjugate is `|𝕏|^{-1/2}` times the matrix factor of `π(e_μ ⊗ Z_k)` at `μ''`
(`sandwich_map_star`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsTransport

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsDisplacement
open scoped Kronecker ComplexConjugate

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [Fintype X] [DecidableEq X]

/-- `|𝕏|^{-1/2}`. -/
def cX (X : Type) [Fintype X] : ℂ := ((Real.sqrt (Fintype.card X))⁻¹ : ℝ)

theorem cX_sq [Nonempty X] : cX X * cX X * (Fintype.card X : ℂ) = 1 := by
  unfold cX
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp

theorem star_cX : star (cX X) = cX X := Complex.conj_ofReal _

/-- **The sandwiched family** `|𝕏|^{-1/2} ∑_{μ'} P_{μμ'}[f^*] H_k P_{μ''μ'}[f^*]^*`. -/
def sandwichFamily {K : Type} (f : Matrix (X × ι) (ι × X) ℂ) (H : K → Matrix ι ι ℂ) :
    X × (K × X) → Matrix ι ι ℂ :=
  fun p => cX X • ∑ m, passageBlock fᴴ p.1 m * H p.2.1 * (passageBlock fᴴ p.2.2 m)ᴴ

variable {f : Matrix (X × ι) (ι × X) ℂ}

theorem fadj_block_B1 (hb : CheckerboardBlockProjections f) (m m' : X) :
    ∑ μ, (passageBlock fᴴ μ m)ᴴ * passageBlock fᴴ μ m' = if m = m' then 1 else 0 := by
  have hu := (StepsFiveWire.blocks_unitary hb).1
  have e : (fᴴ)ᴴ * fᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hu
  ext b c
  have := congrFun (congrFun e (m, b)) (m', c)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, Matrix.one_apply] at this
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, passageBlock]
  rw [Finset.sum_comm, this]
  by_cases h : m = m' <;> by_cases h' : b = c <;> simp [h, h', Matrix.one_apply]

theorem fadj_block_B2 (hb : CheckerboardBlockProjections f) (μ μ'' : X) :
    ∑ m, passageBlock fᴴ μ m * (passageBlock fᴴ μ'' m)ᴴ = if μ = μ'' then 1 else 0 := by
  have hu := (StepsFiveWire.blocks_unitary hb).2
  ext a c
  have := congrFun (congrFun hu (a, μ)) (c, μ'')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, Matrix.one_apply] at this
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, passageBlock, star_star]
  rw [this]
  by_cases h : μ = μ'' <;> by_cases h' : a = c <;> simp [h, h', Matrix.one_apply]

theorem fadj_block_one (hb : CheckerboardBlockProjections f) (μ m : X) :
    passageBlock fᴴ μ m *ᵥ (fun _ : ι => (1 : ℂ)) = if μ = m then (fun _ : ι => (1 : ℂ)) else (0 : ι → ℂ) := by
  funext a
  have hs := congrFun (congrFun (hb.columnSum a) μ) m
  simp only [Matrix.sum_apply, Matrix.one_apply] at hs
  have herm : ∀ b, star (f (m, b) (a, μ)) = f (μ, b) (a, m) := fun b => by
    have := congrFun (congrFun (hb.hermitian b a) μ) m
    simp only [Matrix.IsHermitian, conjTranspose_apply, passageBlock] at this
    have h2 := congrFun (congrFun (hb.hermitian b a).eq μ) m
    simp only [conjTranspose_apply, passageBlock] at h2
    rw [h2]
  simp only [Matrix.mulVec, dotProduct, passageBlock, conjTranspose_apply, mul_one, herm]
  simp only [passageBlock] at hs
  rw [hs]
  by_cases h : μ = m <;> simp [h]

theorem fadj_block_adj_one (hb : CheckerboardBlockProjections f) (μ m : X) :
    (passageBlock fᴴ μ m)ᴴ *ᵥ (fun _ : ι => (1 : ℂ)) = if μ = m then (fun _ : ι => (1 : ℂ)) else (0 : ι → ℂ) := by
  funext b
  have hs := congrFun (congrFun (hb.rowSum b) m) μ
  simp only [Matrix.sum_apply, Matrix.one_apply] at hs
  simp only [Matrix.mulVec, dotProduct, passageBlock, conjTranspose_apply, star_star, mul_one]
  simp only [passageBlock] at hs
  rw [hs]
  by_cases h : μ = m <;> simp [h, eq_comm]

theorem collapse_B1 (hb : CheckerboardBlockProjections f) (Aop Bop : X → Matrix ι ι ℂ) :
    ∑ μ, ∑ m, ∑ m', Aop m * (passageBlock fᴴ μ m)ᴴ * (passageBlock fᴴ μ m' * Bop m') = ∑ m, Aop m * Bop m := by
  calc _ = ∑ m, ∑ m', Aop m * (∑ μ, (passageBlock fᴴ μ m)ᴴ * passageBlock fᴴ μ m') * Bop m' := by
        simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        simp only [fadj_block_B1 hb, mul_ite, ite_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem sum_B2_self (hb : CheckerboardBlockProjections f) :
    ∑ μ, ∑ m, passageBlock fᴴ μ m * (passageBlock fᴴ μ m)ᴴ = (Fintype.card X : ℂ) • (1 : Matrix ι ι ℂ) := by
  simp only [fadj_block_B2 hb, ite_true, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ]

variable {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

/-- **The sandwiched family is unital.** -/
theorem sandwich_unital [Nonempty X] (hb : CheckerboardBlockProjections f) {H : Fin r → Matrix ι ι ℂ}
    (hu : ∑ g, H g * (H g)ᴴ = 1) :
    ∑ p, sandwichFamily f H p * (sandwichFamily f H p)ᴴ = 1 := by
  simp only [sandwichFamily, conjTranspose_smul, star_cX, conjTranspose_sum, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul, Finset.mul_sum,
    Fintype.sum_prod_type, ← Finset.smul_sum]
  have step : ∀ μ g, ∑ μ'', ∑ m', ∑ m, passageBlock fᴴ μ m * H g * (passageBlock fᴴ μ'' m)ᴴ *
      (passageBlock fᴴ μ'' m' * ((H g)ᴴ * (passageBlock fᴴ μ m')ᴴ)) =
      ∑ m, passageBlock fᴴ μ m * H g * ((H g)ᴴ * (passageBlock fᴴ μ m)ᴴ) := by
    intro μ g
    rw [← collapse_B1 hb (fun m => passageBlock fᴴ μ m * H g) (fun m' => (H g)ᴴ * (passageBlock fᴴ μ m')ᴴ)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [step]
  have step2 : ∀ μ, ∑ g, ∑ m, passageBlock fᴴ μ m * H g * ((H g)ᴴ * (passageBlock fᴴ μ m)ᴴ) =
      ∑ m, passageBlock fᴴ μ m * (passageBlock fᴴ μ m)ᴴ := by
    intro μ
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    calc ∑ g, passageBlock fᴴ μ m * H g * ((H g)ᴴ * (passageBlock fᴴ μ m)ᴴ)
        = passageBlock fᴴ μ m * (∑ g, H g * (H g)ᴴ) * (passageBlock fᴴ μ m)ᴴ := by
          simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
      _ = _ := by rw [hu, Matrix.mul_one]
  simp only [step2, sum_B2_self hb, smul_smul, cX_sq, one_smul]

/-- **The sandwiched family preserves the trace.** -/
theorem sandwich_tp [Nonempty X] (hb : CheckerboardBlockProjections f) {H : Fin r → Matrix ι ι ℂ}
    (ht : ∑ g, (H g)ᴴ * H g = 1) :
    ∑ p, (sandwichFamily f H p)ᴴ * sandwichFamily f H p = 1 := by
  simp only [sandwichFamily, conjTranspose_smul, star_cX, conjTranspose_sum, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul, Finset.mul_sum,
    Fintype.sum_prod_type, ← Finset.smul_sum]
  have reorder : ∀ (F : X → Fin r → X → Matrix ι ι ℂ), ∑ μ, ∑ g, ∑ μ'', F μ g μ'' = ∑ g, ∑ μ'', ∑ μ, F μ g μ'' := by
    intro F
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [reorder (fun μ g μ'' => ∑ m', ∑ m, passageBlock fᴴ μ'' m * ((H g)ᴴ * (passageBlock fᴴ μ m)ᴴ) *
    (passageBlock fᴴ μ m' * H g * (passageBlock fᴴ μ'' m')ᴴ))]
  have step : ∀ g μ'', ∑ μ, ∑ m', ∑ m, passageBlock fᴴ μ'' m * ((H g)ᴴ * (passageBlock fᴴ μ m)ᴴ) *
      (passageBlock fᴴ μ m' * H g * (passageBlock fᴴ μ'' m')ᴴ) =
      ∑ m, passageBlock fᴴ μ'' m * (H g)ᴴ * (H g * (passageBlock fᴴ μ'' m)ᴴ) := by
    intro g μ''
    rw [← collapse_B1 hb (fun m => passageBlock fᴴ μ'' m * (H g)ᴴ)
      (fun m' => H g * (passageBlock fᴴ μ'' m')ᴴ)]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [Matrix.mul_assoc]
  simp only [step]
  rw [Finset.sum_comm]
  have step2 : ∀ μ'', ∑ g, ∑ m, passageBlock fᴴ μ'' m * (H g)ᴴ * (H g * (passageBlock fᴴ μ'' m)ᴴ) =
      ∑ m, passageBlock fᴴ μ'' m * (passageBlock fᴴ μ'' m)ᴴ := by
    intro μ''
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    calc ∑ g, passageBlock fᴴ μ'' m * (H g)ᴴ * (H g * (passageBlock fᴴ μ'' m)ᴴ)
        = passageBlock fᴴ μ'' m * (∑ g, (H g)ᴴ * H g) * (passageBlock fᴴ μ'' m)ᴴ := by
          simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
      _ = _ := by rw [ht, Matrix.mul_one]
  simp only [step2, sum_B2_self hb, smul_smul, cX_sq, one_smul]

theorem kraus_ones_apply {K : Type} [Fintype K] (G : K → Matrix ι ι ℂ) (a b : ι) :
    kraus G StepsChannel.ones a b = ∑ l, (G l *ᵥ fun _ => (1 : ℂ)) a * star ((G l *ᵥ fun _ => (1 : ℂ)) b) := by
  simp only [kraus, StepsChannel.ones, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply,
    mul_one, Matrix.mulVec, dotProduct, star_sum, Finset.sum_mul, Finset.mul_sum]

theorem sandwich_mulVec_one (hb : CheckerboardBlockProjections f) {H : Fin r → Matrix ι ι ℂ}
    (h1 : ∀ g, H g *ᵥ (fun _ => (1 : ℂ)) = if g = 0 then (fun _ : ι => (1 : ℂ)) else (0 : ι → ℂ))
    (p : X × (Fin r × X)) :
    sandwichFamily f H p *ᵥ (fun _ => (1 : ℂ)) =
      if p.2.1 = 0 ∧ p.1 = p.2.2 then cX X • (fun _ : ι => (1 : ℂ)) else (0 : ι → ℂ) := by
  obtain ⟨μ, g, μ''⟩ := p
  simp only [sandwichFamily, Matrix.smul_mulVec, Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, fadj_block_adj_one hb]
  rw [Finset.sum_eq_single μ'' (fun m _ hm => by
    rw [if_neg (Ne.symm hm)]; simp only [Matrix.mulVec_zero]) (by simp)]
  rw [if_pos rfl, h1]
  by_cases hg : g = 0
  · rw [if_pos hg, fadj_block_one hb]
    by_cases hm : μ = μ'' <;> simp [hg, hm]
  · simp [hg]

/-- **The sandwiched family fixes `𝟙𝟙^*`.** -/
theorem sandwich_ones [Nonempty X] (hb : CheckerboardBlockProjections f) {H : Fin r → Matrix ι ι ℂ}
    (h1 : ∀ g, H g *ᵥ (fun _ => (1 : ℂ)) = if g = 0 then (fun _ : ι => (1 : ℂ)) else (0 : ι → ℂ)) :
    kraus (sandwichFamily f H) StepsChannel.ones = StepsChannel.ones := by
  ext a b
  rw [kraus_ones_apply]
  simp only [sandwich_mulVec_one hb h1]
  have e : ∀ p : X × (Fin r × X),
      ((if p.2.1 = 0 ∧ p.1 = p.2.2 then cX X • (fun _ : ι => (1 : ℂ)) else (0 : ι → ℂ)) a *
        star ((if p.2.1 = 0 ∧ p.1 = p.2.2 then cX X • (fun _ : ι => (1 : ℂ)) else (0 : ι → ℂ)) b)) =
      if p.2.1 = 0 ∧ p.1 = p.2.2 then cX X * cX X else 0 := by
    intro p
    split_ifs <;> simp [star_cX]
  simp only [e, StepsChannel.ones, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, ite_and]
  have inner : ∀ x : X, (∑ x_1 : Fin r, ∑ x_2 : X,
      if x_1 = 0 then if x = x_2 then cX X * cX X else 0 else 0) = cX X * cX X := by
    intro x
    rw [Fintype.sum_eq_single (0 : Fin r) (fun g hg => by simp [hg])]
    simp
  simp only [inner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm]
  exact cX_sq

theorem passage_herm (hb : CheckerboardBlockProjections f) (a x : ι) (m μ : X) :
    star (f (m, a) (x, μ)) = f (μ, a) (x, m) := by
  have h := congrFun (congrFun (hb.hermitian a x).eq μ) m
  simpa [conjTranspose_apply, passageBlock] using h

/-- **The entries of the sandwiched family**:
`Q_{(μ, k, μ'')}(x, z) = |𝕏|^{-1/2} ∑_{a,b} H_k(a, b) (L_{ax} L_{bz})(μ, μ'')`. -/
theorem sandwich_apply (hb : CheckerboardBlockProjections f) {K : Type} (H : K → Matrix ι ι ℂ)
    (p : X × (K × X)) (x z : ι) :
    sandwichFamily f H p x z =
      cX X * ∑ a, ∑ b, H p.2.1 a b * (passageBlock f a x * passageBlock f b z) p.1 p.2.2 := by
  obtain ⟨μ, k, μ''⟩ := p
  simp only [sandwichFamily, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.mul_apply,
    conjTranspose_apply, passageBlock, passage_herm hb]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => ?_
  ring

theorem sandwich_adj {K : Type} (H : K → Matrix ι ι ℂ) (μ : X) (k : K) (μ'' : X) :
    (sandwichFamily f H (μ, k, μ''))ᴴ = sandwichFamily f (fun k => (H k)ᴴ) (μ'', k, μ) := by
  simp only [sandwichFamily, conjTranspose_smul, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose,
    star_cX, Matrix.mul_assoc]

theorem block_mul_star (hb : CheckerboardBlockProjections f) (a b z z' : ι) (i j : X) :
    star ((passageBlock f a z * passageBlock f b z') i j) = (passageBlock f b z' * passageBlock f a z) j i := by
  have e : (passageBlock f a z * passageBlock f b z')ᴴ = passageBlock f b z' * passageBlock f a z := by
    rw [conjTranspose_mul, (hb.hermitian a z).eq, (hb.hermitian b z').eq]
  rw [← e, conjTranspose_apply]

/-- **The conjugate sandwich is the transport**: for `H_k = conj Z_k`, the conjugate of `Q_{(μ, k, μ'')}` is
`|𝕏|^{-1/2}` times the matrix factor of `π(e_μ ⊗ Z_k)` at `μ''`, with `L_{xz} = P_{xz}[f]`. -/
theorem sandwich_map_star (hb : CheckerboardBlockProjections f) {K : Type} (Z : K → Matrix ι ι ℂ)
    (μ : X) (k : K) (μ'' : X) :
    (sandwichFamily f (fun k => (Z k).map star) (μ, k, μ'')).map star =
      cX X • ymat (passageBlock f) (Z k) μ μ'' := by
  ext z z'
  rw [Matrix.map_apply, sandwich_apply hb]
  simp only [ymat, pastC, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, star_mul', star_sum,
    star_cX, Matrix.map_apply, star_star, block_mul_star hb]

theorem mapStar_mulVec_one (Z : Matrix ι ι ℂ) :
    Z.map star *ᵥ (fun _ => (1 : ℂ)) = fun i => star ((Z *ᵥ fun _ => (1 : ℂ)) i) := by
  funext i
  simp [Matrix.mulVec, dotProduct, star_sum]

theorem mapStar_conjTranspose (Z : Matrix ι ι ℂ) : (Z.map star)ᴴ = (Zᴴ).map star := by
  ext; simp [conjTranspose_apply]

section Wire

theorem WE_mulVec_one (M : DisplacementWire A) (g : Fin r) :
    (M.W * A.E g) *ᵥ (fun _ => (1 : ℂ)) = if g = 0 then (fun _ : ι => (1 : ℂ)) else (0 : ι → ℂ) := by
  rw [← Matrix.mulVec_mulVec, E_mulVec_one (A := A)]
  split_ifs
  · exact M.fixOne
  · exact Matrix.mulVec_zero _

theorem WE_adj_mulVec_one (M : DisplacementWire A) (g : Fin r) :
    (M.W * A.E g)ᴴ *ᵥ (fun _ => (1 : ℂ)) = if g = 0 then (fun _ : ι => (1 : ℂ)) else (0 : ι → ℂ) := by
  have WW : M.Wᴴ * M.W = 1 := mul_eq_one_comm.mp M.unitary
  have h1 : M.Wᴴ *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    conv_lhs => rw [← M.fixOne]
    rw [Matrix.mulVec_mulVec, WW, Matrix.one_mulVec]
  have hE : (A.E g)ᴴ = A.E g := by
    ext a b
    rw [conjTranspose_apply]
    have := E_conj (A := A) g b a
    rw [show star (A.E g b a) = conj (A.E g b a) from rfl, this]
  rw [conjTranspose_mul, hE, ← Matrix.mulVec_mulVec, h1, E_mulVec_one (A := A)]

/-- The conjugate family `conj(W E_g)`. -/
def conjWE (M : DisplacementWire A) : Fin r → Matrix ι ι ℂ := fun g => (M.W * A.E g).map star

theorem conjWE_mulVec_one (M : DisplacementWire A) (g : Fin r) :
    conjWE M g *ᵥ (fun _ => (1 : ℂ)) = if g = 0 then (fun _ : ι => (1 : ℂ)) else (0 : ι → ℂ) := by
  rw [conjWE, mapStar_mulVec_one, WE_mulVec_one]
  split_ifs <;> funext i <;> simp

theorem conjWE_adj_mulVec_one (M : DisplacementWire A) (g : Fin r) :
    (conjWE M g)ᴴ *ᵥ (fun _ => (1 : ℂ)) = if g = 0 then (fun _ : ι => (1 : ℂ)) else (0 : ι → ℂ) := by
  rw [conjWE, mapStar_conjTranspose, mapStar_mulVec_one, WE_adj_mulVec_one]
  split_ifs <;> funext i <;> simp

end Wire

end SymPlGH.Paper.StepsTransport
