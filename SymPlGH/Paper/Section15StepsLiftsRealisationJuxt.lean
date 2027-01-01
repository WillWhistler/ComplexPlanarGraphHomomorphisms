module

public import SymPlGH.Paper.Section15StepsLiftsReadout
public import SymPlGH.Paper.Section15StepsLiftsHostSandwich
public import SymPlGH.Paper.Section15StepsLiftsEncodingMorita
public import SymPlGH.Paper.Section15StepsLiftsLetterActions
public import SymPlGH.Paper.Section15StepsLiftsSecondWayRange

/-!
# Section 15.11, Lemma 15.46 ((10b)): the realisation of a juxtaposition is the product of the realisations

For strings `W₁`, `W₂` of fine classes with lifts at the place, and the lift of the juxtaposition `W₁ W₂`
identified with `W₁^♮ ⊗_𝒩 W₂^♮` by `U` (with the paddings of the product, (8b)), the realisation read out by a
family of readouts (`J_{W₁ W₂} = ε (J_{W₁} ⊗ J_{W₂}) (1 ⊗ F_{W₂})`) is the product of the realisations:
`ρ_{W₁ W₂} = ε (ρ_{W₁} ⊗ ρ_{W₂}) U`.

* `encoding_product_apply`: the encoding `A = (1_H ⊗ φ^*)(Ω ⊗ 1)` of the product lift, from the padding `φ` of the
  product.
* `capVec_cut_H`: `Ω` is cut by the leg `H`.
* `liftHostPass_string`: the host of a string, cut to the place.
* `hostSplit`, `hostSplit_mul_cut`, `encodingR_phi_host`, `hostSplit_string`, `phi_adjoint_cut`, `hostSplitter_phi_adjoint`: the splitter after `φ^*` is `(1_M ⊗ A) φ φ^*`.
* `prodPad_entry`, `prodPad_rhs_entry`, `juxtSplit`, `readout_juxt_eq`, `juxtSplit_encoding`, `absorb_entry`, `row_intertwine`, `row_cut`, `phi_range_absorb`, `liftEncoding_row`: the steps.
* `realOfString_append`: `ρ_{W₁ W₂} = ε (ρ_{W₁} ⊗ ρ_{W₂}) U`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Hh Mm W W₁ W₂ L L₁ L₂ : Type} [Fintype Hh] [Fintype Mm] [DecidableEq Mm] [Fintype W] [Fintype W₁]
  [Fintype W₂] [Fintype L] [DecidableEq L] [Fintype L₁] [Fintype L₂]

/-- **The encoding of a product lift**: if `(1 ⊗ U) φ = (φ₁ ⊗ 1)(1 ⊗ φ₂)` (read through `e : W ≃ W₁ × W₂`) and
`U^* U = 1`, then `Ω ⊗ φ^*` is `∑ U(p, x) (Ω ⊗ φ₁^*)(φ₂^*)`, entry by entry. -/
theorem encoding_product_apply (Ω : Hh × Mm → ℂ) (φ : Matrix (Mm × L) (W × Mm) ℂ)
    (φ₁ : Matrix (Mm × L₁) (W₁ × Mm) ℂ) (φ₂ : Matrix (Mm × L₂) (W₂ × Mm) ℂ) (U : Matrix (L₁ × L₂) L ℂ)
    (e : W ≃ W₁ × W₂) (hU : Uᴴ * U = 1)
    (hφ : ∀ (m₁ : Mm) (p : L₁ × L₂) (w : W) (m : Mm),
      ∑ l, U p l * φ (m₁, l) (w, m) = ∑ m₂, φ₁ (m₁, p.1) ((e w).1, m₂) * φ₂ (m₂, p.2) ((e w).2, m))
    (h : Hh) (w : W) (m : Mm) (x : L) :
    ∑ m₁, Ω (h, m₁) * star (φ (m₁, x) (w, m)) =
      ∑ p : L₁ × L₂, U p x * ∑ m₂, (∑ m₁, Ω (h, m₁) * star (φ₁ (m₁, p.1) ((e w).1, m₂))) *
        star (φ₂ (m₂, p.2) ((e w).2, m)) := by
  have hinv : ∀ m₁, φ (m₁, x) (w, m) = ∑ p : L₁ × L₂, star (U p x) * ∑ l, U p l * φ (m₁, l) (w, m) := by
    intro m₁
    have hx : ∀ l, ∑ p : L₁ × L₂, star (U p x) * U p l = if x = l then 1 else 0 := by
      intro l
      have := congrFun (congrFun hU x) l
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    calc φ (m₁, x) (w, m) = ∑ l, (if x = l then (1 : ℂ) else 0) * φ (m₁, l) (w, m) := by
          simp [Finset.sum_ite_eq]
      _ = ∑ l, (∑ p : L₁ × L₂, star (U p x) * U p l) * φ (m₁, l) (w, m) := by simp only [hx]
      _ = _ := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [hinv, hφ, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The splitting by `Ω` of a passage `D : X ⊗ M H → M H ⊗ X`**, `(D ⊗ 1_M)(1 ⊗ Ω) : X ⊗ M → M ⊗ H ⊗ X ⊗ M`. -/
def hostSplit {Xo : Type} (Ω : Hh × Mm → ℂ) (Dm : Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ) :
    Matrix (Mm × (Hh × (Xo × Mm))) (Xo × Mm) ℂ :=
  Matrix.of fun o i => ∑ h : Hh, Ω (h, o.2.2.2) * Dm ((o.1, o.2.1), o.2.2.1) (i.1, (i.2, h))

/-- **The splitting of a passage cut by the legs**: if `Q Ω = Ω`, the splitting of `D (1 ⊗ (P ⊗ Q))` is the
splitting of `D` cut by `P`. -/
theorem hostSplit_mul_cut {Xo : Type} [Fintype Xo] [DecidableEq Xo] [DecidableEq Hh] (Ω : Hh × Mm → ℂ)
    (Dm : Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ) (Pm : Matrix Mm Mm ℂ) (Qh : Matrix Hh Hh ℂ)
    (hQ : ∀ h₃ m, ∑ h, Qh h₃ h * Ω (h, m) = Ω (h₃, m)) :
    hostSplit Ω (Dm * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Pm ⊗ₖ Qh))) = hostSplit Ω Dm * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) := by
  ext ⟨m₁, h₀, w₂, m'⟩ ⟨w, m⟩
  simp only [hostSplit, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₃ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₃ _ => ?_
  have e := hQ h₃ m'
  calc ∑ h, Ω (h, m') * (Dm ((m₁, h₀), w₂) (w, m₃, h₃) * (Pm m₃ m * Qh h₃ h)) =
      (∑ h, Qh h₃ h * Ω (h, m')) * (Dm ((m₁, h₀), w₂) (w, m₃, h₃) * Pm m₃ m) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [e]; ring

/-- The entries of `(1 ⊗ U) φ (j^* ⊗ 1)` for the unitary `j` of a relabelling `e`. -/
theorem prodPad_entry {Xo Xo₁ Xo₂ : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo₁] [DecidableEq Xo₁]
    [Fintype Xo₂] [DecidableEq Xo₂] [DecidableEq L₁] [DecidableEq L₂] (e : Xo ≃ Xo₁ × Xo₂)
    (j : Matrix (Xo₁ × Xo₂) Xo ℂ) (hj : ∀ r x, j r x = if e x = r then 1 else 0)
    (U : Matrix (L₁ × L₂) L ℂ) (φ : Matrix (Mm × L) (Xo × Mm) ℂ) (m₁ : Mm) (p : L₁ × L₂) (w : Xo) (m : Mm) :
    (((1 : Matrix Mm Mm ℂ) ⊗ₖ U) * φ * (jᴴ ⊗ₖ (1 : Matrix Mm Mm ℂ))) (m₁, p) (e w, m) =
      ∑ l, U p l * φ (m₁, l) (w, m) := by
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, hj,
    Matrix.of_apply, Fintype.sum_prod_type, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, e.apply_eq_iff_eq]

/-- The entries of `(φ₁ ⊗ 1)(1 ⊗ φ₂)`, read on `M ⊗ (L₁ ⊗ L₂)` and `(X₁ ⊗ X₂) ⊗ M`. -/
theorem prodPad_rhs_entry {Xo₁ Xo₂ : Type} [Fintype Xo₁] [DecidableEq Xo₁] [Fintype Xo₂] [DecidableEq Xo₂]
    [DecidableEq L₁] [DecidableEq L₂] (φ₁ : Matrix (Mm × L₁) (Xo₁ × Mm) ℂ) (φ₂ : Matrix (Mm × L₂) (Xo₂ × Mm) ℂ)
    (m₁ : Mm) (p : L₁ × L₂) (w : Xo₁ × Xo₂) (m : Mm) :
    ((φ₁ ⊗ₖ (1 : Matrix L₂ L₂ ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((1 : Matrix Xo₁ Xo₁ ℂ) ⊗ₖ φ₂).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) (m₁, p) (w, m) =
      ∑ m₂, φ₁ (m₁, p.1) (w.1, m₂) * φ₂ (m₂, p.2) (w.2, m) := by
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem sum_four_swap_mid {A B C' D' : Type} [Fintype A] [Fintype B] [Fintype C'] [Fintype D'] (f : A → B → C' → D' → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem sum_four_rev {A B C' D' : Type} [Fintype A] [Fintype B] [Fintype C'] [Fintype D'] (f : A → B → C' → D' → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := sum_four_swap_mid f
    _ = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **The readout of a juxtaposition, as a product**: `F` read on `H ⊗ W ⊗ M` through `e : W ≃ W₁ × W₂`, the
first letters and `H` kept. -/
def juxtSplit (F₂ : Matrix (Mm × (Hh × (W₂ × Mm))) (W₂ × Mm) ℂ) (e : W ≃ W₁ × W₂) [DecidableEq Hh]
    [DecidableEq W₁] : Matrix ((Hh × (W₁ × Mm)) × (Hh × (W₂ × Mm))) (Hh × (W × Mm)) ℂ :=
  Matrix.of fun b a => (if b.1.1 = a.1 then 1 else 0) * (if b.1.2.1 = (e a.2.1).1 then 1 else 0) *
    F₂ (b.1.2.2, b.2) ((e a.2.1).2, a.2.2)

theorem readout_juxt_eq {Zt R₁ R₂ : Type} [Fintype R₁] [Fintype R₂] [DecidableEq Hh] [DecidableEq W₁]
    (J : Matrix Zt (Hh × (W × Mm)) ℂ) (Cc : Matrix Zt (R₁ × R₂) ℂ) (J₁ : Matrix R₁ (Hh × (W₁ × Mm)) ℂ)
    (J₂ : Matrix R₂ (Hh × (W₂ × Mm)) ℂ) (F₂ : Matrix (Mm × (Hh × (W₂ × Mm))) (W₂ × Mm) ℂ) (e : W ≃ W₁ × W₂)
    (hJ : ∀ z h w m, J z (h, (w, m)) = ∑ r₁, ∑ r₂, Cc z (r₁, r₂) *
      ∑ m₀, ∑ h₀, ∑ w₂, ∑ m', J₁ r₁ (h, ((e w).1, m₀)) * J₂ r₂ (h₀, (w₂, m')) * F₂ (m₀, (h₀, (w₂, m'))) ((e w).2, m)) :
    J = Cc * ((J₁ ⊗ₖ J₂) * juxtSplit F₂ e) := by
  ext z ⟨h, w, m⟩
  rw [hJ]
  simp only [juxtSplit, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mul_sum]

/-- **The key identity of the readout of a juxtaposition**: the splitter of the second string, applied to the
encoding of the product lift, is the product of the two encodings after `U`. -/
theorem juxtSplit_encoding [DecidableEq Hh] [DecidableEq W₁] [DecidableEq W₂] [DecidableEq L₁] [DecidableEq L₂]
    (F₂ : Matrix (Mm × (Hh × (W₂ × Mm))) (W₂ × Mm) ℂ) (e : W ≃ W₁ × W₂) (A : Matrix (Hh × (W × Mm)) L ℂ)
    (A₁ : Matrix (Hh × (W₁ × Mm)) L₁ ℂ) (A₂ : Matrix (Hh × (W₂ × Mm)) L₂ ℂ) (U : Matrix (L₁ × L₂) L ℂ)
    (φ₂ : Matrix (Mm × L₂) (W₂ × Mm) ℂ)
    (hA : ∀ h w m x, A (h, (w, m)) x =
      ∑ p : L₁ × L₂, U p x * ∑ m₂, A₁ (h, ((e w).1, m₂)) p.1 * star (φ₂ (m₂, p.2) ((e w).2, m)))
    (hF : F₂ * φ₂ᴴ = ((1 : Matrix Mm Mm ℂ) ⊗ₖ A₂) * (φ₂ * φ₂ᴴ))
    (habs : ∀ h w₁ m₀ p₃ x, ∑ m₂, ∑ p₂, (φ₂ * φ₂ᴴ) (m₀, p₃) (m₂, p₂) * ∑ p₁, A₁ (h, (w₁, m₂)) p₁ * U (p₁, p₂) x =
      ∑ p₁, A₁ (h, (w₁, m₀)) p₁ * U (p₁, p₃) x) :
    juxtSplit F₂ e * A = (A₁ ⊗ₖ A₂) * U := by
  ext ⟨⟨h, w₁, m₀⟩, ⟨h₀, w₂, m'⟩⟩ x
  have hFe : ∀ m₂ p₂, ∑ w : W₂, ∑ m : Mm, F₂ (m₀, (h₀, (w₂, m'))) (w, m) * star (φ₂ (m₂, p₂) (w, m)) =
      ∑ p₃, A₂ (h₀, (w₂, m')) p₃ * (φ₂ * φ₂ᴴ) (m₀, p₃) (m₂, p₂) := by
    intro m₂ p₂
    have := congrFun (congrFun hF (m₀, (h₀, (w₂, m')))) (m₂, p₂)
    have e2 : ∀ p₃, (φ₂ * φ₂ᴴ) (m₀, p₃) (m₂, p₂) = ∑ w : W₂, ∑ m : Mm, φ₂ (m₀, p₃) (w, m) * star (φ₂ (m₂, p₂) (w, m)) := by
      intro p₃
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    simp only [e2]
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    exact this
  -- the left side, the sum over `W` read through `e`
  have hL : (juxtSplit F₂ e * A) ((h, (w₁, m₀)), (h₀, (w₂, m'))) x =
      ∑ w : W₂, ∑ m : Mm, F₂ (m₀, (h₀, (w₂, m'))) (w, m) * A (h, (e.symm (w₁, w), m)) x := by
    rw [Matrix.mul_apply]
    simp only [juxtSplit, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [hL]
  calc ∑ w : W₂, ∑ m : Mm, F₂ (m₀, (h₀, (w₂, m'))) (w, m) * A (h, (e.symm (w₁, w), m)) x
      = ∑ w : W₂, ∑ m : Mm, ∑ p : L₁ × L₂, ∑ m₂ : Mm, (U p x * A₁ (h, (w₁, m₂)) p.1) *
          (F₂ (m₀, (h₀, (w₂, m'))) (w, m) * star (φ₂ (m₂, p.2) (w, m))) := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun m _ => ?_
        rw [hA, Equiv.apply_symm_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m₂ _ => by ring
    _ = ∑ p : L₁ × L₂, ∑ m₂ : Mm, ∑ w : W₂, ∑ m : Mm, (U p x * A₁ (h, (w₁, m₂)) p.1) *
          (F₂ (m₀, (h₀, (w₂, m'))) (w, m) * star (φ₂ (m₂, p.2) (w, m))) := sum_four_swap_mid _
    _ = ∑ p : L₁ × L₂, ∑ m₂ : Mm, (U p x * A₁ (h, (w₁, m₂)) p.1) *
          ∑ p₃, A₂ (h₀, (w₂, m')) p₃ * (φ₂ * φ₂ᴴ) (m₀, p₃) (m₂, p.2) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m₂ _ => ?_
        rw [← hFe, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by rw [Finset.mul_sum]
    _ = ∑ p₃, A₂ (h₀, (w₂, m')) p₃ * ∑ m₂, ∑ p₂, (φ₂ * φ₂ᴴ) (m₀, p₃) (m₂, p₂) *
          ∑ p₁, A₁ (h, (w₁, m₂)) p₁ * U (p₁, p₂) x := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.mul_sum]
        rw [sum_four_rev]
        refine Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun m₂ _ =>
          Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun p₁ _ => by ring
    _ = ∑ p₃, A₂ (h₀, (w₂, m')) p₃ * ∑ p₁, A₁ (h, (w₁, m₀)) p₁ * U (p₁, p₃) x := by
        simp only [habs]
    _ = ((A₁ ⊗ₖ A₂) * U) ((h, (w₁, m₀)), (h₀, (w₂, m'))) x := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
        simp only [Matrix.kroneckerMap_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun p₁ _ => by ring

/-- The entries of `P ((A ⊗ 1) U) = (A ⊗ 1) U`. -/
theorem absorb_entry [DecidableEq L₁] [DecidableEq L₂] (Pr : Matrix (Mm × L₂) (Mm × L₂) ℂ) (Ar : Matrix Mm L₁ ℂ)
    (U : Matrix (L₁ × L₂) L ℂ) (h : Pr * ((Ar ⊗ₖ (1 : Matrix L₂ L₂ ℂ)) * U) = (Ar ⊗ₖ (1 : Matrix L₂ L₂ ℂ)) * U)
    (m₀ : Mm) (p₃ : L₂) (x : L) :
    ∑ m₂, ∑ p₂, Pr (m₀, p₃) (m₂, p₂) * ∑ p₁, Ar m₂ p₁ * U (p₁, p₂) x = ∑ p₁, Ar m₀ p₁ * U (p₁, p₃) x := by
  have e := congrFun (congrFun h (m₀, p₃)) x
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero] at e
  exact e

/-- A row of a map into `H ⊗ W ⊗ M` that carries a family `R` to `1 ⊗ 1 ⊗ Q` carries it to `Q`. -/
theorem row_intertwine {Lt : Type} [Fintype Lt] [DecidableEq Hh] [DecidableEq W] (A : Matrix (Hh × (W × Mm)) Lt ℂ)
    (R : Matrix Lt Lt ℂ) (Q : Matrix Mm Mm ℂ)
    (hA : A * R = ((1 : Matrix Hh Hh ℂ) ⊗ₖ ((1 : Matrix W W ℂ) ⊗ₖ Q)) * A) (h : Hh) (w : W) :
    (Matrix.of fun m p => A (h, (w, m)) p) * R = Q * Matrix.of fun m p => A (h, (w, m)) p := by
  ext m p
  have e := congrFun (congrFun hA (h, (w, m))) p
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero] at e
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact e

/-- A row of `(1_H ⊗ B)(Ω ⊗ 1)` with `(1 ⊗ Q) B = B` is fixed by `Q`. -/
theorem row_cut {Lt Mm' : Type} [Fintype Lt] [Fintype Mm'] [DecidableEq W] (Ω : Hh × Mm' → ℂ)
    (B : Matrix (W × Mm) (Mm' × Lt) ℂ) (Q : Matrix Mm Mm ℂ) (hB : ((1 : Matrix W W ℂ) ⊗ₖ Q) * B = B) (h : Hh)
    (w : W) :
    Q * (Matrix.of fun m p => ∑ m₁, Ω (h, m₁) * B (w, m) (m₁, p)) =
      Matrix.of fun m p => ∑ m₁, Ω (h, m₁) * B (w, m) (m₁, p) := by
  ext m p
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  have e := congrFun (congrFun hB (w, m)) (m₁, p)
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero] at e
  rw [← e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- An encoding `(1_H ⊗ B)(Ω ⊗ 1)` with `Q Ω = Ω` and `(1 ⊗ P) B = B` is cut by `Q ⊗ 1 ⊗ P`. -/
theorem encoding_legs_cut {Lt Mm' : Type} [Fintype Lt] [Fintype Mm'] [DecidableEq Hh] [DecidableEq W]
    (Ω : Hh × Mm' → ℂ) (B : Matrix (W × Mm) (Mm' × Lt) ℂ) (Q : Matrix Hh Hh ℂ) (Pm : Matrix Mm Mm ℂ)
    (hΩ : ∀ h m, ∑ h', Q h h' * Ω (h', m) = Ω (h, m)) (hB : ((1 : Matrix W W ℂ) ⊗ₖ Pm) * B = B) :
    (Q ⊗ₖ ((1 : Matrix W W ℂ) ⊗ₖ Pm)) * (Matrix.of fun (a : Hh × (W × Mm)) (x : Lt) =>
        ∑ m₁, Ω (a.1, m₁) * B (a.2.1, a.2.2) (m₁, x)) =
      Matrix.of fun (a : Hh × (W × Mm)) (x : Lt) => ∑ m₁, Ω (a.1, m₁) * B (a.2.1, a.2.2) (m₁, x) := by
  ext ⟨h, w, m⟩ x
  have eB : ∀ m₁, ∑ m', Pm m m' * B (w, m') (m₁, x) = B (w, m) (m₁, x) := by
    intro m₁
    have e := congrFun (congrFun hB (w, m)) (m₁, x)
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero] at e
    exact e
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mul_sum, Finset.sum_mul]
  calc ∑ h' : Hh, ∑ m' : Mm, ∑ m₁ : Mm', Q h h' * Pm m m' * (Ω (h', m₁) * B (w, m') (m₁, x))
      = ∑ m₁ : Mm', ∑ h' : Hh, ∑ m' : Mm, Q h h' * Pm m m' * (Ω (h', m₁) * B (w, m') (m₁, x)) :=
        (Finset.sum_congr rfl fun h' _ => Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ m₁ : Mm', (∑ h' : Hh, Q h h' * Ω (h', m₁)) * (∑ m' : Mm, Pm m m' * B (w, m') (m₁, x)) := by
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun h' _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m' _ => by ring
    _ = _ := by simp only [hΩ, eB]

end Generic


section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **`Ω` is cut by the leg `H`**: `∑_h Q(h', h) Ω(h, m) = Ω(h', m)`. -/
theorem capVec_cut_H
    (hQ : legHs (shoreKindCharts M) sort pc * legHs (shoreKindCharts M) sort pc = legHs (shoreKindCharts M) sort pc)
    (hQh : (legHs (shoreKindCharts M) sort pc)ᴴ = legHs (shoreKindCharts M) sort pc) (h : Gh) (m : Gm) :
    ∑ h' : Gh, legHs (shoreKindCharts M) sort pc h h' * capVec M sort pc (h', m) = capVec M sort pc (h, m) := by
  set Q := legHs (shoreKindCharts M) sort pc with hQd
  set ev := legCap (shoreKindCharts M) sort pc with hev
  have e := legCap_mul_legHs_one (M := M) (pc := pc) hQ
  rw [← hQd, ← hev] at e
  have hentry : ∀ g : G, ∑ h' : Gh, ev g (h', m) * Q h' h = ev g (h, m) := by
    intro g
    have := congrFun (congrFun e g) (h, m)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at this
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      mul_one, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact this
  have hstar : ∀ h' : Gh, star (Q h' h) = Q h h' := by
    intro h'
    have := congrFun (congrFun hQh h) h'
    rw [Matrix.conjTranspose_apply] at this
    exact this
  simp only [capVec, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, CodeFamily.frameUnit, mul_one,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← hev]
  have h2 := congrArg star (hentry g)
  rw [star_sum] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [star_mul', hstar, mul_comm]

/-- **The passage of a string through the host, cut to the place**: for the passages `T ↦ C_T (1 ⊗ Q_T)` of a
string through the padded strings, `D_host = D_{host,W} (1 ⊗ (M ⊗ H))`. -/
theorem liftHostPass_string (L : List FineLetter) :
    liftHostPass (M := M) (sort := sort)
        (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L) =
      stringHostPass FP L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
        (legMs (q := q) sort pc ⊗ₖ legHs (shoreKindCharts M) sort pc)) := by
  simp only [liftHostPass, stringHostPass, cutStringThrough, Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, returning_host_concat, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

/-- **The second encoding after `φ` is the splitting of the passage through the host**:
`(1_M ⊗ B) φ = (D_host ⊗ 1_M)(1 ⊗ Ω)`. -/
theorem encodingR_phi_host {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ liftEncodingR Y) * Y.Λ.φ =
      hostSplit (capVec M sort pc) (liftHostPass (M := M) (sort := sort) cX) := by
  rw [liftHostPass_eq Y hP]
  ext ⟨m', h', ξ', m''⟩ ⟨ξ, m⟩
  simp only [hostSplit, liftEncodingR, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, Prod.mk.injEq, ite_and,
    ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [sum_three_last_first]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The splitting of the host of a string**, cut to the place, is the splitter cut by the leg `M`. -/
theorem hostSplit_string (hpc : IsPlace M sort pc) (L : List FineLetter) :
    hostSplit (capVec M sort pc) (liftHostPass (M := M) (sort := sort)
        (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L)) =
      hostSplitter FP L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ legMs (q := q) sort pc) := by
  obtain ⟨-, hr, -⟩ := isPlace_facts hpc
  rw [liftHostPass_string]
  exact hostSplit_mul_cut _ _ _ _ (capVec_cut_H (M := M) (pc := pc) (hr _ _).1 (hr _ _).2)

/-- `φ^*` is cut by the leg `M`: `(1 ⊗ l(p_c)) φ^* = φ^*`. -/
theorem phi_adjoint_cut {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) * (Y.Λ.φ)ᴴ = (Y.Λ.φ)ᴴ := by
  have hsrc : (Y.Λ.φ)ᴴ * Y.Λ.φ = (1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc := Y.Λ.φ_source
  have hsi : ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) =
      (1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]
  have h1 : Y.Λ.φ * ((Y.Λ.φ)ᴴ * Y.Λ.φ) = Y.Λ.φ := by rw [hsrc]; exact mul_balance_of_gram _ _ hsrc hsi
  have h2 : (Y.Λ.φ * ((Y.Λ.φ)ᴴ * Y.Λ.φ))ᴴ = (Y.Λ.φ)ᴴ := by rw [h1]
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at h2
  rw [← hsrc]
  exact h2

/-- **The splitter after `φ^*`**: `F_W φ^* = (1_M ⊗ A) φ φ^*` for the lift of a string at the place. -/
theorem hostSplitter_phi_adjoint (hpc : IsPlace M sort pc) {L : List FineLetter}
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) L) :
    hostSplitter FP L * (Y.Λ.φ)ᴴ = ((1 : Matrix Gm Gm ℂ) ⊗ₖ liftEncoding Y) * (Y.Λ.φ * (Y.Λ.φ)ᴴ) := by
  obtain ⟨hl, -, -⟩ := isPlace_facts hpc
  have hP := (hl (strType q [true])).1
  have hPh := (hl (strType q [true])).2
  rw [← liftEncodingR_eq_liftEncoding Y hP hPh Y.Λ.morita, ← Matrix.mul_assoc, encodingR_phi_host Y hP,
    hostSplit_string hpc, Matrix.mul_assoc, phi_adjoint_cut Y hP]

/-- **The encoding of the first lift after `U` lands in `M ⊗_𝒩 W₂^♮`, cut by the leg**: `φ₂ φ₂^*` fixes
`(A ⊗ 1) U` for a row `A : X^♮ → M` of the encoding that carries the right action. -/
theorem phi_range_absorb {Xo₁ Xo₂ L : Type} [Fintype Xo₁] [DecidableEq Xo₁] [Fintype Xo₂] [DecidableEq Xo₂]
    [Fintype L] [DecidableEq L]
    {cX₁ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₁) (Xo₁ × (G × strType q (padded T))) ℂ}
    {cX₂ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₂) (Xo₂ × (G × strType q (padded T))) ℂ}
    (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₁ cX₁) (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₂ cX₂)
    (U : Matrix (Y₁.Λ.L × Y₂.Λ.L) L ℂ) (hUU : Uᴴ * U = 1)
    (hUb : U * Uᴴ = balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l) (Ar : Matrix Gm Y₁.Λ.L ℂ)
    (hA : ∀ η, Ar * Y₁.Λ.bim.r η = adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η * Ar)
    (hAP : legMs (q := q) sort pc * Ar = Ar) :
    (Y₂.Λ.φ * (Y₂.Λ.φ)ᴴ) * ((Ar ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) * U) = (Ar ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) * U := by
  have hbal : balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Y₂.Λ.bim.l *
      (Ar ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) =
      (Ar ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) * balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l := by
    simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hA]
  have hbU : balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l * U = U := by
    rw [← hUb, Matrix.mul_assoc, hUU, Matrix.mul_one]
  rw [Y₂.Λ.φ_range, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Ar ⊗ₖ _), hbal, Matrix.mul_assoc, hbU,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hAP]

/-- A row of the encoding carries the right action and is cut by the leg `M`. -/
theorem liftEncoding_row {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (h : Gh) (w : Xo) :
    (∀ η, (Matrix.of fun m p => liftEncoding Y (h, (w, m)) p) * Y.Λ.bim.r η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η *
        Matrix.of fun m p => liftEncoding Y (h, (w, m)) p) ∧
    legMs (q := q) sort pc * (Matrix.of fun m p => liftEncoding Y (h, (w, m)) p) =
      Matrix.of fun m p => liftEncoding Y (h, (w, m)) p := by
  refine ⟨fun η => row_intertwine _ _ _ (liftEncoding_adjRight Y hP η) h w, ?_⟩
  exact row_cut (capVec M sort pc) (Y.Λ.φ)ᴴ _ (phi_adjoint_cut Y hP) h w

/-- **Lemma 15.46, a juxtaposition**: for readouts `J` of the strings and the lift of `W₁ W₂` identified with
`W₁^♮ ⊗_𝒩 W₂^♮` by `U` (with the paddings of the product), `ρ_{W₁ W₂} = ε (ρ_{W₁} ⊗ ρ_{W₂}) U`. -/
theorem realOfString_append (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    {J : Readout M d sort} {ν : List FineLetter → ℝ} (hJ : StringReadout FPc J ν) {L₁ L₂ : List FineLetter}
    (Y₁ : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) L₁)
    (Y₂ : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) L₂)
    (Y₁₂ : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) (L₁ ++ L₂))
    (U : Matrix (Y₁.Λ.L × Y₂.Λ.L) Y₁₂.Λ.L ℂ) (hU : IsProductLift Y₁ Y₂ Y₁₂ (stringJuxt d L₁ L₂) U) :
    realOfString J Y₁₂ =
      strConcatTo (shoreKindCharts M) sort (realPow (wordLen L₁)) (realPow (wordLen L₂)) (realPow (wordLen (L₁ ++ L₂)))
          (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append]) *
        ((realOfString J Y₁ ⊗ₖ realOfString J Y₂) * U) := by
  obtain ⟨hUU, hUb, -, -, -, hφ, -⟩ := hU
  obtain ⟨hl, -, -⟩ := isPlace_facts hpc
  have hP := (hl (strType q [true])).1
  set e := stringAppendEquiv d L₁ L₂ with he
  have hJe := readout_juxt_eq (juxtJ (fun T => FPc (padded T)) J L₁ L₂)
    (strConcatTo (shoreKindCharts M) sort (realPow (wordLen L₁)) (realPow (wordLen L₂)) (realPow (wordLen (L₁ ++ L₂)))
      (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append]))
    (J L₁) (J L₂) (hostSplitter (fun T => FPc (padded T)) L₂) e (fun z h w m => rfl)
  have hJA : J (L₁ ++ L₂) * liftEncoding Y₁₂ = juxtJ (fun T => FPc (padded T)) J L₁ L₂ * liftEncoding Y₁₂ :=
    (hJ.1.2 L₁ L₂).2 Y₁₂
  have hφe : ∀ (m₁ : Gm) (p : Y₁.Λ.L × Y₂.Λ.L) (w : stringWire d (L₁ ++ L₂)) (m : Gm),
      ∑ l, U p l * Y₁₂.Λ.φ (m₁, l) (w, m) =
        ∑ m₂, Y₁.Λ.φ (m₁, p.1) ((e w).1, m₂) * Y₂.Λ.φ (m₂, p.2) ((e w).2, m) := by
    intro m₁ p w m
    have k := congrFun (congrFun hφ (m₁, p)) (e w, m)
    rw [prodPad_entry e (stringJuxt d L₁ L₂) (fun r x => rfl) U Y₁₂.Λ.φ m₁ p w m, prodPad_rhs_entry] at k
    exact k
  have hA : ∀ h w m x, liftEncoding Y₁₂ (h, (w, m)) x =
      ∑ p : Y₁.Λ.L × Y₂.Λ.L, U p x * ∑ m₂, liftEncoding Y₁ (h, ((e w).1, m₂)) p.1 *
        star (Y₂.Λ.φ (m₂, p.2) ((e w).2, m)) := by
    intro h w m x
    simp only [liftEncoding, Matrix.of_apply, Matrix.conjTranspose_apply]
    exact encoding_product_apply (capVec M sort pc) Y₁₂.Λ.φ Y₁.Λ.φ Y₂.Λ.φ U e hUU hφe h w m x
  have habs : ∀ h w₁ m₀ p₃ x, ∑ m₂, ∑ p₂, (Y₂.Λ.φ * (Y₂.Λ.φ)ᴴ) (m₀, p₃) (m₂, p₂) *
      ∑ p₁, liftEncoding Y₁ (h, (w₁, m₂)) p₁ * U (p₁, p₂) x = ∑ p₁, liftEncoding Y₁ (h, (w₁, m₀)) p₁ * U (p₁, p₃) x := by
    intro h w₁ m₀ p₃ x
    obtain ⟨hr, hc⟩ := liftEncoding_row Y₁ hP h w₁
    exact absorb_entry _ (Matrix.of fun m p => liftEncoding Y₁ (h, (w₁, m)) p) U
      (phi_range_absorb Y₁ Y₂ U hUU hUb _ hr hc) m₀ p₃ x
  have hK := juxtSplit_encoding (hostSplitter (fun T => FPc (padded T)) L₂) e (liftEncoding Y₁₂) (liftEncoding Y₁) (liftEncoding Y₂) U
    Y₂.Λ.φ hA (hostSplitter_phi_adjoint hpc Y₂) habs
  unfold realOfString
  rw [hJA, hJe, Matrix.mul_assoc, Matrix.mul_assoc, hK, ← Matrix.mul_assoc (J L₁ ⊗ₖ J L₂), ← Matrix.mul_kronecker_mul]

end Shores

end SymPlGH.Paper.Section15Steps
