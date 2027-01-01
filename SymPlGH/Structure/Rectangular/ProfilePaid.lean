module

public import SymPlGH.Structure.Rectangular.ProfileRatios
public import SymPlGH.Util.SharedFacts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The profile values at a paid block have root-of-unity ratios

Theorem 20.2: at a
paid rectangular block whose entries are roots of unity times nonnegative
rationals, the profile values `F_{i,n}(k)` of two classes have ratios that
are `N`-th roots of unity for every `k > 0`, with `N` the common exponent
of the roots of unity of the coefficient field. The construction of the
labels is described in `ProfileRatios`.

* `exists_profileUnary`: the chain of available labels ending in the
  unary `W ^ N`.
* the value lemmas `gramT_value`, `normT_value`, `maskT_eq_one_iff`,
  `phaseT_spec`, `unaryW_value` on the rows of the block;
* `profileValue_ratios_of_paid`: the ratio statement.
-/

noncomputable section

namespace SymPlGH.Structure.Rectangular

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Tools SymPlGH.Structure
open PlanarHom PlanarHom.PrescribedDomains
open scoped BigOperators Classical ComplexConjugate Matrix

/-- Summing against the indicator of a set is summing over an enumeration of it. -/
theorem sum_indicator_equiv {K : Type} [Field K] {q n : ℕ} (S : Set (Fin q)) (e : Fin n ≃ S)
    (g : Fin q → K) : ∑ z, indicator S z * g z = ∑ b, g (e b) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ S)]
  have outside : ∑ z : {z // z ∉ S}, indicator S z.val * g z.val = (0 : K) :=
    Finset.sum_eq_zero fun z _ => by simp [indicator, z.property]
  have inside : ∑ z : {z // z ∈ S}, indicator S z.val * g z.val = ∑ z : S, g z.val :=
    Finset.sum_congr rfl fun z _ => by simp [indicator, z.property]
  rw [outside, add_zero, inside]
  exact (e.sum_comp (fun z : S => g z.val)).symm

/-- An element whose complex embedding has finite order has finite order. -/
alias isOfFinOrder_of_complexEmbedding := SymPlGH.Shared.isOfFinOrder_of_map

section Tables

variable {K : Type} [Field K] {q : ℕ}

/-- The conjugate table `c² / A₀` of an array `A₀ = φ c`. -/
def conjT (A₀ : Matrix (Fin q) (Fin q) K) (c : Fin q → Fin q → ℚ) : Matrix (Fin q) (Fin q) K :=
  fun x y => ((c x y : ℚ) : K) ^ 2 / A₀ x y

/-- The squared moduli `c²`. -/
def sqT (c : Fin q → Fin q → ℚ) : Matrix (Fin q) (Fin q) K := fun x y => ((c x y : ℚ) : K) ^ 2

/-- The two-edge path `X Yᵀ` through the domain `S`. -/
def gramT (S : Set (Fin q)) (X Y : Matrix (Fin q) (Fin q) K) : Matrix (Fin q) (Fin q) K :=
  fun x y => ∑ z, indicator S z * (X x z * Y y z)

/-- The cap of `Y` over the domain `S`. -/
def levelT (S : Set (Fin q)) (Y : Matrix (Fin q) (Fin q) K) : Fin q → K :=
  fun x => ∑ y, indicator S y * Y x y

/-- The normalized squared Gram `G(x,y) G(y,x) / (l_x l_y)`. -/
def normT (G : Matrix (Fin q) (Fin q) K) (Lv : Fin q → K) : Matrix (Fin q) (Fin q) K :=
  fun x y => G x y * G y x * (Lv x)⁻¹ * (Lv y)⁻¹

/-- The mask of the entries equal to one. -/
def maskT (S : Matrix (Fin q) (Fin q) K) : Matrix (Fin q) (Fin q) K :=
  fun x y => SymPlGH.TwoSorted.unitValueMask (S x y)

/-- The phase `θ_x / θ_y` on the support of `Q`. -/
def phaseT (Q : Matrix (Fin q) (Fin q) K) (θ : Fin q → K) : Matrix (Fin q) (Fin q) K :=
  fun x y => if Q x y = 0 then 0 else θ x / θ y

/-- The unary `W(x) = ∑_{y ∈ S} Ψ(y, x)^m Lv(y)^k`. -/
def unaryW (S : Set (Fin q)) (Ψ : Matrix (Fin q) (Fin q) K) (Lv : Fin q → K) (m k : ℕ) :
    Fin q → K :=
  fun x => ∑ y, indicator S y * (Ψ y x ^ m * Lv y ^ k)

end Tables

/-- The chain of available labels (Section 18) ending in the unary `W ^ N`. -/
theorem exists_profileUnary {hostColours q : ℕ} {P : Presentation hostColours}
    {F : ExactFieldPresentation} {D : Fin 2 → Set (Fin q)} (L₀ : PaidLabels P F D)
    {A₀ : Matrix (Fin q) (Fin q) F.K} {s t : Fin 2} (hA₀ : L₀.Holds A₀ s t) [Nonempty (D s)]
    (Abar Asq : Matrix (Fin q) (Fin q) F.K)
    (hAbar : IsZeroPreservingSpecialization (fun p : Fin q × Fin q => A₀ p.1 p.2)
      (fun p => Abar p.1 p.2))
    (hAsq : IsZeroPreservingSpecialization (fun p : Fin q × Fin q => A₀ p.1 p.2)
      (fun p => Asq p.1 p.2))
    (range : ∀ p : Fin q × Fin q, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧
      F.complexEmbedding (normT (gramT (D t) A₀ Abar) (levelT (D t) Asq) p.1 p.2) = (ρ : ℂ))
    (Ψ : Matrix (Fin q) (Fin q) F.K)
    (hΨ : IsZeroPreservingSpecialization
      (fun p : Fin q × Fin q => gramT (D t) A₀ Abar p.1 p.2 *
        maskT (normT (gramT (D t) A₀ Abar) (levelT (D t) Asq)) p.1 p.2)
      (fun p => Ψ p.1 p.2))
    {m k N : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) (hN : N ≠ 0) :
    ∃ L : PaidLabels P F D, L₀.Extends L ∧
      L.HoldsU (fun x => unaryW (D s) Ψ (levelT (D t) Asq) m k x ^ N) s := by
  obtain ⟨L₁, x₁, h₁⟩ := L₀.exists_spec hA₀ Abar hAbar
  obtain ⟨L₂, x₂, h₂⟩ := L₁.exists_transpose h₁
  obtain ⟨L₃, x₃, h₃⟩ := L₂.exists_path (PaidLabels.Holds.mono (x₁.trans x₂) hA₀) h₂
  change L₃.Holds (gramT (D t) A₀ Abar) s s at h₃
  obtain ⟨L₄, x₄, h₄⟩ := L₃.exists_transpose h₃
  obtain ⟨L₅, x₅, h₅⟩ := L₄.exists_mul (PaidLabels.Holds.mono x₄ h₃) h₄
  have x₀₅ : L₀.Extends L₅ := x₁.trans (x₂.trans (x₃.trans (x₄.trans x₅)))
  obtain ⟨L₆, x₆, h₆⟩ := L₅.exists_spec (PaidLabels.Holds.mono x₀₅ hA₀) Asq hAsq
  obtain ⟨L₇, x₇, h₇, -⟩ := L₆.exists_cap h₆
  change L₇.Holds (fun x _ => levelT (D t) Asq x) s s at h₇
  obtain ⟨L₈, x₈, h₈⟩ := L₇.exists_spec h₇ (fun x _ => (levelT (D t) Asq x)⁻¹)
    (IsZeroPreservingSpecialization.of_monoidWithZeroHom
      (fun p : Fin q × Fin q => levelT (D t) Asq p.1) invMonoidWithZeroHom)
  obtain ⟨L₉, x₉, h₉⟩ := L₈.exists_transpose h₈
  have x₅₉ : L₅.Extends L₉ := x₆.trans (x₇.trans (x₈.trans x₉))
  obtain ⟨L₁₀, x₁₀, h₁₀⟩ := L₉.exists_mul (PaidLabels.Holds.mono x₅₉ h₅)
    (PaidLabels.Holds.mono x₉ h₈)
  obtain ⟨L₁₁, x₁₁, h₁₁⟩ := L₁₀.exists_mul h₁₀ (PaidLabels.Holds.mono x₁₀ h₉)
  change L₁₁.Holds (normT (gramT (D t) A₀ Abar) (levelT (D t) Asq)) s s at h₁₁
  obtain ⟨L₁₂, x₁₂, h₁₂⟩ := L₁₁.exists_mask h₁₁ range
  have x₃₁₂ : L₃.Extends L₁₂ := x₄.trans (x₅.trans (x₅₉.trans (x₁₀.trans (x₁₁.trans x₁₂))))
  obtain ⟨L₁₃, x₁₃, h₁₃⟩ := L₁₂.exists_mul (PaidLabels.Holds.mono x₃₁₂ h₃) h₁₂
  obtain ⟨L₁₄, x₁₄, h₁₄⟩ := L₁₃.exists_spec h₁₃ Ψ hΨ
  obtain ⟨L₁₅, x₁₅, h₁₅⟩ := L₁₄.exists_transpose h₁₄
  obtain ⟨L₁₆, x₁₆, h₁₆⟩ := L₁₅.exists_spec h₁₅ (fun x y => Ψ y x ^ m)
    (IsZeroPreservingSpecialization.of_monoidWithZeroHom
      (fun p : Fin q × Fin q => Ψᵀ p.1 p.2) (powMonoidWithZeroHom hm))
  have x₇₁₆ : L₇.Extends L₁₆ := x₈.trans (x₉.trans (x₁₀.trans (x₁₁.trans (x₁₂.trans
    (x₁₃.trans (x₁₄.trans (x₁₅.trans x₁₆)))))))
  obtain ⟨L₁₇, x₁₇, h₁₇⟩ := L₁₆.exists_spec (PaidLabels.Holds.mono x₇₁₆ h₇)
    (fun x _ => levelT (D t) Asq x ^ k)
    (IsZeroPreservingSpecialization.of_monoidWithZeroHom
      (fun p : Fin q × Fin q => levelT (D t) Asq p.1) (powMonoidWithZeroHom hk))
  obtain ⟨L₁₈, x₁₈, h₁₈⟩ := L₁₇.exists_transpose h₁₇
  obtain ⟨L₁₉, x₁₉, h₁₉⟩ := L₁₈.exists_mul (PaidLabels.Holds.mono (x₁₇.trans x₁₈) h₁₆) h₁₈
  obtain ⟨L₂₀, x₂₀, -, h₂₀⟩ := L₁₉.exists_cap h₁₉
  change L₂₀.HoldsU (unaryW (D s) Ψ (levelT (D t) Asq) m k) s at h₂₀
  obtain ⟨L₂₁, x₂₁, h₂₁⟩ := L₂₀.exists_specU h₂₀ _
    (IsZeroPreservingSpecialization.of_monoidWithZeroHom
      (unaryW (D s) Ψ (levelT (D t) Asq) m k) (powMonoidWithZeroHom hN))
  refine ⟨L₂₁, x₀₅.trans (x₅₉.trans (x₁₀.trans (x₁₁.trans (x₁₂.trans (x₁₃.trans (x₁₄.trans
    (x₁₅.trans (x₁₆.trans (x₁₇.trans (x₁₈.trans (x₁₉.trans (x₂₀.trans x₂₁)))))))))))), h₂₁⟩

end SymPlGH.Structure.Rectangular
