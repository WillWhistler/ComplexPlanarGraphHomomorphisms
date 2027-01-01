module

public import SymPlGH.Paper.Section15StepsLiftsOnePlaceSquares

/-!
# Section 15.11, Lemma 15.58 (c): the square of `φ` for the passage at one place

For lifts `X^♮`, `Y^♮` at the place `p_c`, a map `C : X^♮ ⊗ Y^♮ → Y^♮ ⊗ X^♮` and a map `σ : X ⊗ Y → Y ⊗ X`, write
`Φ_C = (1_M ⊗ C)(φ_X ⊗ 1)(1 ⊗ φ_Y)` and `Φ^σ = (φ_Y ⊗ 1)(1 ⊗ φ_X)(σ ⊗ 1_M)`, two maps `X ⊗ Y ⊗ M → M ⊗ Y^♮ ⊗ X^♮`.
The padding of `C` by `X^♮` after the insertion `I_Y` of the unit of the host is `(1 ⊗ ψ_X)(Φ_C ⊗ 1_H)(1 ⊗ Ω)`;
when `X` passes the unit of the host, `(I_Y ⊗ 1) σ = (1 ⊗ ψ_X)(Φ^σ ⊗ 1_H)(1 ⊗ Ω)`. Cancelling `ψ_X` and then `Ω`
(the slices of `Ω` span the leg `M`), the identity of `liftCross_hostIns` becomes `Φ_C = Φ^σ`.

* `crossPhiL`, `crossPhiR`, `hostOmegaIns`, `psiBeside`: the maps above.
* `padA_hostIns_eq`: `(1 ⊗ 1 ⊗ ψ)(1 ⊗ C ⊗ 1)(φ ⊗ 1 ⊗ 1)(1 ⊗ I_Y) = (1 ⊗ ψ_X) (Φ_C ⊗ 1)(1 ⊗ Ω)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo]
  [Fintype Yo] [DecidableEq Yo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- `Φ_C = (1_M ⊗ C)(φ_X ⊗ 1)(1 ⊗ φ_Y) : X ⊗ Y ⊗ M → M ⊗ Y^♮ ⊗ X^♮`. -/
def crossPhiL (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Yo cY) (c : Matrix (Y₂.Λ.L × Y₁.Λ.L) (Y₁.Λ.L × Y₂.Λ.L) ℂ) :
    Matrix ((Gm × Y₂.Λ.L) × Y₁.Λ.L) ((Xo × Yo) × Gm) ℂ :=
  Matrix.of fun o i => ∑ l', ∑ u', ∑ m', c (o.1.2, o.2) (l', u') * Y₁.Λ.φ (o.1.1, l') (i.1.1, m') *
    Y₂.Λ.φ (m', u') (i.1.2, i.2)

/-- `Φ^σ = (φ_Y ⊗ 1)(1 ⊗ φ_X)(σ ⊗ 1_M) : X ⊗ Y ⊗ M → M ⊗ Y^♮ ⊗ X^♮`. -/
def crossPhiR (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Yo cY) (σ : Matrix (Yo × Xo) (Xo × Yo) ℂ) :
    Matrix ((Gm × Y₂.Λ.L) × Y₁.Λ.L) ((Xo × Yo) × Gm) ℂ :=
  Matrix.of fun o i => ∑ y', ∑ x', ∑ m', σ (y', x') i.1 * Y₂.Λ.φ (o.1.1, o.1.2) (y', m') *
    Y₁.Λ.φ (m', o.2) (x', i.2)

variable (M sort pc) in
/-- The insertion of `Ω` beside a map from `Z ⊗ M`: `(A ⊗ 1_H)(1 ⊗ Ω)`. -/
def hostOmegaIns {O Z : Type} [Fintype Z] (A : Matrix O (Z × (CodeFamily.Tup (shoreFamily M) sort × strType q [true])) ℂ) :
    Matrix (O × (CodeFamily.Tup (shoreFamily M) sort × strType q [false])) Z ℂ :=
  Matrix.of fun p z => ∑ m, A p.1 (z, m) * hostOmega M sort pc (m, p.2)

/-- `1_{M U} ⊗ ψ : M ⊗ U ⊗ X^♮ ⊗ H → M ⊗ U ⊗ H ⊗ X`. -/
def psiBeside (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (U : Type) [DecidableEq U] :
    Matrix (((Gm × U) × Gh) × Xo) (((Gm × U) × Y₁.Λ.L) × Gh) ℂ :=
  Matrix.of fun a b => if a.1.1 = b.1.1 then Y₁.Λ.ψ (a.1.2, a.2) (b.1.2, b.2) else 0

/-- A reordering of six sums. -/
theorem sum_perm6_place {A B C' D' E F : Type} [Fintype A] [Fintype B] [Fintype C'] [Fintype D'] [Fintype E] [Fintype F]
    (f : A → B → C' → D' → E → F → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ d, ∑ c, ∑ g, ∑ e, ∑ b, ∑ a, f a b c d e g := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ b, ∑ a, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ d, ∑ e, ∑ g, f a b c d e g := by refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ a, ∑ e, ∑ g, f a b c d e g := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, ∑ g, f a b c d e g := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ a, f a b c d e g := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ d, ∑ e, ∑ g, ∑ a, f a b c d e g := by exact Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ b, ∑ e, ∑ g, ∑ a, f a b c d e g := by refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ e, ∑ b, ∑ g, ∑ a, f a b c d e g := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ e, ∑ g, ∑ b, ∑ a, f a b c d e g := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ e, ∑ g, ∑ b, ∑ a, f a b c d e g := by exact Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ g, ∑ e, ∑ b, ∑ a, f a b c d e g := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm

/-- A reordering of four sums. -/
theorem sum_perm4_place {A B C' D' : Type} [Fintype A] [Fintype B] [Fintype C'] [Fintype D']
    (f : A → B → C' → D' → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ b, ∑ a, ∑ c, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := by refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := by exact Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ a, ∑ c, f a b c d := by refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm

/-- A matrix after `1 ⊗ H`, entrywise. -/
theorem mul_one_kron_entry {A B X Y : Type} [Fintype B] [Fintype X] [DecidableEq X] (K : Matrix A (X × B) ℂ)
    (H : Matrix B Y ℂ) (a : A) (x : X) (y : Y) :
    (K * ((1 : Matrix X X ℂ) ⊗ₖ H)) a (x, y) = ∑ b, K a (x, b) * H b y := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- **The padding of `C` after the insertion of the unit of the host**:
`(1 ⊗ 1 ⊗ ψ)(1 ⊗ C ⊗ 1)(φ ⊗ 1 ⊗ 1)(1 ⊗ I_Y) = (1 ⊗ ψ_X)(Φ_C ⊗ 1)(1 ⊗ Ω)`. -/
theorem padA_hostIns_eq (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Yo cY) (c : Matrix (Y₂.Λ.L × Y₁.Λ.L) (Y₁.Λ.L × Y₂.Λ.L) ℂ) :
    padA2 (Mt := Gm) (Ut := Y₂.Λ.L) Y₁.Λ.ψ * padA3 (Mt := Gm) (Ht := Gh) c *
        padA4 (Ut := Y₂.Λ.L) (Ht := Gh) Y₁.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ hostIns Y₂) =
      psiBeside Y₁ Y₂.Λ.L * hostOmegaIns M sort pc (crossPhiL Y₁ Y₂ c) := by
  ext ⟨⟨⟨m, u⟩, h⟩, x₀⟩ ⟨x, y⟩
  rw [mul_one_kron_entry, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [padTriple_apply, hostIns, psiBeside, hostOmegaIns, crossPhiL, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.mk.injEq, ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sum_perm6_place, sum_perm4_place]
  repeat (apply Finset.sum_congr rfl; intro _ _)
  ring

/-- **An object that passes the unit of the host passes `Ω`**: `(1 ⊗ ψ)(φ ⊗ 1)(x' ⊗ Ω) = Ω ⊗ x'`, entrywise. -/
theorem host_omega_pass (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (ht : Transparent (cX []) (hostUnit M sort pc))
    (m' : Gm) (h : Gh) (x₀ x' : Xo) :
    ∑ a₀, ∑ h₀, (∑ l, Y.Λ.ψ (h, x₀) (l, h₀) * Y.Λ.φ (m', l) (x', a₀)) * hostOmega M sort pc (a₀, h₀) =
      if x₀ = x' then hostOmega M sort pc (m', h) else 0 := by
  have he : strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl *ᵥ hostOmega M sort pc =
      hostUnit M sort pc := by
    unfold hostOmega
    rw [Matrix.mulVec_mulVec, strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl,
      Matrix.one_mulVec]
  have hv : liftHostPass (M := M) (sort := sort) cX *ᵥ (fun p => (Pi.single x' (1 : ℂ) : Xo → ℂ) p.1 *
      hostOmega M sort pc p.2) = fun r => hostOmega M sort pc r.1 * (Pi.single x' (1 : ℂ) : Xo → ℂ) r.2 := by
    unfold liftHostPass
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, Matrix.one_mulVec, he,
      transparent_mulVec _ _ ht, kron_mulVec_prodVec, Matrix.one_mulVec]
    rfl
  have e := congrFun hv ((m', h), x₀)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, liftHostPass_apply hP Y, Pi.single_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at e
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at e
  rw [← e]
  simp only [Fintype.sum_prod_type]

/-- A reordering of 6 sums. -/
theorem sum_perm6b_place {A' B' C' D' E' F' : Type} [Fintype A'] [Fintype B'] [Fintype C'] [Fintype D'] [Fintype E'] [Fintype F']
    (f : A' → B' → C' → D' → E' → F' → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ g, ∑ e, ∑ d, ∑ a, ∑ b, ∑ c, f a b c d e g := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ a, ∑ b, ∑ c, ∑ d, ∑ g, ∑ e, f a b c d e g := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ g, ∑ d, ∑ e, f a b c d e g := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ g, ∑ c, ∑ d, ∑ e, f a b c d e g := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ a, ∑ g, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e g := by refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ g, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e g := by exact Finset.sum_comm
    _ = ∑ g, ∑ a, ∑ b, ∑ c, ∑ e, ∑ d, f a b c d e g := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ g, ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, f a b c d e g := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ g, ∑ a, ∑ e, ∑ b, ∑ c, ∑ d, f a b c d e g := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ g, ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d e g := by refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ g, ∑ e, ∑ a, ∑ b, ∑ d, ∑ c, f a b c d e g := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ g, ∑ e, ∑ a, ∑ d, ∑ b, ∑ c, f a b c d e g := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ g, ∑ e, ∑ d, ∑ a, ∑ b, ∑ c, f a b c d e g := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm


/-- **The right side after the insertion of the unit of the host**: when `X` passes the unit of the host,
`(I_Y ⊗ 1) σ = (1 ⊗ ψ_X)(Φ^σ ⊗ 1)(1 ⊗ Ω)`. -/
theorem hostIns_cross_eq (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Yo cY) (σ : Matrix (Yo × Xo) (Xo × Yo) ℂ)
    (ht : Transparent (cX []) (hostUnit M sort pc)) :
    (hostIns Y₂ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * σ = psiBeside Y₁ Y₂.Λ.L * hostOmegaIns M sort pc (crossPhiR Y₁ Y₂ σ) := by
  ext ⟨⟨⟨m, u⟩, h⟩, x₀⟩ ⟨x, y⟩
  have HT := host_omega_pass hP Y₁ ht
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, hostIns, psiBeside, hostOmegaIns, crossPhiR,
    Matrix.of_apply, Prod.mk.injEq, ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc ∑ y', (∑ m', Y₂.Λ.φ (m, u) (y', m') * hostOmega M sort pc (m', h)) * σ (y', x₀) (x, y)
      = ∑ y', ∑ x', ∑ m', σ (y', x') (x, y) * Y₂.Λ.φ (m, u) (y', m') *
          (if x₀ = x' then hostOmega M sort pc (m', h) else 0) := by
        refine Finset.sum_congr rfl fun y' _ => ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ y', ∑ x', ∑ m', σ (y', x') (x, y) * Y₂.Λ.φ (m, u) (y', m') *
          (∑ a₀, ∑ h₀, (∑ l, Y₁.Λ.ψ (h, x₀) (l, h₀) * Y₁.Λ.φ (m', l) (x', a₀)) * hostOmega M sort pc (a₀, h₀)) := by
        simp only [HT]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [sum_perm6b_place]
        repeat (apply Finset.sum_congr rfl; intro _ _)
        ring

/-- The insertion of `Ω` as a product of matrices. -/
theorem hostOmegaIns_eq {O Z : Type} [Fintype O] [DecidableEq O] [Fintype Z] [DecidableEq Z]
    (A : Matrix O (Z × (CodeFamily.Tup (shoreFamily M) sort × strType q [true])) ℂ) :
    hostOmegaIns M sort pc A = (A ⊗ₖ (1 : Matrix Gh Gh ℂ)) * coordRelabel (Equiv.prodAssoc Z Gm Gh) *
      ((1 : Matrix Z Z ℂ) ⊗ₖ Matrix.of fun a (_ : Unit) => hostOmega M sort pc a) *
      coordRelabel (Equiv.prodPUnit Z) := by
  ext ⟨o, ⟨g, t⟩⟩ z
  simp only [hostOmegaIns, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    coordRelabel_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodPUnit_apply, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel, Fintype.sum_unique]

/-- **A map beside the identity passes the insertion of `Ω`** when it passes `A` as a map `B'` of `M`, and the
pair `(B', C)` fixes `Ω`. -/
theorem hostOmegaIns_fix {O L Z : Type} [Fintype O] [DecidableEq O] [Fintype L] [DecidableEq L] [Fintype Z]
    [DecidableEq Z] (A : Matrix (O × L) (Z × (CodeFamily.Tup (shoreFamily M) sort × strType q [true])) ℂ)
    {ι : Type} [Fintype ι] (c : ι → ℂ) (B : ι → Matrix L L ℂ) (B' : ι → Matrix Gm Gm ℂ) (Cm : ι → Matrix Gh Gh ℂ)
    (hA : ∀ i, ((1 : Matrix O O ℂ) ⊗ₖ B i) * A = A * ((1 : Matrix Z Z ℂ) ⊗ₖ B' i))
    (hΩ : (∑ i, c i • (B' i ⊗ₖ Cm i)) *ᵥ hostOmega M sort pc = hostOmega M sort pc) :
    (((1 : Matrix O O ℂ) ⊗ₖ (∑ i, c i • (B i ⊗ₖ Cm i))).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) *
      hostOmegaIns M sort pc A = hostOmegaIns M sort pc A := by
  have key : (((1 : Matrix O O ℂ) ⊗ₖ (∑ i, c i • (B i ⊗ₖ Cm i))).submatrix (Equiv.prodAssoc _ _ _)
      (Equiv.prodAssoc _ _ _)) * (A ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (A ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (((1 : Matrix Z Z ℂ) ⊗ₖ (∑ i, c i • (B' i ⊗ₖ Cm i))).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) := by
    rw [sum_smul_kronecker_right, sum_smul_kronecker_right, submatrix_sum_smul, submatrix_sum_smul, Matrix.sum_mul,
      Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, one_kron_kron_assoc, one_kron_kron_assoc, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hA]
  rw [hostOmegaIns_eq]
  simp only [← Matrix.mul_assoc]
  rw [key, Matrix.mul_assoc _ _ (coordRelabel (Equiv.prodAssoc Z Gm Gh)), one_kron_submatrix_relabel]
  simp only [← Matrix.mul_assoc]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← vecCol_mulVec, hΩ]

/-- `1 ⊗ ψ`, regrouped. -/
theorem psiBeside_eq (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (U : Type) [Fintype U]
    [DecidableEq U] :
    psiBeside Y₁ U = ((1 : Matrix (Gm × U) (Gm × U) ℂ) ⊗ₖ Y₁.Λ.ψ).submatrix (Equiv.prodAssoc _ _ _)
      (Equiv.prodAssoc _ _ _) := by
  ext ⟨⟨o, h⟩, x⟩ ⟨⟨o', l⟩, h'⟩
  simp [psiBeside, Matrix.one_apply]

/-- `(1 ⊗ B) A`, entrywise. -/
theorem one_kron_mul_entry {O L W : Type} [Fintype O] [DecidableEq O] [Fintype L] (B : Matrix L L ℂ)
    (A : Matrix (O × L) W ℂ) (o : O) (l : L) (w : W) :
    (((1 : Matrix O O ℂ) ⊗ₖ B) * A) (o, l) w = ∑ l₀, B l l₀ * A (o, l₀) w := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single o (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- `φ` carries the right action on `M` to that of the lift, entrywise. -/
theorem phi_right_apply (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (η : G → ℂ) (m : Gm) (l : Y.Λ.L)
    (x : Xo) (m'' : Gm) :
    ∑ l₀, Y.Λ.bim.r η l l₀ * Y.Λ.φ (m, l₀) (x, m'') =
      ∑ m₃, Y.Λ.φ (m, l) (x, m₃) * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η m₃ m'' := by
  have e := congrFun (congrFun (Y.Λ.φ_right η) (m, l)) (x, m'')
  erw [Matrix.mul_apply, Matrix.mul_apply] at e
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at e
  exact e.symm

/-- A reordering of 4 sums. -/
theorem sum_perm4c_place {A' B' C' D' : Type} [Fintype A'] [Fintype B'] [Fintype C'] [Fintype D']
    (f : A' → B' → C' → D' → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := by refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm


/-- A reordering of 4 sums. -/
theorem sum_perm4d_place {A' B' C' D' : Type} [Fintype A'] [Fintype B'] [Fintype C'] [Fintype D']
    (f : A' → B' → C' → D' → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := by exact Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ d, f a b c d := by refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm


/-- **`Φ^σ` carries the right action on `M` to that of `X^♮`.** -/
theorem crossPhiR_right (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Yo cY) (σ : Matrix (Yo × Xo) (Xo × Yo) ℂ) (η : G → ℂ) :
    crossPhiR Y₁ Y₂ σ * ((1 : Matrix (Xo × Yo) (Xo × Yo) ℂ) ⊗ₖ
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) =
    ((1 : Matrix (Gm × Y₂.Λ.L) (Gm × Y₂.Λ.L) ℂ) ⊗ₖ Y₁.Λ.bim.r η) * crossPhiR Y₁ Y₂ σ := by
  ext ⟨⟨m, u⟩, l⟩ ⟨⟨x, y⟩, m''⟩
  rw [mul_one_kron_entry, one_kron_mul_entry]
  simp only [crossPhiR, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [sum_perm4d_place]
  conv_rhs => rw [sum_perm4d_place]
  apply Finset.sum_congr rfl; intro y' _
  apply Finset.sum_congr rfl; intro x' _
  apply Finset.sum_congr rfl; intro m' _
  have k := phi_right_apply Y₁ η m' l x' m''
  calc ∑ i, σ (y', x') (x, y) * Y₂.Λ.φ (m, u) (y', m') * Y₁.Λ.φ (m', l) (x', i) *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η i m''
      = σ (y', x') (x, y) * Y₂.Λ.φ (m, u) (y', m') * ∑ i, Y₁.Λ.φ (m', l) (x', i) *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η i m'' := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [← k, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- A reordering of 4 sums. -/
theorem sum_perm4e_place {A' B' C' D' : Type} [Fintype A'] [Fintype B'] [Fintype C'] [Fintype D']
    (f : A' → B' → C' → D' → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ d, ∑ c, ∑ a, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := by exact Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ d, ∑ c, f a b c d := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ b, ∑ d, ∑ a, ∑ c, f a b c d := by refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm
    _ = ∑ b, ∑ d, ∑ c, ∑ a, f a b c d := by refine Finset.sum_congr rfl fun _ _ => ?_; refine Finset.sum_congr rfl fun _ _ => ?_; exact Finset.sum_comm


/-- **`Φ_C` carries the right action on `M` to that of `X^♮`** when `C` carries the right action of `Y^♮` to that of
`X^♮`. -/
theorem crossPhiL_right (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Yo cY) (c : Matrix (Y₂.Λ.L × Y₁.Λ.L) (Y₁.Λ.L × Y₂.Λ.L) ℂ)
    (η : G → ℂ) (hc : c * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ Y₂.Λ.bim.r η) =
      ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ Y₁.Λ.bim.r η) * c) :
    crossPhiL Y₁ Y₂ c * ((1 : Matrix (Xo × Yo) (Xo × Yo) ℂ) ⊗ₖ
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) =
    ((1 : Matrix (Gm × Y₂.Λ.L) (Gm × Y₂.Λ.L) ℂ) ⊗ₖ Y₁.Λ.bim.r η) * crossPhiL Y₁ Y₂ c := by
  ext ⟨⟨m, u⟩, l⟩ ⟨⟨x, y⟩, m''⟩
  have hce : ∀ l' u₀, ∑ u', c (u, l) (l', u') * Y₂.Λ.bim.r η u' u₀ = ∑ l₀, Y₁.Λ.bim.r η l l₀ * c (u, l₀) (l', u₀) := by
    intro l' u₀
    have e := congrFun (congrFun hc (u, l)) (l', u₀)
    rw [mul_one_kron_entry, one_kron_mul_entry] at e
    exact e
  rw [mul_one_kron_entry, one_kron_mul_entry]
  simp only [crossPhiL, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [sum_perm4e_place]
  conv_rhs => rw [sum_perm4e_place]
  apply Finset.sum_congr rfl; intro l' _
  apply Finset.sum_congr rfl; intro m' _
  have hφ := fun u' => phi_right_apply Y₂ η m' u' y m''
  calc ∑ u', ∑ m₃, c (u, l) (l', u') * Y₁.Λ.φ (m, l') (x, m') * Y₂.Λ.φ (m', u') (y, m₃) *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η m₃ m''
      = ∑ u', c (u, l) (l', u') * Y₁.Λ.φ (m, l') (x, m') * ∑ u₀, Y₂.Λ.bim.r η u' u₀ * Y₂.Λ.φ (m', u₀) (y, m'') := by
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [hφ u', Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ u₀, (∑ u', c (u, l) (l', u') * Y₂.Λ.bim.r η u' u₀) * Y₁.Λ.φ (m, l') (x, m') * Y₂.Λ.φ (m', u₀) (y, m'') := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [hce, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `φ` is fixed by the cut of the leg `M` on its source, entrywise. -/
theorem phi_legMs_apply (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (a : Gm × Y.Λ.L) (x : Xo) (m : Gm) :
    ∑ b, Y.Λ.φ a (x, b) * legMs (q := q) sort pc b m = Y.Λ.φ a (x, m) := by
  have hφP : Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) = Y.Λ.φ := by
    rw [← Y.Λ.φ_source, ← Matrix.mul_assoc, lift_phi_partial hpc Y]
  have e := congrFun (congrFun hφP a) (x, m)
  rw [mul_one_kron_entry] at e
  exact e

/-- `Ω` is cut by the leg `H`. -/
theorem hostOmega_legH (hpc : IsPlace M sort pc) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc) *ᵥ hostOmega M sort pc = hostOmega M sort pc := by
  obtain ⟨-, hr, -⟩ := isPlace_facts hpc
  conv_lhs => rw [← hostOmega_cut hpc]
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul, (hr _ _).1]
  exact hostOmega_cut hpc

/-- **`ψ ⊗ 1` is faithful on the insertions of `Ω` beside the maps that carry the right action** on `M` to that of
the lift. -/
theorem psiBeside_cancel (hpc : IsPlace M sort pc) (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    {U Z : Type} [Fintype U] [DecidableEq U] [Fintype Z] [DecidableEq Z]
    (A A' : Matrix ((Gm × U) × Y₁.Λ.L) (Z × Gm) ℂ)
    (hA : ∀ η, ((1 : Matrix (Gm × U) (Gm × U) ℂ) ⊗ₖ Y₁.Λ.bim.r η) * A =
      A * ((1 : Matrix Z Z ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η))
    (hA' : ∀ η, ((1 : Matrix (Gm × U) (Gm × U) ℂ) ⊗ₖ Y₁.Λ.bim.r η) * A' =
      A' * ((1 : Matrix Z Z ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η))
    (h : psiBeside Y₁ U * hostOmegaIns M sort pc A = psiBeside Y₁ U * hostOmegaIns M sort pc A') :
    hostOmegaIns M sort pc A = hostOmegaIns M sort pc A' := by
  have hgram : (psiBeside Y₁ U)ᴴ * psiBeside Y₁ U =
      (((1 : Matrix (Gm × U) (Gm × U) ℂ) ⊗ₖ balanceWith sort Y₁.Λ.bim.r
          (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix (Equiv.prodAssoc _ _ _)
          (Equiv.prodAssoc _ _ _)) *
        (((1 : Matrix (Gm × U) (Gm × U) ℂ) ⊗ₖ ∑ _i : Unit, (1 : ℂ) •
          ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc)).submatrix (Equiv.prodAssoc _ _ _)
          (Equiv.prodAssoc _ _ _)) := by
    rw [psiBeside_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_kronecker,
      conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Y₁.Λ.ψ_source, Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    simp
  have hfix : ∀ B : Matrix ((Gm × U) × Y₁.Λ.L) (Z × Gm) ℂ,
      (∀ η, ((1 : Matrix (Gm × U) (Gm × U) ℂ) ⊗ₖ Y₁.Λ.bim.r η) * B =
        B * ((1 : Matrix Z Z ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η)) →
      (psiBeside Y₁ U)ᴴ * psiBeside Y₁ U * hostOmegaIns M sort pc B = hostOmegaIns M sort pc B := by
    intro B hB
    rw [hgram, Matrix.mul_assoc]
    rw [hostOmegaIns_fix B (fun _ : Unit => (1 : ℂ)) (fun _ => 1) (fun _ => 1)
      (fun _ => legHs (shoreKindCharts M) sort pc) (fun _ => by rw [Matrix.one_kronecker_one, Matrix.one_mul,
        Matrix.one_kronecker_one, Matrix.mul_one]) (by simpa using hostOmega_legH hpc)]
    unfold balanceWith
    exact hostOmegaIns_fix B _ _ _ _ (fun p => hB _) hostOmega_balance
  rw [← hfix A hA, ← hfix A' hA', Matrix.mul_assoc, h, ← Matrix.mul_assoc]

/-- **The square of `φ`** (Lemma 15.58 (c), proof): if `C` carries the right action of `Y^♮` to that of `X^♮`,
`X` passes the unit of the host, and the padding of `C` by `X^♮` after the insertion `I_Y` is `(I_Y ⊗ 1) σ`, then
`(1_M ⊗ C)(φ_X ⊗ 1)(1 ⊗ φ_Y) = (φ_Y ⊗ 1)(1 ⊗ φ_X)(σ ⊗ 1_M)`. -/
theorem crossPhi_eq (hpc : IsPlace M sort pc) (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Yo cY) (c : Matrix (Y₂.Λ.L × Y₁.Λ.L) (Y₁.Λ.L × Y₂.Λ.L) ℂ)
    (σ : Matrix (Yo × Xo) (Xo × Yo) ℂ)
    (hc : ∀ η, c * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ Y₂.Λ.bim.r η) = ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ Y₁.Λ.bim.r η) * c)
    (ht : Transparent (cX []) (hostUnit M sort pc))
    (hB : padA2 (Mt := Gm) (Ut := Y₂.Λ.L) Y₁.Λ.ψ * padA3 (Mt := Gm) (Ht := Gh) c *
        padA4 (Ut := Y₂.Λ.L) (Ht := Gh) Y₁.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ hostIns Y₂) =
      (hostIns Y₂ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * σ) :
    crossPhiL Y₁ Y₂ c = crossPhiR Y₁ Y₂ σ := by
  have hP := (isPlace_legs hpc).1
  have hL : ∀ η, ((1 : Matrix (Gm × Y₂.Λ.L) (Gm × Y₂.Λ.L) ℂ) ⊗ₖ Y₁.Λ.bim.r η) * crossPhiL Y₁ Y₂ c =
      crossPhiL Y₁ Y₂ c * ((1 : Matrix (Xo × Yo) (Xo × Yo) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) :=
    fun η => (crossPhiL_right Y₁ Y₂ c η (hc η)).symm
  have hR : ∀ η, ((1 : Matrix (Gm × Y₂.Λ.L) (Gm × Y₂.Λ.L) ℂ) ⊗ₖ Y₁.Λ.bim.r η) * crossPhiR Y₁ Y₂ σ =
      crossPhiR Y₁ Y₂ σ * ((1 : Matrix (Xo × Yo) (Xo × Yo) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) :=
    fun η => (crossPhiR_right Y₁ Y₂ σ η).symm
  have h1 : psiBeside Y₁ Y₂.Λ.L * hostOmegaIns M sort pc (crossPhiL Y₁ Y₂ c) =
      psiBeside Y₁ Y₂.Λ.L * hostOmegaIns M sort pc (crossPhiR Y₁ Y₂ σ) := by
    rw [← padA_hostIns_eq, hB, hostIns_cross_eq hP Y₁ Y₂ σ ht]
  have h2 := psiBeside_cancel hpc Y₁ _ _ hL hR h1
  have hΔ := omega_cancel M hpc (crossPhiL Y₁ Y₂ c - crossPhiR Y₁ Y₂ σ)
    (fun η => (1 : Matrix (Gm × Y₂.Λ.L) (Gm × Y₂.Λ.L) ℂ) ⊗ₖ Y₁.Λ.bim.r η)
    (fun η => by rw [Matrix.sub_mul, Matrix.mul_sub, ← hL, ← hR])
    (fun z h1' => by
      funext o
      have e := congrFun (congrFun h2 (o, h1')) z
      simp only [hostOmegaIns, Matrix.of_apply] at e
      show ∑ p, (crossPhiL Y₁ Y₂ c - crossPhiR Y₁ Y₂ σ) o p *
        ((Pi.single z 1 : Xo × Yo → ℂ) p.1 * hostOmega M sort pc (p.2, h1')) = 0
      rw [Fintype.sum_prod_type]
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.sub_apply, sub_mul,
        Finset.sum_sub_distrib, e, sub_self])
  have hLP : crossPhiL Y₁ Y₂ c * ((1 : Matrix (Xo × Yo) (Xo × Yo) ℂ) ⊗ₖ legMs (q := q) sort pc) = crossPhiL Y₁ Y₂ c := by
    ext o ⟨⟨x, y⟩, m''⟩
    rw [mul_one_kron_entry]
    simp only [crossPhiL, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [← phi_legMs_apply hpc Y₂ (m', u') y m'', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hRP : crossPhiR Y₁ Y₂ σ * ((1 : Matrix (Xo × Yo) (Xo × Yo) ℂ) ⊗ₖ legMs (q := q) sort pc) = crossPhiR Y₁ Y₂ σ := by
    ext o ⟨⟨x, y⟩, m''⟩
    rw [mul_one_kron_entry]
    simp only [crossPhiR, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [← phi_legMs_apply hpc Y₁ (m', o.2) u' m'', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Matrix.sub_mul, sub_eq_zero, hLP, hRP] at hΔ
  exact hΔ

end SymPlGH.Paper.Section15Steps
