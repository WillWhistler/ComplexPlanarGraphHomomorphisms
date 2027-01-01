module

public import SymPlGH.Paper.Section15StepsLiftsOnesPass
public import SymPlGH.Paper.Section15StepsLiftsCrossSingle
public import SymPlGH.Paper.Section15StepsLiftsHostSandwich
public import SymPlGH.Paper.Section15StepsLiftsStringLiftMaps

/-!
# Section 15.11, Lemma 15.43 ((L2)): the lift of a vector passes every string

Let `u : 𝒩 → X^♮` be the lift of a vector `v` of the passing object (its padding is the insertion of `v`) and
suppose that the passage of the object through `T⁺` carries `v ⊗ s` to `E s ⊗ v`. Read the passage
`D_T = (C^* ⊗ 1) c_{X,T⁺} (1 ⊗ C)` on `M ⊗ (𝒩 ⊗ T) ⊗ H` at `v`, apply `(1 ⊗ 1 ⊗ ψ)^*` and trace out the two legs.
By (60b), `D_T = (1 ⊗ ψ)(1 ⊗ R_{X,T} ⊗ 1)(φ ⊗ 1)`, and the trace is `m m' R_{X,T} (u ⊗ 1)` on `𝒩 ⊗_𝒩 (𝒩 ⊗ T)`.
By the hypothesis on `v`, `D_T` at `v` is `C^* E C ⊗ v`, and `ψ^* (h ⊗ v) = (u ⊗ 1)(𝟙 ⊗ h)` up to the products over `𝒩`:
the trace is `m m' (1 ⊗ u)` on `(𝒩 ⊗ T) ⊗_𝒩 𝒩`. So `R_{X,T} (u ⊗ 1) = 1 ⊗ u`: the lifted vector passes `T`.

* `padVec`: the insertion of `v` beside `M ⊗ U ⊗ H`.
* `trace_padding_lift`, `trace_padding_vec`: the two traces.
* `liftedVectorPasses_of_transparent`: **the lift of a vector passes every string** that the object passes it
  through.
* `liftedVectorPasses_gradeZero`: for an object of grade zero and `v = ι^* 𝟙`.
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

variable {Mt Ut Lt Ht Xo : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
  [Fintype Lt] [DecidableEq Lt] [Fintype Ht] [DecidableEq Ht] [Fintype Xo] [DecidableEq Xo]

/-- **The insertion of `v`** beside `M ⊗ U ⊗ H`: `z ↦ v ⊗ z`. -/
def padVec (v : Xo → ℂ) : Matrix (Xo × ((Mt × Ut) × Ht)) ((Mt × Ut) × Ht) ℂ :=
  Matrix.of fun p z => v p.1 * if p.2 = z then 1 else 0

theorem sum_three_rev {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem padA4_padVec_apply (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (v : Xo → ℂ) (a' : Mt) (l' : Lt) (u' : Ut) (h' : Ht)
    (a'' : Mt) (u'' : Ut) (h'' : Ht) :
    (padA4 (Ut := Ut) (Ht := Ht) φ * padVec (Mt := Mt) (Ut := Ut) (Ht := Ht) v) (((a', l'), u'), h') ((a'', u''), h'') =
      (∑ ξ, φ (a', l') (ξ, a'') * v ξ) * (if u' = u'' then 1 else 0) * (if h' = h'' then 1 else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [padVec, padA4, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    id_eq, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
    Prod.mk.injEq]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem onLH_padA3_apply (B : Matrix (Lt × Ht) (Lt × Ht) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (a : Mt) (x : Ut)
    (l : Lt) (h : Ht) (a' : Mt) (l' : Lt) (u' : Ut) (h' : Ht) :
    (onLH (Mt := Mt) (Ut := Ut) B * padA3 (Mt := Mt) (Ht := Ht) Y) (a, (x, (l, h))) (((a', l'), u'), h') =
      (if a = a' then 1 else 0) * ∑ l₁, B (l, h) (l₁, h') * Y (x, l₁) (l', u') := by
  simp only [padA3, onLH, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.mk.injEq, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

theorem onLH_padA3_padA4_padVec_apply (B : Matrix (Lt × Ht) (Lt × Ht) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (v : Xo → ℂ) (a : Mt) (x : Ut) (l : Lt) (h : Ht) (a' : Mt) (x₀ : Ut)
    (h' : Ht) :
    (onLH (Mt := Mt) (Ut := Ut) B * padA3 (Mt := Mt) (Ht := Ht) Y *
        (padA4 (Ut := Ut) (Ht := Ht) φ * padVec (Mt := Mt) (Ut := Ut) (Ht := Ht) v))
        (a, (x, (l, h))) ((a', x₀), h') =
      ∑ l₁, ∑ l', B (l, h) (l₁, h') * Y (x, l₁) (l', x₀) * ∑ ξ, φ (a, l') (ξ, a') * v ξ := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [onLH_padA3_apply, padA4_padVec_apply]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [sum_three_rev]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  rw [Finset.sum_comm]

/-- **The trace of the padding of a map, at `v`**: `∑_{a, h} ((1 ⊗ 1 ⊗ ψ)^* padding (v ⊗ ·))` is `m m' Y (· ⊗ w)`, when
`ψ^* ψ` has the partial trace `m'` over `H` and `φ (v ⊗ ·)` the partial trace `m w` over `M`. -/
theorem trace_padding_lift (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (v : Xo → ℂ) (m m' : ℂ) (w : Lt → ℂ) (hH : ptrR (ψᴴ * ψ) = m' • 1)
    (hM : ∀ l, ∑ a, ∑ ξ, φ (a, l) (ξ, a) * v ξ = m * w l) (x : Ut) (l : Lt) (x₀ : Ut) :
    ∑ a, ∑ h, ((padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * (padA2 (Mt := Mt) (Ut := Ut) ψ * padA3 (Mt := Mt) (Ht := Ht) Y * padA4 (Ut := Ut) (Ht := Ht) φ) *
        padVec (Mt := Mt) (Ut := Ut) (Ht := Ht) v) (a, (x, (l, h))) ((a, x₀), h) =
      (m * m') * ∑ l', Y (x, l) (l', x₀) * w l' := by
  have e : (padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * (padA2 (Mt := Mt) (Ut := Ut) ψ * padA3 (Mt := Mt) (Ht := Ht) Y * padA4 (Ut := Ut) (Ht := Ht) φ) *
      padVec (Mt := Mt) (Ut := Ut) (Ht := Ht) v =
      onLH (Mt := Mt) (Ut := Ut) (ψᴴ * ψ) * padA3 (Mt := Mt) (Ht := Ht) Y *
        (padA4 (Ut := Ut) (Ht := Ht) φ * padVec (Mt := Mt) (Ut := Ut) (Ht := Ht) v) := by
    rw [← padA2_adjoint_mul]
    simp only [Matrix.mul_assoc]
  have eH : ∀ l₁, ∑ h, (ψᴴ * ψ) (l, h) (l₁, h) = m' * if l = l₁ then 1 else 0 := fun l₁ => by
    have := congrFun (congrFun hH l) l₁
    simpa [ptrR, Matrix.one_apply] using this
  rw [e]
  simp only [onLH_padA3_padA4_padVec_apply]
  rw [sum_perm4_legs]
  calc ∑ l₁, ∑ l', ∑ h, ∑ a, (ψᴴ * ψ) (l, h) (l₁, h) * Y (x, l₁) (l', x₀) * ∑ ξ, φ (a, l') (ξ, a) * v ξ
      = ∑ l₁, ∑ l', (∑ h, (ψᴴ * ψ) (l, h) (l₁, h)) * Y (x, l₁) (l', x₀) * ∑ a, ∑ ξ, φ (a, l') (ξ, a) * v ξ := by
        refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ l₁, ∑ l', (m' * if l = l₁ then 1 else 0) * Y (x, l₁) (l', x₀) * (m * w l') := by
        simp only [eH, hM]
    _ = _ := by
        rw [Finset.sum_eq_single l (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]) (by simp)]
        simp only [ite_true, mul_one, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-- `(1 ⊗ 1 ⊗ ψ)^*` on a map of the form `E ⊗ v`: `∑_{h₂} K((l, h), h₂) E(((a, x), h₂), z)` with
`K((l, h), h₂) = ∑_ξ ψ((h₂, ξ), (l, h))^* v(ξ)`. -/
theorem padA2_adjoint_vec_apply (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (E : Matrix ((Mt × Ut) × Ht) ((Mt × Ut) × Ht) ℂ)
    (v : Xo → ℂ) (a : Mt) (x : Ut) (l : Lt) (h : Ht) (z : (Mt × Ut) × Ht) :
    ((padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * Matrix.of fun (p : ((Mt × Ut) × Ht) × Xo) (z : (Mt × Ut) × Ht) =>
        E p.1 z * v p.2) (a, (x, (l, h))) z =
      ∑ h₂, (∑ ξ, star (ψ (h₂, ξ) (l, h)) * v ξ) * E ((a, x), h₂) z := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [padA2, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.trans_apply, Equiv.prodAssoc_apply, id_eq, star_mul', apply_ite star, star_one,
    star_zero, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun ξ _ => by ring

/-- `∑_a ((1 ⊗ u) A)((a, l), a) = ∑_g u(l, g) ∑_a A((a, g), a)`. -/
theorem trace_one_kron_mul {Gt : Type} [Fintype Gt] [DecidableEq Gt] (u : Matrix Lt Gt ℂ) (A : Matrix (Mt × Gt) Mt ℂ)
    (l : Lt) :
    ∑ a, (((1 : Matrix Mt Mt ℂ) ⊗ₖ u) * A) (a, l) a = ∑ g, u l g * ∑ a, A (a, g) a := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq']
  rw [Finset.sum_comm]

/-- The partial trace over `M` of `(A ⊗ 1)(1 ⊗ B)(P ⊗ 1 ⊗ Q)` on `(M ⊗ U) ⊗ H`. -/
theorem trace_kron_pair (A : Matrix (Mt × Ut) (Mt × Ut) ℂ) (B : Matrix (Ut × Ht) (Ut × Ht) ℂ) (Pm : Matrix Mt Mt ℂ)
    (Qh : Matrix Ht Ht ℂ) (x : Ut) (h : Ht) (x₀ : Ut) (h' : Ht) :
    ∑ a, ((A ⊗ₖ (1 : Matrix Ht Ht ℂ)) *
        (((1 : Matrix Mt Mt ℂ) ⊗ₖ B).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) *
        ((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ Qh)) ((a, x), h) ((a, x₀), h') =
      ∑ x₁, ptrL (A * (Pm ⊗ₖ (1 : Matrix Ut Ut ℂ))) x x₁ * (B * ((1 : Matrix Ut Ut ℂ) ⊗ₖ Qh)) (x₁, h) (x₀, h') := by
  simp only [ptrL, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  rw [sum_perm4_legs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `(A (u ⊗ 1) ι)(i, x₀) = ∑_l A(i, (l, x₀)) (u 𝟙)(l)`, `ι` the insertion of `𝟙` in front. -/
theorem mul_kron_one_ins_apply {Gt : Type} [Fintype Gt] [DecidableEq Gt] {I : Type} (A : Matrix I (Lt × Ut) ℂ)
    (u : Matrix Lt Gt ℂ) (i : I) (x₀ : Ut) :
    (A * (u ⊗ₖ (1 : Matrix Ut Ut ℂ)) *
        (Matrix.of fun (p : Gt × Ut) (y : Ut) => if p.2 = y then (1 : ℂ) else 0)) i x₀ =
      ∑ l', A i (l', x₀) * (u *ᵥ fun _ => (1 : ℂ)) l' := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [Finset.sum_eq_single x₀]
  · congr 1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.mulVec, dotProduct]
  · intro y _ hy
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [Matrix.one_apply, hy]
  · simp

end Generic

section Lifts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- The left action of the list algebra on itself is a left action. -/
theorem isLeftActionOf_listLeft' : IsLeftActionOf sort (listLeft (shoreFamily M) sort) := by
  refine ⟨listMap_expand _ ?_ ?_, listLeft_mul (shoreFamily M) sort, listLeft_unit (shoreFamily M) sort⟩
  · intro η η'
    ext p r
    simp only [listLeft, Evaluation.Odd.Structure.leftMulM, Matrix.of_apply, Matrix.add_apply, Pi.add_apply,
      mul_add, Finset.sum_add_distrib, add_mul]
  · intro c η
    ext p r
    simp only [listLeft, Evaluation.Odd.Structure.leftMulM, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- `φ` lands in the leg `M`. -/
theorem phi_legM (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.Λ.φ = Y.Λ.φ := by
  have hφφ : Y.Λ.φ * Y.Λ.φᴴ * Y.Λ.φ = Y.Λ.φ := by
    refine fixed_of_partialIsometry Y.Λ.φ ?_
    rw [Y.Λ.φ_source, ← mul_kronecker_mul, Matrix.one_mul, hP]
  conv_lhs => rw [← hφφ]
  rw [show (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (Y.Λ.φ * Y.Λ.φᴴ * Y.Λ.φ) =
      ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (Y.Λ.φ * Y.Λ.φᴴ)) * Y.Λ.φ by
      simp only [Matrix.mul_assoc],
    Y.Λ.φ_range, ← Matrix.mul_assoc, ← mul_kronecker_mul, hP, Matrix.one_mul, ← Y.Λ.φ_range, hφφ]

/-- **The partial trace over `M` of `φ (v ⊗ ·)`** for the lift `u` of `v`: `∑_a φ((a, l), (v, a)) = m (u 𝟙)(l)`. -/
theorem lifted_phi_trace (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (v : Xo → ℂ) (u : Matrix Y.Λ.L G ℂ) (hu : IsLiftedVector Y v u) (l : Y.Λ.L) :
    ∑ a : Gm, ∑ ξ, Y.Λ.φ (a, l) (ξ, a) * v ξ = legSize M * (u *ᵥ fun _ => (1 : ℂ)) l := by
  obtain ⟨hP, -, hMtr, -, -⟩ := isPlace_legs hpc
  have h1 : Y.Λ.φ * (Matrix.of fun (p : Xo × Gm) (m : Gm) => v p.1 * if p.2 = m then (1 : ℂ) else 0) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ u) * ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix G G ℂ)) *
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
          (listLeft (shoreFamily M) sort) *
        (Matrix.of fun (p : Gm × G) (m : Gm) => if p.1 = m then (1 : ℂ) else 0)) := by
    have hins : (Matrix.of fun (p : Gm × G) (m : Gm) => if p.1 = m then (1 : ℂ) else 0) * legMs (q := q) sort pc =
        (legMs (q := q) sort pc ⊗ₖ (1 : Matrix G G ℂ)) *
          (Matrix.of fun (p : Gm × G) (m : Gm) => if p.1 = m then (1 : ℂ) else 0) := by
      ext ⟨m, g⟩ m'
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single m (fun j _ hj => by simp [Ne.symm hj]) (by simp),
        Finset.sum_eq_single (m', g) (fun j _ hj => by
          obtain ⟨j₁, j₂⟩ := j
          by_cases h1 : j₁ = m'
          · have h2 : g ≠ j₂ := fun e => hj (by rw [h1, e])
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h2]
          · simp [h1]) (by simp)]
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
    have hcomm : (legMs (q := q) sort pc ⊗ₖ (1 : Matrix G G ℂ)) *
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
          (listLeft (shoreFamily M) sort) =
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
          (listLeft (shoreFamily M) sort) * (legMs (q := q) sort pc ⊗ₖ (1 : Matrix G G ℂ)) :=
      balanceWith_commute_left fun η => adjLeft_adjRight_comm (shoreFamily M) sort _ pc η
    rw [hu.2.1, Matrix.mul_assoc _ _ (legMs (q := q) sort pc), hins, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (balanceWith _ _ _), ← hcomm]
    simp only [Matrix.mul_assoc]
  have hent : ∀ a : Gm, ∑ ξ, Y.Λ.φ (a, l) (ξ, a) * v ξ =
      (Y.Λ.φ * (Matrix.of fun (p : Xo × Gm) (m : Gm) => v p.1 * if p.2 = m then (1 : ℂ) else 0)) (a, l) a :=
    fun a => by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hX : ∀ g : G, ∑ a : Gm, ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix G G ℂ)) *
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
        (listLeft (shoreFamily M) sort) *
      (Matrix.of fun (p : Gm × G) (m : Gm) => if p.1 = m then (1 : ℂ) else 0)) (a, g) a = legSize M := fun g => by
    have htr := ptrL_balance sort (legMs (q := q) sort pc) _ isLeftActionOf_listLeft' (legSize M) hMtr
    have e := congrFun (congrFun htr g)
    simp only [ptrL, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero] at e
    calc _ = ∑ a : Gm, ∑ g', ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix G G ℂ)) *
            balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
              (listLeft (shoreFamily M) sort)) (a, g) (a, g') := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun g' _ => ?_
          simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = ∑ g', (if g = g' then legSize M else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun g' _ => e g'
      _ = legSize M := by simp
  simp only [hent, h1]
  calc _ = ∑ g, u l g * ∑ a : Gm, ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix G G ℂ)) *
          balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
            (listLeft (shoreFamily M) sort) *
          (Matrix.of fun (p : Gm × G) (m : Gm) => if p.1 = m then (1 : ℂ) else 0)) (a, g) a := by
        exact trace_one_kron_mul u _ l
    _ = legSize M * (u *ᵥ fun _ => (1 : ℂ)) l := by
        simp only [hX, Matrix.mulVec, dotProduct, mul_one, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **The passage `D_T` at `v`**: if `c_{X, T⁺} (v ⊗ s) = E s ⊗ v`, then `D_T (v ⊗ ·) = C^* E C ⊗ v`. -/
theorem liftStringPass_padVec (T : List Bool) (v : Xo → ℂ)
    (htr : ∀ s, cX T *ᵥ (fun p => v p.1 * s p.2) =
      fun r => (returning (shoreKindCharts M) sort pc (padded T) *ᵥ s) r.1 * v r.2) :
    liftStringPass (M := M) (sort := sort) cX T *
        padVec (Mt := Gm) (Ut := G × strType q T) (Ht := Gh) v =
      Matrix.of fun p z => ((padConc (shoreKindCharts M) sort T)ᴴ * returning (shoreKindCharts M) sort pc (padded T) *
        padConc (shoreKindCharts M) sort T) p.1 z * v p.2 := by
  ext ⟨z, ξ⟩ z'
  obtain ⟨y, hy⟩ : ∃ y : (Gm × (G × strType q T)) × Gh → ℂ, y = fun w => if w = z' then 1 else 0 := ⟨_, rfl⟩
  have e1 : (liftStringPass (M := M) (sort := sort) cX T * padVec (Mt := Gm) (Ut := G × strType q T) (Ht := Gh) v)
      (z, ξ) z' = (liftStringPass (M := M) (sort := sort) cX T *ᵥ fun p => v p.1 * y p.2) (z, ξ) := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, padVec, Matrix.of_apply, hy]
  have e2 : ((padConc (shoreKindCharts M) sort T)ᴴ * returning (shoreKindCharts M) sort pc (padded T) *
      padConc (shoreKindCharts M) sort T) z z' = ((padConc (shoreKindCharts M) sort T)ᴴ *ᵥ
        (returning (shoreKindCharts M) sort pc (padded T) *ᵥ (padConc (shoreKindCharts M) sort T *ᵥ y))) z := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hy]
    simp [Matrix.mulVec, dotProduct]
    exact (Fintype.sum_ite_eq' z' _).symm
  rw [e1, Matrix.of_apply, e2]
  unfold liftStringPass
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, Matrix.one_mulVec, htr,
    kron_mulVec_prodVec, Matrix.one_mulVec]

/-- **The partial trace over `M` of `C^* E C`**: `∑_a (C^* E C)((a, x, h), (a, x₀, h')) = m (bal(r_T, l_H)(1 ⊗ H))`. -/
theorem padConc_cut_trace (hpc : IsPlace M sort pc) (T : List Bool) (x : G × strType q T) (h : Gh)
    (x₀ : G × strType q T) (h' : Gh) :
    ∑ a : Gm, ((padConc (shoreKindCharts M) sort T)ᴴ * returning (shoreKindCharts M) sort pc (padded T) *
        padConc (shoreKindCharts M) sort T) ((a, x), h) ((a, x₀), h') =
      legSize M * (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
        (adjLeft (Y := strType q [false]) (shoreFamily M) sort) *
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc)) (x, h) (x₀, h') := by
  obtain ⟨hP, -, hMtr, -, -⟩ := isPlace_legs hpc
  rw [Matrix.mul_assoc, returning_padConc (shoreKindCharts M) sort pc T, ← Matrix.mul_assoc,
    padConc_gram_succ (shoreKindCharts M) sort T, trace_kron_pair]
  have hc : balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
      (adjLeft (Y := strType q T) (shoreFamily M) sort) *
        (legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      (legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
          (adjLeft (Y := strType q T) (shoreFamily M) sort) :=
    (balanceWith_commute_left fun η => adjLeft_adjRight_comm (shoreFamily M) sort _ pc η).symm
  rw [hc, ptrL_balance sort _ _ (isLeftActionOf_adjLeft (sort := sort)) (legSize M) hMtr]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [Matrix.one_apply, Ne.symm hb])
    (fun hn => (hn (Finset.mem_univ x)).elim)]
  simp [Matrix.one_apply]
  exact Or.inl rfl

/-- `ψ^*` on `h ⊗ v`, for the lift `u` of `v`: `ψ^* (1 ⊗ v) = (u ⊗ 1) bal(r, l_H)(1 ⊗ H)(𝟙 ⊗ ·)`. -/
theorem psi_adjoint_vec (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (v : Xo → ℂ) (u : Matrix Y.Λ.L G ℂ) (hu : IsLiftedVector Y v u) :
    Y.Λ.ψᴴ * (Matrix.of fun (p : Gh × Xo) (h : Gh) => (if p.1 = h then (1 : ℂ) else 0) * v p.2) =
      (u ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (balanceWith sort (listRight (shoreFamily M) sort)
        (adjLeft (Y := strType q [false]) (shoreFamily M) sort) *
        ((1 : Matrix G G ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc) *
        (Matrix.of fun (p : G × Gh) (h : Gh) => if p.2 = h then (1 : ℂ) else 0)) := by
  have hcH : ∀ η, legHs (shoreKindCharts M) sort pc * adjLeft (Y := strType q [false]) (shoreFamily M) sort η =
      adjLeft (Y := strType q [false]) (shoreFamily M) sort η * legHs (shoreKindCharts M) sort pc :=
    fun η => (adjLeft_adjRight_comm (shoreFamily M) sort _ η pc).symm
  have hBu := balanceWith_intertwine_left (listRight (shoreFamily M) sort) Y.Λ.bim.r
    (adjLeft (Y := strType q [false]) (shoreFamily M) sort) u (fun g => (hu.1 _).2)
  have hPB := balanceWith_commute_right (sort := sort) (rX := listRight (shoreFamily M) sort) hcH
  have hidem := balanceWith_idem (isRightActionOf_listRight (F := shoreFamily M) (sort := sort))
    (isLeftActionOf_adjLeft (Y := strType q [false]) (F := shoreFamily M) (sort := sort))
  have hku : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc) * (u ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (u ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix G G ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨-, hQ, -, -, -⟩ := isPlace_legs hpc
  have hψψ : Y.Λ.ψᴴ * Y.Λ.ψ * Y.Λ.ψᴴ = Y.Λ.ψᴴ := by
    have h := fixed_of_partialIsometry Y.Λ.ψᴴ (by
      rw [conjTranspose_conjTranspose, Y.Λ.ψ_range, ← mul_kronecker_mul, Matrix.one_mul, hQ])
    rwa [conjTranspose_conjTranspose] at h
  have hψH : Y.Λ.ψᴴ * (legHs (shoreKindCharts M) sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) = Y.Λ.ψᴴ := by
    rw [← Y.Λ.ψ_range, ← Matrix.mul_assoc, hψψ]
  have hιH : (legHs (shoreKindCharts M) sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      (Matrix.of fun (p : Gh × Xo) (h : Gh) => (if p.1 = h then (1 : ℂ) else 0) * v p.2) =
      (Matrix.of fun (p : Gh × Xo) (h : Gh) => (if p.1 = h then (1 : ℂ) else 0) * v p.2) *
        legHs (shoreKindCharts M) sort pc := by
    ext ⟨h₁, ξ⟩ h
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    ring
  rw [← hψH, Matrix.mul_assoc, hιH, ← hu.2.2]
  simp only [← Matrix.mul_assoc]
  have hidem' : ∀ {Z : Type} (W : Matrix (G × Gh) Z ℂ), balanceWith sort (listRight (shoreFamily M) sort)
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort) * (balanceWith sort (listRight (shoreFamily M) sort)
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort) * W) = balanceWith sort (listRight (shoreFamily M) sort)
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort) * W := fun W => by rw [← Matrix.mul_assoc, hidem]
  rw [Y.Λ.ψ_source, Matrix.mul_assoc _ _ (u ⊗ₖ _), hku, ← Matrix.mul_assoc, ← hBu,
    Matrix.mul_assoc _ ((1 : Matrix G G ℂ) ⊗ₖ _), hPB]
  simp only [Matrix.mul_assoc, hidem']

variable (M sort pc) in
/-- **The unit of `𝒩` beside `H`, cut by the leg**: `h ↦ bal(r, l_H)(1 ⊗ H)(𝟙 ⊗ h)`. -/
def legUnitColumn : Matrix (G × Gh) Gh ℂ :=
  balanceWith sort (listRight (shoreFamily M) sort) (adjLeft (Y := strType q [false]) (shoreFamily M) sort) *
    ((1 : Matrix G G ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc) *
    (Matrix.of fun (p : G × Gh) (h : Gh) => if p.2 = h then (1 : ℂ) else 0)

/-- `legUnitColumn` carries the left action on `H` to that on `𝒩`. -/
theorem legUnitColumn_adjLeft (hpc : IsPlace M sort pc) (η : G → ℂ) :
    legUnitColumn M sort pc * (adjLeft (Y := strType q [false]) (shoreFamily M) sort η *
      legHs (shoreKindCharts M) sort pc) =
      (listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * legUnitColumn M sort pc := by
  obtain ⟨-, hQ, -, -, -⟩ := isPlace_legs hpc
  set Ph := legHs (shoreKindCharts M) sort pc with hPh
  set lH := adjLeft (Y := strType q [false]) (shoreFamily M) sort with hlH
  set Bal := balanceWith sort (listRight (shoreFamily M) sort) lH with hBal
  set ι := (Matrix.of fun (p : G × Gh) (h : Gh) => if p.2 = h then (1 : ℂ) else 0) with hι
  have hιA : ∀ A : Matrix Gh Gh ℂ, ι * A = ((1 : Matrix G G ℂ) ⊗ₖ A) * ι := fun A => by
    ext ⟨g, h⟩ h'
    simp only [hι, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hrl : (listRight (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ι =
      (listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ι := by
    ext ⟨g, h⟩ h'
    simp only [hι, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, ← Finset.sum_mul]
    by_cases hh : h = h'
    · simp only [hh, ite_true]
      exact (listRight_rowSum sort η g).trans (listLeft_rowSum sort η g).symm
    · simp only [hh, ite_false, Finset.sum_const_zero]
  have hcomm : Ph * lH η = lH η * Ph := (adjLeft_adjRight_comm (shoreFamily M) sort _ η pc).symm
  have hPl : (1 : Matrix G G ℂ) ⊗ₖ Ph * ((1 : Matrix G G ℂ) ⊗ₖ (lH η * Ph)) =
      ((1 : Matrix G G ℂ) ⊗ₖ lH η) * ((1 : Matrix G G ℂ) ⊗ₖ Ph) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.one_mul]
    rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hQ]
  have hbal : Bal * ((1 : Matrix G G ℂ) ⊗ₖ lH η) = Bal * (listRight (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gh Gh ℂ)) :=
    (balanceWith_balance isRightActionOf_listRight isLeftActionOf_adjLeft η).symm
  have hkc : (listRight (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix G G ℂ) ⊗ₖ Ph) =
      ((1 : Matrix G G ℂ) ⊗ₖ Ph) * (listRight (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have hkc' : ((1 : Matrix G G ℂ) ⊗ₖ Ph) * (listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix G G ℂ) ⊗ₖ Ph) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have hBl : (listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * Bal =
      Bal * (listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gh Gh ℂ)) :=
    balanceWith_commute_left fun η' => listLeft_listRight_comm (shoreFamily M) sort η η'
  unfold legUnitColumn
  rw [← hPh, ← hlH, ← hBal, ← hι]
  calc Bal * ((1 : Matrix G G ℂ) ⊗ₖ Ph) * ι * (lH η * Ph)
      = Bal * (((1 : Matrix G G ℂ) ⊗ₖ Ph) * ((1 : Matrix G G ℂ) ⊗ₖ (lH η * Ph))) * ι := by
        rw [Matrix.mul_assoc _ ι, hιA]; simp only [Matrix.mul_assoc]
    _ = Bal * (listRight (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix G G ℂ) ⊗ₖ Ph) * ι := by
        rw [hPl, ← Matrix.mul_assoc, hbal]
    _ = Bal * ((1 : Matrix G G ℂ) ⊗ₖ Ph) * ((listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ι) := by
        rw [Matrix.mul_assoc Bal, hkc, ← hrl]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc Bal, hkc', ← Matrix.mul_assoc, ← hBl]
        simp only [Matrix.mul_assoc]

/-- The partial trace of `legUnitColumn` over `H` is `m'`. -/
theorem legUnitColumn_trace (hpc : IsPlace M sort pc) (g : G) :
    ∑ h : Gh, legUnitColumn M sort pc (g, h) h = legSize M := by
  obtain ⟨-, -, -, hHtr, -⟩ := isPlace_legs hpc
  have htr := ptrR_balance sort (legHs (shoreKindCharts M) sort pc) (adjLeft (Y := strType q [false]) (shoreFamily M) sort)
    (isRightActionOf_listRight (F := shoreFamily M) (sort := sort)) (legSize M) hHtr
  have e := fun g' => congrFun (congrFun htr g) g'
  simp only [ptrR, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at e
  calc ∑ h : Gh, legUnitColumn M sort pc (g, h) h
      = ∑ g', ∑ h : Gh, (balanceWith sort (listRight (shoreFamily M) sort)
          (adjLeft (Y := strType q [false]) (shoreFamily M) sort) *
          ((1 : Matrix G G ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc)) (g, h) (g', h) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        unfold legUnitColumn
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun g' _ => ?_
        simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = ∑ g', (if g = g' then legSize M else 0) := Finset.sum_congr rfl fun g' _ => e g'
    _ = legSize M := by simp

/-- **The column of the unit against the product over `𝒩` of `𝒩 ⊗ T` and `H`**: tracing out `H`,
`legUnitColumn` against `bal(r_T, l_H)(1 ⊗ H)` is `m'` times the insertion `x ↦ bal(x ⊗ 𝟙)`. -/
theorem legUnitColumn_balance (hpc : IsPlace M sort pc) (T : List Bool) (g : G) (x x₀ : G × strType q T) :
    ∑ h' : Gh, ∑ h₂ : Gh, legUnitColumn M sort pc (g, h') h₂ *
        (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
          (adjLeft (Y := strType q [false]) (shoreFamily M) sort) *
          ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc)) (x, h₂) (x₀, h') =
      legSize M * (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
        (listLeft (shoreFamily M) sort) *
        (Matrix.of fun (p : (G × strType q T) × G) (y : G × strType q T) => if p.1 = y then (1 : ℂ) else 0))
        (x, g) x₀ := by
  set c := coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) with hc
  set rT := adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) with hrT
  set lH := adjLeft (Y := strType q [false]) (shoreFamily M) sort with hlH
  set Ph := legHs (shoreKindCharts M) sort pc with hPh
  set K := legUnitColumn M sort pc with hK
  have hB1 : ∀ h₂ h' : Gh, (balanceWith sort rT lH * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Ph))
      (x, h₂) (x₀, h') = ∑ p : G × G, c p * (rT (Pi.single p.1 1) x x₀ * (lH (Pi.single p.2 1) * Ph) h₂ h') := by
    intro h₂ h'
    rw [balanceWith, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.kroneckerMap_apply,
      smul_eq_mul]
  have hB2 : (balanceWith sort rT (listLeft (shoreFamily M) sort) *
      (Matrix.of fun (p : (G × strType q T) × G) (y : G × strType q T) => if p.1 = y then (1 : ℂ) else 0)) (x, g) x₀ =
      ∑ p : G × G, c p * (rT (Pi.single p.1 1) x x₀ * ∑ g₁, listLeft (shoreFamily M) sort (Pi.single p.2 1) g g₁) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [balanceWith, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hKl : ∀ (p : G × G) (h' : Gh), ∑ h₂, K (g, h') h₂ * (lH (Pi.single p.2 1) * Ph) h₂ h' =
      ∑ g₁, listLeft (shoreFamily M) sort (Pi.single p.2 1) g g₁ * K (g₁, h') h' := by
    intro p h'
    have e := congrFun (congrFun (legUnitColumn_adjLeft hpc (Pi.single p.2 1)) (g, h')) h'
    rw [← hK, ← hlH, ← hPh] at e
    rw [Matrix.mul_apply] at e
    rw [e, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hKt : ∀ g₁, ∑ h' : Gh, K (g₁, h') h' = legSize M := fun g₁ => legUnitColumn_trace hpc g₁
  rw [hB2]
  simp only [hB1]
  calc ∑ h' : Gh, ∑ h₂ : Gh, K (g, h') h₂ *
        ∑ p : G × G, c p * (rT (Pi.single p.1 1) x x₀ * (lH (Pi.single p.2 1) * Ph) h₂ h')
      = ∑ p : G × G, c p * (rT (Pi.single p.1 1) x x₀ *
          ∑ h' : Gh, ∑ h₂ : Gh, K (g, h') h₂ * (lH (Pi.single p.2 1) * Ph) h₂ h') := by
        simp only [Finset.mul_sum]
        rw [sum_three_rev]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ p : G × G, c p * (rT (Pi.single p.1 1) x x₀ *
          ∑ g₁, listLeft (shoreFamily M) sort (Pi.single p.2 1) g g₁ * legSize M) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [hKl]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hKt]
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_mul]
        ring

/-- **The trace of `D_T` at `v`, read through the transparency of `v`**: `m m' (1 ⊗ u) bal (· ⊗ 𝟙)`. -/
theorem trace_padding_vec (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (T : List Bool) (v : Xo → ℂ) (u : Matrix Y.Λ.L G ℂ) (hu : IsLiftedVector Y v u)
    (htr : ∀ s, cX T *ᵥ (fun p => v p.1 * s p.2) =
      fun r => (returning (shoreKindCharts M) sort pc (padded T) *ᵥ s) r.1 * v r.2)
    (x : G × strType q T) (l : Y.Λ.L) (x₀ : G × strType q T) :
    ∑ a : Gm, ∑ h : Gh, ((padA2 (Mt := Gm) (Ut := G × strType q T) Y.Λ.ψ)ᴴ *
        (liftStringPass (M := M) (sort := sort) cX T * padVec (Mt := Gm) (Ut := G × strType q T) (Ht := Gh) v))
        (a, (x, (l, h))) ((a, x₀), h) =
      (legSize M * legSize M) * (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ u) *
        (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
          (listLeft (shoreFamily M) sort) *
        (Matrix.of fun (p : (G × strType q T) × G) (y : G × strType q T) => if p.1 = y then (1 : ℂ) else 0)))
        (x, l) x₀ := by
  have hK : ∀ (h h₂ : Gh), ∑ ξ, star (Y.Λ.ψ (h₂, ξ) (l, h)) * v ξ =
      ∑ g, u l g * legUnitColumn M sort pc (g, h) h₂ := by
    intro h h₂
    have e := congrFun (congrFun (psi_adjoint_vec hpc Y v u hu) (l, h)) h₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    rw [Finset.sum_comm] at e
    simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
    rw [e, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, legUnitColumn, ite_mul, zero_mul]
  rw [liftStringPass_padVec T v htr]
  simp only [padA2_adjoint_vec_apply, hK]
  set B := balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
    (adjLeft (Y := strType q [false]) (shoreFamily M) sort) *
    ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc) with hB
  set X := balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
    (listLeft (shoreFamily M) sort) *
    (Matrix.of fun (p : (G × strType q T) × G) (y : G × strType q T) => if p.1 = y then (1 : ℂ) else 0) with hX
  have hR : (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ u) * X) (x, l) x₀ = ∑ g, u l g * X (x, g) x₀ := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [hR]
  calc _ = ∑ h' : Gh, ∑ h₂ : Gh, (∑ g, u l g * legUnitColumn M sort pc (g, h') h₂) * (legSize M * B (x, h₂) (x₀, h')) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        rw [← Finset.mul_sum, padConc_cut_trace hpc]
    _ = legSize M * ∑ g, u l g * (∑ h' : Gh, ∑ h₂ : Gh, legUnitColumn M sort pc (g, h') h₂ * B (x, h₂) (x₀, h')) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [sum_three_rev]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [hB, legUnitColumn_balance hpc, ← hX, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The lift of a vector passes every string that the object passes the vector through** (Lemma 15.43, (L2)):
if `c_{X, T⁺} (v ⊗ s) = E s ⊗ v` for every `s`, the lift `u` of `v` has `R_{X,T} (u ⊗ 1) = 1 ⊗ u`. -/
theorem liftedVectorPasses_of_transparent_succ (hpc : IsPlace M sort pc)
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (T : List Bool) (v : Xo → ℂ) (u : Matrix Y.Λ.L G ℂ)
    (hu : IsLiftedVector Y v u)
    (htr : ∀ s, cX T *ᵥ (fun p => v p.1 * s p.2) =
      fun r => (returning (shoreKindCharts M) sort pc (padded T) *ᵥ s) r.1 * v r.2) :
    LiftedVectorPasses Y u T := by
  obtain ⟨hP, -, -, hHtr, -⟩ := isPlace_legs hpc
  have hm : legSize M * legSize M ≠ 0 := mul_ne_zero (shore_size_ne_zero M) (shore_size_ne_zero M)
  have hH : ptrR (Y.Λ.ψᴴ * Y.Λ.ψ) = legSize M • 1 := by
    rw [Y.Λ.ψ_source]
    exact ptrR_balance sort _ _ Y.Λ.bim.isRightActionOf _ hHtr
  unfold LiftedVectorPasses
  ext ⟨x, l⟩ x₀
  have hA := trace_padding_lift Y.Λ.ψ (Y.R T) Y.Λ.φ v (legSize M) (legSize M) (u *ᵥ fun _ => (1 : ℂ)) hH
    (lifted_phi_trace hpc Y v u hu) x l x₀
  have hB := trace_padding_vec hpc Y T v u hu htr x l x₀
  rw [liftStringPass_eq Y hP T, ← Matrix.mul_assoc, hA] at hB
  rw [mul_kron_one_ins_apply, mul_left_cancel₀ hm hB, Matrix.mul_assoc]

end Lifts

section Statement

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **The lift of a vector passes every string that the object passes the vector through** (Lemma 15.43, (L2)):
at a place, if `c_{X, T⁺} (v ⊗ s) = E s ⊗ v` for every `s`, the lift `u` of `v` has `R_{X,T} (u ⊗ 1) = 1 ⊗ u`. -/
theorem liftedVectorPasses_of_transparent (hpc : IsPlace M sort pc)
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (T : List Bool) (v : Xo → ℂ)
    (u : Matrix Y.Λ.L (CodeFamily.Tup (shoreFamily M) sort) ℂ) (hu : IsLiftedVector Y v u)
    (htr : ∀ s, cX T *ᵥ (fun p => v p.1 * s p.2) =
      fun r => (returning (shoreKindCharts M) sort pc (padded T) *ᵥ s) r.1 * v r.2) :
    LiftedVectorPasses Y u T := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  exact liftedVectorPasses_of_transparent_succ hpc Y T v u hu htr

/-- **Lemma 15.43, (L2), for an object of grade zero**: at a place, for the passages of Lemma 15.39, the lift `u`
of `v = ι^* 𝟙` passes every string, `R_{X,T} (u ⊗ 1) = 1 ⊗ u`. -/
theorem liftedVectorPasses_gradeZero {d : FineCodeData M.X charts.right charts.left}
    {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
    {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
    (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (h39 : FinePasses39 M d sort pc FPc) {X : GradeZeroRange M d sort pc (fun T => FPc (padded T))}
    (Y : Lifted X) (T : List Bool) (u : Matrix Y.Λ.L (CodeFamily.Tup (shoreFamily M) sort) ℂ)
    (hu : IsLiftedVector Y (X.inclᴴ *ᵥ fun _ => 1) u) :
    LiftedVectorPasses Y u T :=
  liftedVectorPasses_of_transparent hpc Y T _ u hu
    (fun s => GradeZeroRange.pass_ones h39 X (GradeZeroRange.keepsAll xfer conj keep X) T s)

end Statement

end SymPlGH.Paper.Section15Steps
