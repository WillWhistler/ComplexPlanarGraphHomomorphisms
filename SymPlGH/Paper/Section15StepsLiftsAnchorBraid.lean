module

public import SymPlGH.Paper.Section15StepsLiftsCrossBraid
public import SymPlGH.Paper.Section15StepsLiftsAnchorProduct
public import SymPlGH.Paper.Section15StepsLiftsCupsPass
public import SymPlGH.Paper.Section15StepsLiftsOnesPass
public import SymPlGH.Paper.Section15StepsLiftsVectorPasses

/-!
# Section 15.11, Lemma 15.49 ((10e)), proof: the anchor rule for the passages of a lift read through a realisation

For the lift `Y^♮` of an object at a place `c'` with a realisation `ρ`, `ν` carrying its lifted unit `u` to `a E 𝗎`
(`E = ν⁻¹ ρ ρ^*`, `𝗎 = 𝗎_{c'}^{⊗ n}`, `a > 0`), the passage of `Y^♮` through a string `T` read through the realisation,
`f = ν⁻¹ ε (1 ⊗ ρ) R_{Y,T} (ρ^* ⊗ 1) ε^*`, commutes with the two actions, and carries the insertion
`g = 𝗎 ⊗_𝒩 g_T` of the realised unit and of the seed of `T` cut by the place `c` of a second lift `X^♮` to
`g_T ⊗_𝒩 E 𝗎`: the two parts exchanged, because the lifted unit `u` passes `T` (Lemma 15.43, (L2)). The lift of `X`
passes `g` and `f g` (by (L1), (L3), (L4) and the realised unit), and `f g ≠ 0` as soon as `u p_c ≠ 0`; so the anchor
rule (L5) gives (15.anchor) for `f`.

* `strConcat_adjoint_adjLeft`: `ε^* l(η) = (l(η) ⊗ 1) ε^*`.
* `realisedPassage_acts`: `f` commutes with the two actions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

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
  {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Yo] [DecidableEq Yo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The adjoint of the concatenation carries the left action**: `ε^* l(η) = (l(η) ⊗ 1) ε^*`. -/
theorem strConcat_adjoint_adjLeft (S S' : List Bool) (θ : G → ℂ) :
    (strConcat (shoreKindCharts M) sort S S')ᴴ * adjLeft (Y := strType q (S ++ S')) (shoreFamily M) sort θ =
      (adjLeft (Y := strType q S) (shoreFamily M) sort θ ⊗ₖ (1 : Matrix (G × strType q S') (G × strType q S') ℂ)) *
        (strConcat (shoreKindCharts M) sort S S')ᴴ := by
  obtain ⟨θ', h1, h2⟩ := adjLeft_star (Y := strType q (S ++ S')) (shoreFamily M) sort θ
  have hS : (adjLeft (Y := strType q S) (shoreFamily M) sort θ)ᴴ = adjLeft (shoreFamily M) sort θ' := by
    rw [adjLeft, adjLeft, conjTranspose_kronecker, conjTranspose_one, h1]
  have e := congrArg conjTranspose (strConcat_adjLeft (K := shoreKindCharts M) (sort := sort) S S' θ')
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at e
  rw [← conjTranspose_conjTranspose (adjLeft (Y := strType q (S ++ S')) (shoreFamily M) sort θ), h2,
    ← conjTranspose_conjTranspose (adjLeft (Y := strType q S) (shoreFamily M) sort θ), hS]
  exact e.symm

/-- **The passage of a lift read through a realisation commutes with the two actions.** -/
theorem realisedPassage_acts (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) {n : ℕ}
    {ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ} {ν : ℝ} (hρ : IsRealisation Y n ρ ν) (T : List Bool) :
    ActsCommute M sort (realPow n ++ T) (T ++ realPow n) (realisedPassage Y ρ ν T) := by
  obtain ⟨-, -, hRl, hRr, -⟩ := Y.isPass T
  intro η
  have hc := realisation_comm hρ η
  have hRl' : Y.R T * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      (adjLeft (Y := strType q T) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T := hRl η
  have hRr' : Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Y.Λ.bim.r η) * Y.R T := hRr η
  have kc : ∀ {A B C' D' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C']
      [DecidableEq C'] [Fintype D'] [DecidableEq D'] (x : Matrix A B ℂ) (y : Matrix C' D' ℂ),
      (x ⊗ₖ (1 : Matrix C' C' ℂ)) * ((1 : Matrix B B ℂ) ⊗ₖ y) = ((1 : Matrix A A ℂ) ⊗ₖ y) * (x ⊗ₖ (1 : Matrix D' D' ℂ)) :=
    fun x y => by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have kk : ∀ {A B C' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C'] [DecidableEq C']
      (x : Matrix A B ℂ) (y : Matrix B C' ℂ),
      (x * y) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ) = (x ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) * (y ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := fun x y => by rw [← mul_kronecker_mul, Matrix.mul_one]
  have kk' : ∀ {A B C' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C'] [DecidableEq C']
      (x : Matrix A B ℂ) (y : Matrix B C' ℂ),
      (1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (x * y) = ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ x) * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ y) := fun x y => by rw [← mul_kronecker_mul, Matrix.mul_one]
  unfold realisedPassage
  constructor
  · rw [Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    calc strConcat (shoreKindCharts M) sort T (realPow n) * (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * Y.R T * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) * (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ * adjLeft (shoreFamily M) sort η
        = strConcat (shoreKindCharts M) sort T (realPow n) * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * Y.R T * ((ρᴴ * adjLeft (shoreFamily M) sort η) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) * (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ := by
          rw [Matrix.mul_assoc _ (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ, strConcat_adjoint_adjLeft, kk]; simp only [Matrix.mul_assoc]
      _ = strConcat (shoreKindCharts M) sort T (realPow n) * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * (Y.R T * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) * (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ := by
          rw [hc.2.1, kk]; simp only [Matrix.mul_assoc]
      _ = strConcat (shoreKindCharts M) sort T (realPow n) * (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * (adjLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ))) * Y.R T *
            (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) * (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ := by
          rw [hRl']; simp only [Matrix.mul_assoc]
      _ = (strConcat (shoreKindCharts M) sort T (realPow n) * (adjLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ))) * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * Y.R T * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) * (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ := by
          rw [← kc]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [strConcat_adjLeft]; simp only [Matrix.mul_assoc]
  · rw [Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    calc strConcat (shoreKindCharts M) sort T (realPow n) * (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * Y.R T * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) * (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ *
          adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n ++ T)) η
        = strConcat (shoreKindCharts M) sort T (realPow n) * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * Y.R T * ((ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
            ((1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ) ⊗ₖ
              adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η)) * (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ := by
          rw [Matrix.mul_assoc _ (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ, strConcat_adjoint_adjRight]; simp only [Matrix.mul_assoc]
      _ = strConcat (shoreKindCharts M) sort T (realPow n) * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * (Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
            adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η)) * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) * (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ := by
          rw [kc]; simp only [Matrix.mul_assoc]
      _ = strConcat (shoreKindCharts M) sort T (realPow n) * (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Y.Λ.bim.r η)) * Y.R T * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) * (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ := by
          rw [hRr']; simp only [Matrix.mul_assoc]
      _ = (strConcat (shoreKindCharts M) sort T (realPow n) * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)) η)) * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) *
            Y.R T * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) * (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ := by
          rw [← kk', (hρ.2.2.1 η).2, kk']; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [strConcat_adjRight]; simp only [Matrix.mul_assoc]

theorem listLeft_mulVec_ones (η : G → ℂ) : listLeft (shoreFamily M) sort η *ᵥ (fun _ => (1 : ℂ)) = η := by
  funext z
  simp only [Matrix.mulVec, dotProduct, mul_one]
  exact listLeft_rowSum sort η z

/-- `((A ⊗ b) ι) c = A c ⊗ b`, `ι` the identification `𝒩 ⊗ ℂ = 𝒩`. -/
theorem kron_col_ins_mulVec {Sa Sb : Type} [Fintype Sa] [Fintype Sb] (A : Matrix Sa G ℂ) (b : Sb → ℂ) (c : G → ℂ) :
    ((A ⊗ₖ (Matrix.of fun x (_ : Unit) => b x)) *
        (Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0)) *ᵥ c =
      fun p => (A *ᵥ c) p.1 * b p.2 := by
  funext ⟨a, x⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique,
    Matrix.kroneckerMap_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem matrix_eq_of_mulVec_single {Sa : Type} (A B : Matrix Sa G ℂ)
    (h : ∀ η : G, A *ᵥ Pi.single η 1 = B *ᵥ Pi.single η 1) : A = B := by
  ext i η
  have e := congrFun (h η) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using e

/-- **The lifted unit carried through `T` beside the seed** (Lemma 15.43, (L2)): if the lifted unit `u` of the lift
passes `T`, then `R_{Y,T} (u ⊗ g_T 𝟙) = bal(g_T ⊗ u 𝟙)` on every list. -/
theorem liftR_unit_seed (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (T : List Bool)
    (u : Matrix Y.Λ.L G ℂ) (hul : ∀ η, u * listLeft (shoreFamily M) sort η = Y.Λ.bim.l η * u)
    (hvec : LiftedVectorPasses Y u T) (gT : Matrix (G × strType q T) G ℂ)
    (hgl : ∀ η, gT * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * gT) :
    Y.R T * ((u ⊗ₖ (Matrix.of fun x (_ : Unit) => (gT *ᵥ fun _ => (1 : ℂ)) x)) *
        (Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0)) =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l *
        ((gT ⊗ₖ (Matrix.of fun x (_ : Unit) => (u *ᵥ fun _ => (1 : ℂ)) x)) *
          (Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0)) := by
  obtain ⟨-, -, hRl, -, -⟩ := Y.isPass T
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : G × strType q T → ℂ, x₀ = gT *ᵥ fun _ => (1 : ℂ) := ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Y.Λ.L → ℂ, a₀ = u *ᵥ fun _ => (1 : ℂ) := ⟨_, rfl⟩
  rw [← hx₀, ← ha₀]
  set Bal := balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l with hBal
  -- the passage at `u 𝟙 ⊗ x₀`
  have hv : Y.R T *ᵥ (fun p : Y.Λ.L × (G × strType q T) => a₀ p.1 * x₀ p.2) = Bal *ᵥ fun p => x₀ p.1 * a₀ p.2 := by
    have e := congrArg (fun A => A *ᵥ x₀) hvec
    simp only at e
    have e1 : (Matrix.of fun (p : G × (G × strType q T)) (x : G × strType q T) => if p.2 = x then (1 : ℂ) else 0) *ᵥ x₀ =
        fun p => x₀ p.2 := by
      funext p; simp [Matrix.mulVec, dotProduct]
    have e2 : (Matrix.of fun (p : (G × strType q T) × G) (x : G × strType q T) => if p.1 = x then (1 : ℂ) else 0) *ᵥ x₀ =
        fun p => x₀ p.1 := by
      funext p; simp [Matrix.mulVec, dotProduct]
    have hBu : ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ u) *
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) (listLeft (shoreFamily M) sort) =
        Bal * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ u) :=
      balanceWith_intertwine_right _ _ _ u fun g => hul _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1, kron_one_mulVec_snd, ← ha₀, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, e2, Matrix.mulVec_mulVec, hBu, ← Matrix.mulVec_mulVec, one_kron_mulVec_fst, ← ha₀] at e
    exact e
  refine matrix_eq_of_mulVec_single _ _ fun η => ?_
  set e := (Pi.single η 1 : G → ℂ) with he
  have hue : u *ᵥ e = Y.Λ.bim.l e *ᵥ a₀ := by
    rw [ha₀, Matrix.mulVec_mulVec, ← hul, ← Matrix.mulVec_mulVec, listLeft_mulVec_ones]
  have hge : gT *ᵥ e = adjLeft (shoreFamily M) sort e *ᵥ x₀ := by
    rw [hx₀, Matrix.mulVec_mulVec, ← hgl, ← Matrix.mulVec_mulVec, listLeft_mulVec_ones]
  have hRl' : Y.R T * (Y.Λ.bim.l e ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      (adjLeft (Y := strType q T) (shoreFamily M) sort e ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T := hRl e
  have hcomm : (adjLeft (Y := strType q T) (shoreFamily M) sort e ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Bal =
      Bal * (adjLeft (Y := strType q T) (shoreFamily M) sort e ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) :=
    balanceWith_commute_left fun η' => adjLeft_adjRight_comm (shoreFamily M) sort _ e η'
  rw [← Matrix.mulVec_mulVec, kron_col_ins_mulVec, hue, ← Matrix.mulVec_mulVec, kron_col_ins_mulVec, hge]
  rw [show (fun p : Y.Λ.L × (G × strType q T) => (Y.Λ.bim.l e *ᵥ a₀) p.1 * x₀ p.2) =
      (Y.Λ.bim.l e ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *ᵥ fun p => a₀ p.1 * x₀ p.2 by
      rw [kron_mulVec_prodVec, Matrix.one_mulVec],
    show (fun p : (G × strType q T) × Y.Λ.L => (adjLeft (shoreFamily M) sort e *ᵥ x₀) p.1 * a₀ p.2) =
      (adjLeft (Y := strType q T) (shoreFamily M) sort e ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *ᵥ fun p => x₀ p.1 * a₀ p.2 by
      rw [kron_mulVec_prodVec, Matrix.one_mulVec],
    Matrix.mulVec_mulVec, hRl', ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]

/-- **The passage read through the realisation exchanges the two parts of `𝗎 ⊗_𝒩 g_T`** (Lemma 15.49, proof): if
`ρ^* 𝗎 = κ u` for the lifted unit `u`, which passes `T`, then `f (𝗎 ⊗_𝒩 g_T) = ν⁻¹ κ (g_T ⊗_𝒩 ρ u)`. -/
theorem realisedPassage_mul_concat (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) {n : ℕ}
    {ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ} {ν : ℝ} (hρ : IsRealisation Y n ρ ν) (T : List Bool)
    (U₀ : Matrix (G × strType q (realPow n)) G ℂ) (u : Matrix Y.Λ.L G ℂ) (κ : ℂ) (hκ : ρᴴ * U₀ = κ • u)
    (hul : ∀ η, u * listLeft (shoreFamily M) sort η = Y.Λ.bim.l η * u) (hvec : LiftedVectorPasses Y u T)
    (gT : Matrix (G × strType q T) G ℂ)
    (hgl : ∀ η, gT * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * gT) :
    realisedPassage Y ρ ν T * concatMaps U₀ gT = ((ν : ℂ)⁻¹ * κ) • concatMaps gT (ρ * u) := by
  have hB2 : (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)))
        (adjLeft (Y := strType q T) (shoreFamily M) sort) =
      balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) *
        (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) :=
    balanceWith_intertwine_left _ _ _ ρᴴ fun g => (realisation_comm hρ _).2.2.2
  have hB1 : ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) *
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
        (adjLeft (Y := strType q (realPow n)) (shoreFamily M) sort) *
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) :=
    balanceWith_intertwine_right _ _ _ ρ fun g => (hρ.2.2.1 _).1
  have hU : (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
      (U₀ ⊗ₖ (Matrix.of fun x (_ : Unit) => (gT *ᵥ fun _ => (1 : ℂ)) x)) =
      κ • (u ⊗ₖ (Matrix.of fun x (_ : Unit) => (gT *ᵥ fun _ => (1 : ℂ)) x)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hκ, Matrix.smul_kronecker]
  have hρu : ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) *
      (gT ⊗ₖ (Matrix.of fun x (_ : Unit) => (u *ᵥ fun _ => (1 : ℂ)) x)) =
      gT ⊗ₖ (Matrix.of fun x (_ : Unit) => ((ρ * u) *ᵥ fun _ => (1 : ℂ)) x) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
    congr 1
    ext x w
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, mul_one, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [concatMaps_eq U₀ gT, concatMaps_eq gT (ρ * u)]
  unfold realisedPassage
  rw [Matrix.smul_mul]
  calc (ν : ℂ)⁻¹ • (strConcat (shoreKindCharts M) sort T (realPow n) *
        (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * Y.R T *
          (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) *
        (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ *
        (strConcat (shoreKindCharts M) sort (realPow n) T *
          ((U₀ ⊗ₖ (Matrix.of fun x (_ : Unit) => (gT *ᵥ fun _ => (1 : ℂ)) x)) *
            Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0)))
      = (ν : ℂ)⁻¹ • (strConcat (shoreKindCharts M) sort T (realPow n) *
          ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) *
          (Y.R T * balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort)) *
          ((ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
            (U₀ ⊗ₖ (Matrix.of fun x (_ : Unit) => (gT *ᵥ fun _ => (1 : ℂ)) x))) *
          Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0) := by
        congr 1
        rw [show strConcat (shoreKindCharts M) sort T (realPow n) *
            (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * Y.R T *
              (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) *
            (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ *
            (strConcat (shoreKindCharts M) sort (realPow n) T *
              ((U₀ ⊗ₖ (Matrix.of fun x (_ : Unit) => (gT *ᵥ fun _ => (1 : ℂ)) x)) *
                Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0)) =
            strConcat (shoreKindCharts M) sort T (realPow n) *
              ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * Y.R T *
              ((ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
                ((strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ *
                  strConcat (shoreKindCharts M) sort (realPow n) T)) *
              ((U₀ ⊗ₖ (Matrix.of fun x (_ : Unit) => (gT *ᵥ fun _ => (1 : ℂ)) x)) *
                Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0) by
            simp only [Matrix.mul_assoc],
          strConcat_adjoint_mul_succ, hB2]
        simp only [Matrix.mul_assoc]
    _ = ((ν : ℂ)⁻¹ * κ) • (strConcat (shoreKindCharts M) sort T (realPow n) *
          ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) *
          (Y.R T * ((u ⊗ₖ (Matrix.of fun x (_ : Unit) => (gT *ᵥ fun _ => (1 : ℂ)) x)) *
            Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0))) := by
        rw [liftR_mul_balance, hU, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        simp only [Matrix.mul_assoc]
    _ = ((ν : ℂ)⁻¹ * κ) • (strConcat (shoreKindCharts M) sort T (realPow n) *
          (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) *
            balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l) *
          ((gT ⊗ₖ (Matrix.of fun x (_ : Unit) => (u *ᵥ fun _ => (1 : ℂ)) x)) *
            Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0)) := by
        rw [liftR_unit_seed Y T u hul hvec gT hgl]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hB1, ← Matrix.mul_assoc (strConcat (shoreKindCharts M) sort T (realPow n)), strConcat_mul_balance']
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ), hρu]
        rfl

/-- **The product of `𝒩` after its coproduct is the identity on a left module**: `∑ c_p l(e_a) l(e_b) = 1`. -/
theorem leftAction_coUnit_sum {Lx : Type} [Fintype Lx] [DecidableEq Lx] {l : (G → ℂ) → Matrix Lx Lx ℂ}
    (hl : IsLeftActionOf sort l) :
    ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
      (l (Pi.single p.1 1) * l (Pi.single p.2 1)) = 1 := by
  simp only [← hl.mul, frameProd_single]
  have e : ∀ p : G × G, l (fun z => (shoreFamily M).frameMul sort z p) =
      ∑ a, (shoreFamily M).frameMul sort a p • l (Pi.single a 1) := fun p => hl.expand _
  simp only [e, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h1 : ∀ a : G, ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
      (shoreFamily M).frameMul sort a p = 1 := fun a => coUnit_prod sort a
  simp only [h1, one_smul]
  have := hl.expand ((shoreFamily M).frameUnit sort)
  rw [hl.unit] at this
  rw [this]
  simp [CodeFamily.frameUnit]

/-- **The product over `𝒩` of the seed of a string and a nonzero vector of a left module is nonzero.** -/
theorem balance_seed_mulVec_ne {Lx : Type} [Fintype Lx] [DecidableEq Lx] {l : (G → ℂ) → Matrix Lx Lx ℂ}
    (hl : IsLeftActionOf sort l) (T : List Bool) (t₀ : strType q T) (hw : Corner.strSeed M T t₀ ≠ 0)
    (b : Lx → ℂ) (hb : b ≠ 0) :
    balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) l *ᵥ
      (fun p : (G × strType q T) × Lx => Corner.strSeed M T p.1.2 * b p.2) ≠ 0 := by
  intro h0
  obtain ⟨a, ha⟩ : ∃ a : G × strType q T → ℂ,
      a = fun z => (shoreFamily M).frameUnit sort z.1 * Corner.strSeed M T z.2 := ⟨_, rfl⟩
  have hv : (fun p : (G × strType q T) × Lx => Corner.strSeed M T p.1.2 * b p.2) = fun p => a p.1 * b p.2 := by
    funext p; simp [ha, CodeFamily.frameUnit]
  rw [hv, balanceWith_mulVec_prod] at h0
  have hr : ∀ e : G, adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) (Pi.single e 1) *ᵥ a =
      fun z => (Pi.single e 1 : G → ℂ) z.1 * Corner.strSeed M T z.2 := by
    intro e
    rw [ha, seedCoarse M sort T]
    funext z
    congr 1
    simp only [CodeFamily.frameProd, CodeFamily.frameUnit, mul_one]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, (shoreFamily M).frame_unit_mul sort, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [hr] at h0
  set Ψ : Matrix Lx ((G × strType q T) × Lx) ℂ :=
    Matrix.of fun x p => if p.1.2 = t₀ then l (Pi.single p.1.1 1) x p.2 else 0 with hΨ
  have hΨv : ∀ (e : G) (B : Lx → ℂ), Ψ *ᵥ (fun q : (G × strType q T) × Lx =>
      (Pi.single e 1 : G → ℂ) q.1.1 * Corner.strSeed M T q.1.2 * B q.2) =
      Corner.strSeed M T t₀ • (l (Pi.single e 1) *ᵥ B) := by
    intro e B
    funext x
    simp only [hΨ, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.single_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, Finset.sum_ite_eq, Finset.mul_sum]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have key := congrArg (fun v => Ψ *ᵥ v) h0
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_zero, hΨv] at key
  have hu1 : (∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
      (l (Pi.single p.1 1) * l (Pi.single p.2 1))) *ᵥ b = b := by
    rw [leftAction_coUnit_sum hl, Matrix.one_mulVec]
  rw [Matrix.sum_mulVec] at hu1
  simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at hu1
  simp only [smul_comm _ (Corner.strSeed M T t₀), ← Finset.smul_sum, hu1] at key
  exact hb ((smul_eq_zero.mp key).resolve_left hw)

/-- **The products of realised units are maps of right modules**, for a central `y`. -/
theorem realUnitPow_listRight (y : G → ℂ) (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y) :
    ∀ (n : ℕ) (η : G → ℂ), realUnitPow M sort y n * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)) η * realUnitPow M sort y n
  | 0, η => nilIns_listRight (K := shoreKindCharts M) (sort := sort) η
  | n + 1, η => by
      change concatMaps (realUnit (shoreKindCharts M) sort y) (realUnitPow M sort y n) * listRight (shoreFamily M) sort η =
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realString ++ realPow n)) η *
          concatMaps (realUnit (shoreKindCharts M) sort y) (realUnitPow M sort y n)
      exact concatMaps_listRight _ _ (realUnit_listRight y hy) (realUnitPow_listLeft y n)
        (realUnitPow_listRight y hy n) η

/-- The product over `𝒩` of two maps out of `𝒩` is linear in the second. -/
theorem concatMaps_smul_right {T₁ T₂ : List Bool} (g₁ : Matrix (G × strType q T₁) G ℂ)
    (g₂ : Matrix (G × strType q T₂) G ℂ) (a : ℂ) : concatMaps g₁ (a • g₂) = a • concatMaps g₁ g₂ := by
  ext x η
  simp only [concatMaps, Matrix.of_apply, Matrix.smul_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The seed of `T` cut by `p_c` beside the realised lifted unit is nonzero**: if `u p_c ≠ 0`, then
`g_T ⊗_𝒩 ρ u ≠ 0`. -/
theorem concatMaps_seed_ne (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) {n : ℕ}
    {ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ} {ν : ℝ} (hρ : IsRealisation Y n ρ ν) (T : List Bool)
    (u : Matrix Y.Λ.L G ℂ) (hul : ∀ η, u * listLeft (shoreFamily M) sort η = Y.Λ.bim.l η * u)
    (hne : u *ᵥ pc ≠ 0) (t₀ : strType q T) (hw : Corner.strSeed M T t₀ ≠ 0) :
    concatMaps (seedIns M sort pc (Corner.strSeed M T)) (ρ * u) ≠ 0 := by
  intro h0
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ.1)
  set gT := seedIns M sort pc (Corner.strSeed M T) with hgT
  have hB1 : ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) *
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
        (adjLeft (Y := strType q (realPow n)) (shoreFamily M) sort) *
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) :=
    balanceWith_intertwine_right _ _ _ ρ fun g => (hρ.2.2.1 _).1
  have hρu : ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) *
      (gT ⊗ₖ (Matrix.of fun x (_ : Unit) => (u *ᵥ fun _ => (1 : ℂ)) x)) =
      gT ⊗ₖ (Matrix.of fun x (_ : Unit) => ((ρ * u) *ᵥ (shoreFamily M).frameUnit sort) x) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
    congr 1
    ext x w
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, mul_one, Finset.mul_sum,
      CodeFamily.frameUnit]
    rw [Finset.sum_comm]
  -- compress by `(1 ⊗ ρ^*) ε^*`
  have hcomp : ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρᴴ) *
      (strConcat (shoreKindCharts M) sort T (realPow n))ᴴ * concatMaps gT (ρ * u) =
      (ν : ℂ) • (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l *
        ((gT ⊗ₖ (Matrix.of fun x (_ : Unit) => (u *ᵥ fun _ => (1 : ℂ)) x)) *
          Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0)) := by
    rw [concatMaps_eq, ← hρu, Matrix.mul_assoc, ← Matrix.mul_assoc _ (strConcat _ _ _ _),
      strConcat_adjoint_mul_succ]
    have hrr : ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρᴴ) *
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) = (ν : ℂ) • 1 := by
      rw [← mul_kronecker_mul, Matrix.one_mul, hρ.2.1, Matrix.kronecker_smul, Matrix.one_kronecker_one]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (balanceWith _ _ _), ← hB1, ← Matrix.mul_assoc, hrr, Matrix.smul_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc, Matrix.smul_mul]
  rw [h0, Matrix.mul_zero] at hcomp
  have hK : balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l *
      ((gT ⊗ₖ (Matrix.of fun x (_ : Unit) => (u *ᵥ fun _ => (1 : ℂ)) x)) *
        Matrix.of fun (p : G × Unit) (η : G) => if p.1 = η then (1 : ℂ) else 0) = 0 :=
    (smul_eq_zero.mp hcomp.symm).resolve_left hν'
  have hv := congrArg (fun A => A *ᵥ (fun _ => (1 : ℂ))) hK
  simp only [Matrix.zero_mulVec] at hv
  rw [← Matrix.mulVec_mulVec, kron_col_ins_mulVec] at hv
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Y.Λ.L → ℂ, a₀ = u *ᵥ fun _ => (1 : ℂ) := ⟨_, rfl⟩
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : G × strType q T → ℂ,
      w₁ = fun z => (shoreFamily M).frameUnit sort z.1 * Corner.strSeed M T z.2 := ⟨_, rfl⟩
  have hx₀ : gT *ᵥ (fun _ => (1 : ℂ)) =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) pc *ᵥ w₁ := by
    rw [hw₁, seedCoarse M sort T]
    funext z
    simp only [hgT, seedIns, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, ← Finset.sum_mul,
      listRight_rowSum]
    congr 1
    simp only [CodeFamily.frameProd, CodeFamily.frameUnit, mul_one]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, (shoreFamily M).frame_unit_mul sort, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hla : Y.Λ.bim.l pc *ᵥ a₀ = u *ᵥ pc := by
    rw [ha₀, Matrix.mulVec_mulVec, ← hul, ← Matrix.mulVec_mulVec, listLeft_mulVec_ones]
  rw [hx₀, ← ha₀] at hv
  rw [show (fun p : (G × strType q T) × Y.Λ.L =>
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) pc *ᵥ w₁) p.1 * a₀ p.2) =
      (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *ᵥ
        fun p => w₁ p.1 * a₀ p.2 by rw [kron_mulVec_prodVec, Matrix.one_mulVec],
    Matrix.mulVec_mulVec, balanceWith_balance (isRightActionOf_adjRight _) Y.Λ.bim.isLeftActionOf,
    ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, Matrix.one_mulVec, hla] at hv
  refine balance_seed_mulVec_ne Y.Λ.bim.isLeftActionOf T t₀ hw (u *ᵥ pc) hne ?_
  rw [← hv]
  congr 1
  funext p
  simp [hw₁, CodeFamily.frameUnit]

/-- **The trace of a nonzero Hermitian idempotent of the list algebra is nonzero**: `∑ p_c ≠ 0`. -/
theorem sum_place_ne (y : G → ℂ) (hy : y ≠ 0) (hidem : (shoreFamily M).frameProd sort y y = y)
    (hherm : (listLeft (shoreFamily M) sort y)ᴴ = listLeft (shoreFamily M) sort y) : ∑ a, y a ≠ 0 := by
  have htr : (listLeft (shoreFamily M) sort y).trace = ∑ a, y a := by
    rw [(isLeftActionOf_listLeft' (M := M) (sort := sort)).expand y, Matrix.trace_sum]
    simp only [Matrix.trace_smul, trace_listLeft_single, smul_eq_mul, mul_one]
  have hsq : listLeft (shoreFamily M) sort y = (listLeft (shoreFamily M) sort y)ᴴ * listLeft (shoreFamily M) sort y := by
    rw [hherm, ← listLeft_mul, hidem]
  have hne : listLeft (shoreFamily M) sort y ≠ 0 := by
    intro h0
    apply hy
    rw [← listLeft_mulVec_ones (M := M) y, h0, Matrix.zero_mulVec]
  rw [← htr, hsq]
  exact fun h => hne (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h)

/-- **The lifted unit is not killed by a place** (Lemma 15.49, proof): for the lift `u` of a nonzero vector `v` at a
place `c'` and a nonzero Hermitian idempotent `y` of the list algebra, `u y ≠ 0`. Otherwise the padding `ψ (u ⊗ 1)`,
which inserts `v` on the leg `H`, would vanish on `l(y) H`, while `Tr(l(y) H) = m ∑ y ≠ 0`. -/
theorem liftedVector_mulVec_place_ne (hpc' : IsPlace M sort pc') (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY)
    (v : Yo → ℂ) (u : Matrix Y.Λ.L G ℂ) (hu : IsLiftedVector Y v u) (ξ : Yo) (hv : v ξ ≠ 0) (y : G → ℂ)
    (hy : y ≠ 0) (hidem : (shoreFamily M).frameProd sort y y = y)
    (hherm : (listLeft (shoreFamily M) sort y)ᴴ = listLeft (shoreFamily M) sort y) : u *ᵥ y ≠ 0 := by
  intro h0
  obtain ⟨-, -, -, hHtr, -⟩ := isPlace_legs hpc'
  set Ph := legHs (shoreKindCharts M) sort pc' with hPh
  set lH := adjLeft (Y := strType q [false]) (shoreFamily M) sort with hlH
  set Bal := balanceWith sort (listRight (shoreFamily M) sort) lH with hBal
  set ι := (Matrix.of fun (p : G × (G × strType q [false])) (h : (G × strType q [false])) => if p.2 = h then (1 : ℂ) else 0) with hι
  -- `u l(y) = 0`
  have hul0 : u * listLeft (shoreFamily M) sort y = 0 := by
    refine matrix_eq_of_mulVec_single _ _ fun η => ?_
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
    have e1 : listLeft (shoreFamily M) sort y *ᵥ Pi.single η 1 =
        listRight (shoreFamily M) sort (Pi.single η 1) *ᵥ y := by
      funext z
      simp only [Matrix.mulVec, dotProduct, listLeft, listRight, Evaluation.Odd.Structure.leftMulM,
        Evaluation.Odd.Structure.rightMulM, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
      done
    rw [e1, Matrix.mulVec_mulVec, (hu.1 _).2, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  -- `ι l(y) = (l(y) ⊗ 1) ι` read through the product over `𝒩`
  have hιA : ι * lH y = ((1 : Matrix G G ℂ) ⊗ₖ lH y) * ι := by
    ext ⟨g, h⟩ h'
    simp only [hι, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hrl : (listRight (shoreFamily M) sort y ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) * ι =
      (listLeft (shoreFamily M) sort y ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) * ι := by
    ext ⟨g, h⟩ h'
    simp only [hι, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, ← Finset.sum_mul]
    by_cases hh : h = h'
    · simp only [hh, ite_true]
      exact (listRight_rowSum sort y g).trans (listLeft_rowSum sort y g).symm
    · simp only [hh, ite_false, Finset.sum_const_zero]
  have hbal : Bal * ((1 : Matrix G G ℂ) ⊗ₖ lH y) = Bal * (listRight (shoreFamily M) sort y ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) :=
    (balanceWith_balance isRightActionOf_listRight isLeftActionOf_adjLeft y).symm
  have hBl : (listLeft (shoreFamily M) sort y ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) * Bal =
      Bal * (listLeft (shoreFamily M) sort y ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) :=
    balanceWith_commute_left fun η' => listLeft_listRight_comm (shoreFamily M) sort y η'
  have hk : (u ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) * (listLeft (shoreFamily M) sort y ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) = 0 := by
    rw [← mul_kronecker_mul, hul0, Matrix.zero_kronecker]
  -- the padding at `l(y)` vanishes
  have hpad := congrArg (fun A => A * lH y) hu.2.2
  rw [Matrix.mul_assoc _ ι, hιA, ← Matrix.mul_assoc, Matrix.mul_assoc _ Bal, hbal, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ ι, hrl, ← Matrix.mul_assoc, Matrix.mul_assoc _ Bal, ← hBl, ← Matrix.mul_assoc,
    Matrix.mul_assoc Y.Λ.ψ, hk, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul] at hpad
  have hX : Ph * lH y = 0 := by
    ext h₁ h
    have e := congrFun (congrFun hpad (h₁, ξ)) h
    rw [Matrix.mul_assoc, Matrix.mul_apply] at e
    simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Matrix.zero_apply] at e
    rw [Matrix.zero_apply]
    exact (mul_eq_zero.mp e.symm).resolve_left hv
  have htr : (lH y * Ph).trace = legSize M * ∑ a, y a := by
    rw [hlH, hPh, (isLeftActionOf_adjLeft (Y := strType q [false]) (F := shoreFamily M) (sort := sort)).expand y,
      Matrix.sum_mul, Matrix.trace_sum]
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hHtr a, mul_comm]
  rw [Matrix.trace_mul_comm, hX, Matrix.trace_zero] at htr
  exact mul_ne_zero (shore_size_ne_zero M) (sum_place_ne y hy hidem hherm) htr.symm

set_option maxHeartbeats 1600000 in
/-- **The anchor rule for the passages of a lift read through a realisation** (Lemma 15.49, proof): for the lift `X^♮`
of an object of grade zero at a place `c` (with (L1), (L3), (L4), (L5), the passage through the empty string and the
seeds of Lemma 15.39), passing the realised units `𝗎_{c'}^{⊗ n}`, and the lift `Y^♮` at `c'` with a realisation
carrying its lifted unit `u` to `a E 𝗎` (`a > 0`), with `u` passing every string, `u p_c ≠ 0` and the passages read
through the realisation realisable, (15.anchor) holds for `f = ν⁻¹ ε (1 ⊗ ρ) R_{Y,T} (ρ^* ⊗ 1) ε^*` and every `T`. -/
theorem anchor_braid_of_L5 {d : FineCodeData M.X charts.right charts.left}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {X : GradeZeroRange M d sort pc FP} (Y₁ : Lifted X)
    (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)
    (hL1 : rule_L1 Y₁) (hL3 : rule_L3 Y₁ FPc) (hL4 : rule_L4 Y₁) (hL5 : rule_L5 Y₁)
    (hR0 : liftPassage_empty_statement Y₁) (hcp : RealisableCentralProjection M sort pc)
    (hseed : ∀ T : List Bool, ((FPc T).seed : G × strType q T → ℂ) = Corner.stringSeedAt M sort pc T)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ)
    (ν : ℝ) (v : Yo → ℂ) (hρ : IsUnitRealisation Y₂ v n ρ ν) (u : Matrix Y₂.Λ.L G ℂ) (hu : IsLiftedVector Y₂ v u)
    (hvec : ∀ T, LiftedVectorPasses Y₂ u T) (hne : u *ᵥ pc ≠ 0)
    (hcen' : ∀ η, (shoreFamily M).frameProd sort pc' η = (shoreFamily M).frameProd sort η pc')
    (hunit : LiftPassesUnchanged Y₁ (realPow n) (realUnitPow M sort pc' n)) (hfr : PassagesRealised Y₂ n ρ ν)
    (T : List Bool) :
    anchorRule Y₁ (realPow n ++ T) (T ++ realPow n) (realisedPassage Y₂ ρ ν T) := by
  obtain ⟨hreal, hu'⟩ := hρ
  obtain ⟨c, hc, hρu⟩ := hu' u hu
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hreal.1)
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  set U₀ := realUnitPow M sort pc' n with hU₀
  set E := (ν : ℂ)⁻¹ • (ρ * ρᴴ) with hE
  have hρE : ρᴴ * E = ρᴴ := by
    rw [hE, Matrix.mul_smul, ← Matrix.mul_assoc, hreal.2.1, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hν', one_smul]
  have hEU : ρᴴ * U₀ = ((ν : ℂ) / c) • u := by
    have k : ρᴴ * (ρ * u) = (c : ℂ) • (ρᴴ * U₀) := by
      rw [hρu, Matrix.mul_smul, ← Matrix.mul_assoc, hρE]
    rw [← Matrix.mul_assoc, hreal.2.1, Matrix.smul_mul, Matrix.one_mul] at k
    rw [show ρᴴ * U₀ = (c : ℂ)⁻¹ • ((c : ℂ) • (ρᴴ * U₀)) by rw [smul_smul, inv_mul_cancel₀ hc', one_smul], ← k,
      smul_smul, div_eq_mul_inv, mul_comm]
  -- the seed of `T`, cut by `p_c`
  set w := Corner.strSeed M T with hw
  set gT := seedIns M sort pc w with hgT
  have hco : ∀ a, adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) (Pi.single a 1) *ᵥ
      (fun z => pc z.1 * w z.2) = fun z => (shoreFamily M).frameProd sort pc (Pi.single a 1) z.1 * w z.2 :=
    fun a => seedCoarse M sort T pc (Pi.single a 1)
  have hgp : LiftPassesUnchanged Y₁ T gT := lift_passes_seed Y₁ FPc hL3 hcp T w (hseed T) hco
  have hgl : ∀ η, gT * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * gT :=
    fun η => seedIns_adjLeft pc w η
  have hgr : ∀ η, gT * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * gT := fun η => seedIns_adjRight pc hcp.1 T η
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, w t₀ ≠ 0 := by
    by_contra hall
    simp only [not_exists, ne_eq, not_not] at hall
    apply (FPc T).seed_ne
    rw [hseed T]
    funext z
    simp [Corner.stringSeedAt, ← hw, hall]
  -- the realised units
  have hU₀l : ∀ η, U₀ * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * U₀ :=
    realUnitPow_listLeft pc' n
  have hU₀r : ∀ η, U₀ * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)) η * U₀ :=
    realUnitPow_listRight pc' hcen' n
  have hEUl : ∀ η, E * U₀ * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * (E * U₀) := by
    intro η
    rw [Matrix.mul_assoc, hU₀l, ← Matrix.mul_assoc, (realisation_comm hreal η).1, Matrix.mul_assoc]
  -- `g = 𝗎 ⊗_𝒩 g_T` and `f g = g_T ⊗_𝒩 E 𝗎`
  set g := concatMaps U₀ gT with hg
  have hgp' : LiftPassesUnchanged Y₁ (realPow n ++ T) g := passes_concat Y₁ hL1 hR0 U₀ gT hU₀l hU₀r hgl hunit hgp
  have hgL : ∀ η, g * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * g :=
    concatMaps_listLeft U₀ gT hU₀l
  have hgR : ∀ η, g * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n ++ T)) η * g :=
    concatMaps_listRight U₀ gT hU₀r hgl hgr
  have hfg := realisedPassage_mul_concat Y₂ hreal T U₀ u ((ν : ℂ) / c) hEU (fun η => (hu.1 η).1) (hvec T) gT hgl
  have hfg' : realisedPassage Y₂ ρ ν T * g = concatMaps gT (E * U₀) := by
    rw [hfg, hρu, concatMaps_smul_right, smul_smul]
    convert one_smul ℂ (concatMaps gT (E * U₀)) using 2
    field_simp
  have hfgp : LiftPassesUnchanged Y₁ (T ++ realPow n) (realisedPassage Y₂ ρ ν T * g) := by
    rw [hfg']
    exact passes_concat Y₁ hL1 hR0 gT (E * U₀) hgl hgr hEUl hgp
      (passes_of_relRule Y₁ (relRule_realisation hL4 hreal) hunit)
  have hfg0 : realisedPassage Y₂ ρ ν T * g ≠ 0 := by
    rw [hfg]
    exact smul_ne_zero (mul_ne_zero (inv_ne_zero hν') (div_ne_zero hν' hc'))
      (concatMaps_seed_ne Y₂ hreal T u (fun η => (hu.1 η).1) hne t₀ ht₀)
  exact (hL5 _ _ _ g (hfr T) (realisedPassage_acts Y₂ hreal T) hgL hgR hfg0 hgp' hfgp).1

/-- **The anchor rule for the passages of a lift read through a realisation** (Lemma 15.49, proof), at two places:
for the lift `X^♮` at `c` and the lift `Y^♮` at `c'` of a nonzero vector `v` (its lifted unit `u`), the lifted unit not
being killed by `p_c` because `p_c` is a nonzero Hermitian idempotent (the seed of a string is nonzero). -/
theorem anchor_braid_places {d : FineCodeData M.X charts.right charts.left}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {X : GradeZeroRange M d sort pc FP} (Y₁ : Lifted X)
    (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)
    (hL1 : rule_L1 Y₁) (hL3 : rule_L3 Y₁ FPc) (hL4 : rule_L4 Y₁) (hL5 : rule_L5 Y₁)
    (hR0 : liftPassage_empty_statement Y₁) (hcp : RealisableCentralProjection M sort pc)
    (hseed : ∀ T : List Bool, ((FPc T).seed : G × strType q T → ℂ) = Corner.stringSeedAt M sort pc T)
    (hpc' : IsPlace M sort pc') (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ) (v : Yo → ℂ) (ξ : Yo) (hv : v ξ ≠ 0)
    (hρ : IsUnitRealisation Y₂ v n ρ ν) (u : Matrix Y₂.Λ.L G ℂ) (hu : IsLiftedVector Y₂ v u)
    (hvec : ∀ T, LiftedVectorPasses Y₂ u T)
    (hcen' : ∀ η, (shoreFamily M).frameProd sort pc' η = (shoreFamily M).frameProd sort η pc')
    (hunit : LiftPassesUnchanged Y₁ (realPow n) (realUnitPow M sort pc' n)) (hfr : PassagesRealised Y₂ n ρ ν)
    (T : List Bool) :
    anchorRule Y₁ (realPow n ++ T) (T ++ realPow n) (realisedPassage Y₂ ρ ν T) := by
  have hpc0 : pc ≠ 0 := by
    intro h0
    apply (FPc []).seed_ne
    rw [hseed []]
    funext z
    simp [Corner.stringSeedAt, h0]
  refine anchor_braid_of_L5 Y₁ FPc hL1 hL3 hL4 hL5 hR0 hcp hseed Y₂ n ρ ν v hρ u hu hvec ?_ hcen' hunit hfr T
  exact liftedVector_mulVec_place_ne hpc' Y₂ v u hu ξ hv pc hpc0 hcp.2.1 hcp.2.2.1

/-- The anchor rule is closed under composition. -/
theorem anchorRule_comp (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) {T T' T'' : List Bool}
    {f : Matrix (G × strType q T') (G × strType q T) ℂ} {h : Matrix (G × strType q T'') (G × strType q T') ℂ}
    (hf : anchorRule Y T T' f) (hh : anchorRule Y T' T'' h) : anchorRule Y T T'' (h * f) := by
  unfold anchorRule at hf hh ⊢
  rw [show (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (h * f) = ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ h) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ f) by
      rw [← mul_kronecker_mul, Matrix.one_mul],
    show (h * f) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ) = (h ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (f ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) by
      rw [← mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, hh, Matrix.mul_assoc, hf, Matrix.mul_assoc]

/-- The anchor rule is closed under scalar multiples. -/
theorem anchorRule_smul (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) {T T' : List Bool}
    {f : Matrix (G × strType q T') (G × strType q T) ℂ} (hf : anchorRule Y T T' f) (a : ℂ) :
    anchorRule Y T T' (a • f) := by
  unfold anchorRule at hf ⊢
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, hf]

/-- The anchor rule holds for the identity. -/
theorem anchorRule_one (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (T : List Bool) :
    anchorRule Y T T (1 : Matrix (G × strType q T) (G × strType q T) ℂ) := by
  unfold anchorRule
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

/-- **The anchor rule for a lift compressed by a lifted map** (Lemma 15.49, proof, for the range of a projection on a
string): if `ι^♮ : Y^♮ → W^♮` carries the passages of `Y` to those of `W` and `ρ_Y = ρ_W ι^♮` is a realisation, the
passage of `Y` read through `ρ_Y` is `(ν_W / ν_Y)` times the passage of `W` read through `ρ_W` after the
concatenated range projection of `ρ_Y`; so (15.anchor) for the first follows from (15.anchor) for the second, by (L1)
and (L4). -/
theorem anchor_braid_compress (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1 Y₁)
    (hL4 : rule_L4 Y₁) {Zo : Type} [Fintype Zo] [DecidableEq Zo]
    {cZ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Zo)
      (Zo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Yw : PlaceLift (M := M) (sort := sort) (pc := pc') Zo cZ) (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY)
    {n : ℕ} (ρW : Matrix (G × strType q (realPow n)) Yw.Λ.L ℂ) (νW : ℝ) (hW : IsRealisation Yw n ρW νW)
    (il : Matrix Yw.Λ.L Y₂.Λ.L ℂ) (ν : ℝ) (hY : IsRealisation Y₂ n (ρW * il) ν) (T : List Bool)
    (hR : Yw.R T * (il ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ il) * Y₂.R T)
    (hanc : anchorRule Y₁ (realPow n ++ T) (T ++ realPow n) (realisedPassage Yw ρW νW T)) :
    anchorRule Y₁ (realPow n ++ T) (T ++ realPow n) (realisedPassage Y₂ (ρW * il) ν T) := by
  have hνW : (νW : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hW.1)
  have hν : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hY.1)
  set E := (νW : ℂ)⁻¹ • ((ρW * il) * (ρW * il)ᴴ) with hE
  have hEY : E = ((ν : ℂ) * (νW : ℂ)⁻¹) • ((ν : ℂ)⁻¹ • ((ρW * il) * (ρW * il)ᴴ)) := by
    rw [hE, smul_smul]; congr 1; field_simp
  have hrel : anchorRule Y₁ (realPow n) (realPow n) E := by
    rw [hEY]; exact anchorRule_smul Y₁ (relRule_realisation hL4 hY) _
  have hEr : ∀ g, E * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)) (Pi.single g 1) =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)) (Pi.single g 1) * E := by
    intro g
    rw [hEY, Matrix.smul_mul, Matrix.mul_smul, (realisation_comm hY _).2.2.1]
  have hEanc := anchor_concat Y₁ hL1 E (1 : Matrix (G × strType q T) (G × strType q T) ℂ) hrel (anchorRule_one Y₁ T) hEr
    (fun g => by rw [Matrix.one_mul, Matrix.mul_one])
  have hρE : ρWᴴ * E = il * ilᴴ * ρWᴴ := by
    rw [hE, Matrix.mul_smul, conjTranspose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW.2.1,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hνW, one_smul]
  have hB2 : (ρWᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)))
        (adjLeft (Y := strType q T) (shoreFamily M) sort) =
      balanceWith sort Yw.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) *
        (ρWᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) :=
    balanceWith_intertwine_left _ _ _ ρWᴴ fun g => (realisation_comm hW _).2.2.2
  have hid : realisedPassage Y₂ (ρW * il) ν T = ((νW : ℂ) / ν) • (realisedPassage Yw ρW νW T *
      (strConcat (shoreKindCharts M) sort (realPow n) T *
        (E ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
        (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ)) := by
    unfold realisedPassage
    rw [Matrix.smul_mul, smul_smul]
    have e1 : ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (ρW * il)) * Y₂.R T * ((ρW * il)ᴴ ⊗ₖ
        (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρW) * Yw.R T *
          ((ρWᴴ * E) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := by
      rw [hρE, show (1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (ρW * il) =
          ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρW) *
            ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ il) by rw [← mul_kronecker_mul, Matrix.one_mul],
        Matrix.mul_assoc _ _ (Y₂.R T), ← hR, conjTranspose_mul,
        show (il * ilᴴ * ρWᴴ) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ) =
          (il ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
            ((ilᴴ * ρWᴴ) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) by
          rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]]
      simp only [Matrix.mul_assoc]
    have e2 : (ρWᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
        ((strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ * strConcat (shoreKindCharts M) sort (realPow n) T) *
        (E ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
        balanceWith sort Yw.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) *
          ((ρWᴴ * E) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := by
      rw [strConcat_adjoint_mul_succ, hB2, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
    rw [e1]
    have hs : (ν : ℂ)⁻¹ = (νW : ℂ) / ν * (νW : ℂ)⁻¹ := by field_simp
    rw [hs]
    congr 1
    calc strConcat (shoreKindCharts M) sort T (realPow n) * (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρW) *
          Yw.R T * ((ρWᴴ * E) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) *
          (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ
        = strConcat (shoreKindCharts M) sort T (realPow n) * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρW) *
          (Yw.R T * balanceWith sort Yw.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort)) *
          ((ρWᴴ * E) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
          (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ := by
          rw [liftR_mul_balance]; simp only [Matrix.mul_assoc]
      _ = strConcat (shoreKindCharts M) sort T (realPow n) * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρW) *
          Yw.R T * ((ρWᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
            ((strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ * strConcat (shoreKindCharts M) sort (realPow n) T) *
            (E ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) *
          (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ := by
          rw [e2]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hid]
  exact anchorRule_smul Y₁ (anchorRule_comp Y₁ hEanc hanc) _

end SymPlGH.Paper.Section15Steps
