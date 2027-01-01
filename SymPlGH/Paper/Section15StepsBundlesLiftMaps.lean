module

public import SymPlGH.Paper.Section15StepsBundlesLongLift

/-!
# Section 15.11, Lemma 15.56 (vi): the lift of a map is its compression

For lifts on the ranges of isometries `i₁`, `i₂` onto the projections `Π₁`, `Π₂` (`liftAtOfIso`), a map `f : X₁ → X₂`
that commutes with the passages of the objects through the host has the lift `i₂^* (f ⊗ 1) i₁`: the legs `W` and `V`
and the projection `Π` are natural for `f`, `W` lands in the range of `Π` and `V` vanishes off it.

* `blkMat_natural`: block matrices natural for `f` blockwise are natural for `f`;
* `hostPiFull_natural`, `hostWFull_natural`, `hostVFull_natural`;
* `liftAtOfIso_isLiftOf`: **`i₂^* (f ⊗ 1) i₁` is the lift of `f`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Blk

variable {D₁ D₂ Rr Cc : Type} [Fintype D₁] [DecidableEq D₁] [Fintype D₂] [DecidableEq D₂] [Fintype Rr]
  [DecidableEq Rr] [Fintype Cc] [DecidableEq Cc]

/-- **Block matrices natural for `f` blockwise are natural for `f`.** -/
theorem blkMat_natural (B₁ : D₁ → D₁ → Matrix Rr Cc ℂ) (B₂ : D₂ → D₂ → Matrix Rr Cc ℂ) (f : Matrix D₂ D₁ ℂ)
    (h : ∀ y x, ∑ x', f x' x • B₂ y x' = ∑ y', f y y' • B₁ y' x) :
    blkMat B₂ * (f ⊗ₖ (1 : Matrix Cc Cc ℂ)) = (f ⊗ₖ (1 : Matrix Rr Rr ℂ)) * blkMat B₁ := by
  ext ⟨y, a⟩ ⟨x, b⟩
  have e := congrFun (congrFun (h y x) a) b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at e
  simp only [blkMat, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_congr rfl fun x' _ => mul_comm _ _, e]

/-- A product linear in a middle factor beside the identity. -/
theorem sum_smul_mul_kron_one {A₀ E₀ G₀ C₀ ι : Type} [Fintype E₀] [Fintype G₀] [DecidableEq G₀] [Fintype ι]
    (A : Matrix A₀ (E₀ × G₀) ℂ) (C : Matrix (E₀ × G₀) C₀ ℂ) (w : ι → ℂ) (B : ι → Matrix E₀ E₀ ℂ) :
    ∑ k, w k • (A * (B k ⊗ₖ (1 : Matrix G₀ G₀ ℂ)) * C) = A * ((∑ k, w k • B k) ⊗ₖ (1 : Matrix G₀ G₀ ℂ)) * C := by
  have e : (∑ k, w k • B k) ⊗ₖ (1 : Matrix G₀ G₀ ℂ) = ∑ k, w k • (B k ⊗ₖ (1 : Matrix G₀ G₀ ℂ)) := by
    ext p q
    simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [e, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- A product linear in a middle factor beside the identity on the left. -/
theorem sum_smul_mul_one_kron {A₀ E₀ G₀ C₀ ι : Type} [Fintype E₀] [Fintype G₀] [DecidableEq G₀] [Fintype ι]
    (A : Matrix A₀ (G₀ × E₀) ℂ) (C : Matrix (G₀ × E₀) C₀ ℂ) (w : ι → ℂ) (B : ι → Matrix E₀ E₀ ℂ) :
    ∑ k, w k • (A * ((1 : Matrix G₀ G₀ ℂ) ⊗ₖ B k) * C) = A * ((1 : Matrix G₀ G₀ ℂ) ⊗ₖ ∑ k, w k • B k) * C := by
  have e : (1 : Matrix G₀ G₀ ℂ) ⊗ₖ (∑ k, w k • B k) = ∑ k, w k • ((1 : Matrix G₀ G₀ ℂ) ⊗ₖ B k) := by
    ext p q
    simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

end Blk

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ} {X₁ X₂ : Type} [Fintype X₁] [DecidableEq X₁]
  [Fintype X₂] [DecidableEq X₂]
  {s₁ : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) × X₁)
    (X₁ × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded []))) ℂ}
  {s₂ : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) × X₂)
    (X₂ × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded []))) ℂ}
  {f : Matrix X₂ X₁ ℂ}

local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- The naturality of the passages through the host for `f`, on the blocks. -/
theorem hostBlock_natural (hf : s₂ * (f ⊗ₖ (1 : Matrix Eh Eh ℂ)) = ((1 : Matrix Eh Eh ℂ) ⊗ₖ f) * s₁) (y : X₂) (x : X₁) :
    ∑ x', f x' x • passageBlock s₂ y x' = ∑ y', f y y' • passageBlock s₁ y' x := by
  ext e e'
  have h := congrFun (congrFun hf (e, y)) (x, e')
  have l : (s₂ * (f ⊗ₖ (1 : Matrix Eh Eh ℂ))) (e, y) (x, e') = ∑ x', s₂ (e, y) (x', e') * f x' x := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ => ?_
    simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have r : (((1 : Matrix Eh Eh ℂ) ⊗ₖ f) * s₁) (e, y) (x, e') = ∑ y', f y y' * s₁ (e, y') (x, e') := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [l, r] at h
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passageBlock]
  rw [Finset.sum_congr rfl fun x' _ => mul_comm _ _]
  exact h

variable (pc c) in
theorem hostInsW_natural (hf : s₂ * (f ⊗ₖ (1 : Matrix Eh Eh ℂ)) = ((1 : Matrix Eh Eh ℂ) ⊗ₖ f) * s₁) (y : X₂) (x : X₁) :
    ∑ x', f x' x • hostInsW pc c s₂ y x' = ∑ y', f y y' • hostInsW pc c s₁ y' x := by
  have e : ∀ {Xa : Type} [Fintype Xa] (w : Xa → ℂ) (B : Xa → Matrix Eh Eh ℂ),
      ∑ k, w k • ((B k ⊗ₖ (1 : Matrix Gm Gm ℂ)) * cupIns M sort pc c) =
        ((∑ k, w k • B k) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * cupIns M sort pc c := by
    intro Xa _ w B
    have := sum_smul_mul_kron_one (1 : Matrix (Eh × Gm) (Eh × Gm) ℂ) (cupIns M sort pc c) w B
    simpa only [Matrix.one_mul] using this
  simp only [hostInsW]
  rw [e, e, hostBlock_natural hf]

variable (pc c) in
theorem hostPi_natural (hf : s₂ * (f ⊗ₖ (1 : Matrix Eh Eh ℂ)) = ((1 : Matrix Eh Eh ℂ) ⊗ₖ f) * s₁) (y : X₂) (x : X₁) :
    ∑ x', f x' x • hostPi pc c s₂ y x' = ∑ y', f y y' • hostPi pc c s₁ y' x := by
  have e : ∀ {Xa : Type} [Fintype Xa] (w : Xa → ℂ) (B : Xa → Matrix (Eh × Gm) Gm ℂ),
      ∑ k, w k • ((capCon M sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Gm).symm *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ B k)) =
      (capCon M sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Gm).symm *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ ∑ k, w k • B k) := by
    intro Xa _ w B
    rw [show (1 : Matrix Gh Gh ℂ) ⊗ₖ (∑ k, w k • B k) = ∑ k, w k • ((1 : Matrix Gh Gh ℂ) ⊗ₖ B k) by
      ext p q
      simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring]
    rw [Matrix.mul_sum]
    simp only [Matrix.mul_smul]
  simp only [hostPi]
  rw [e, e, hostInsW_natural pc c hf]

variable (pc c) in
theorem hostWW_natural (hf : s₂ * (f ⊗ₖ (1 : Matrix Eh Eh ℂ)) = ((1 : Matrix Eh Eh ℂ) ⊗ₖ f) * s₁) (y : X₂) (x : X₁) :
    ∑ x', f x' x • hostWW pc c s₂ y x' = ∑ y', f y y' • hostWW pc c s₁ y' x := by
  simp only [hostWW, ← Matrix.mul_smul, ← Matrix.mul_sum]
  rw [hostInsW_natural pc c hf]

variable (pc c) in
theorem hostVV_natural (hf : s₂ * (f ⊗ₖ (1 : Matrix Eh Eh ℂ)) = ((1 : Matrix Eh Eh ℂ) ⊗ₖ f) * s₁) (y : X₂) (x : X₁) :
    ∑ x', f x' x • hostVV pc c s₂ y x' = ∑ y', f y y' • hostVV pc c s₁ y' x := by
  simp only [hostVV, hostV]
  rw [sum_smul_mul_one_kron, sum_smul_mul_one_kron, hostBlock_natural hf]

variable (pc c) in
/-- **The projection `Π` is natural for `f`.** -/
theorem hostPiFull_natural (hf : s₂ * (f ⊗ₖ (1 : Matrix Eh Eh ℂ)) = ((1 : Matrix Eh Eh ℂ) ⊗ₖ f) * s₁) :
    hostPiFull pc c s₂ * (f ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ)) =
      (f ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ)) * hostPiFull pc c s₁ :=
  blkMat_natural _ _ f (hostPi_natural pc c hf)

variable (pc c) in
/-- **The first leg `W` is natural for `f`.** -/
theorem hostWFull_natural (hf : s₂ * (f ⊗ₖ (1 : Matrix Eh Eh ℂ)) = ((1 : Matrix Eh Eh ℂ) ⊗ₖ f) * s₁) :
    hostWFull pc c s₂ * (f ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ))) * hostWFull pc c s₁ := by
  have hb := blkMat_natural _ _ f (hostWW_natural pc c hf)
  have hk : (f ⊗ₖ (1 : Matrix ((Gm × Gh) × Gm) ((Gm × Gh) × Gm) ℂ)).submatrix (legEquivW Gm X₂ Gh Gm)
      (legEquivW Gm X₁ Gh Gm) = (1 : Matrix Gm Gm ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ)) := by
    ext ⟨a, y, h, m⟩ ⟨a', x, h', m'⟩
    simp only [submatrix_apply, legEquivW, Equiv.coe_fn_mk, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : a = a' <;> by_cases h2 : h = h' <;> by_cases h3 : m = m' <;> simp [h1, h2, h3]
  rw [hostWFull, hostWFull, sub_mul_right, hb, ← hk, ← submatrix_mul_equiv _ _ _ (legEquivW Gm X₁ Gh Gm)]

variable (pc c) in
/-- **The second leg `V` is natural for `f`.** -/
theorem hostVFull_natural (hf : s₂ * (f ⊗ₖ (1 : Matrix Eh Eh ℂ)) = ((1 : Matrix Eh Eh ℂ) ⊗ₖ f) * s₁) :
    hostVFull pc c s₂ * ((f ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ f) * hostVFull pc c s₁ := by
  have hb := blkMat_natural _ _ f (hostVV_natural pc c hf)
  have hk1 : (f ⊗ₖ (1 : Matrix (Gh × (Gm × Gh)) (Gh × (Gm × Gh)) ℂ)).submatrix (legEquivV X₂ Gh Gm)
      (legEquivV X₁ Gh Gm) = (f ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ) := by
    ext ⟨⟨y, h, m⟩, h₁⟩ ⟨⟨x, h', m'⟩, h₁'⟩
    simp only [submatrix_apply, legEquivV, Equiv.coe_fn_mk, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : h = h' <;> by_cases h2 : m = m' <;> by_cases h3 : h₁ = h₁' <;> simp [h1, h2, h3]
  have hk2 : (f ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodComm Gh X₂) (Equiv.prodComm Gh X₁) =
      (1 : Matrix Gh Gh ℂ) ⊗ₖ f := by
    ext ⟨h, y⟩ ⟨h', x⟩
    simp only [submatrix_apply, Equiv.prodComm_apply, Prod.swap, kroneckerMap_apply, Matrix.one_apply]
    ring
  rw [hostVFull, hostVFull, ← hk1, submatrix_mul_equiv, hb, ← hk2, submatrix_mul_equiv]

/-- **The lift of a map is its compression** (Lemma 15.43(iv), Lemma 15.56 (vi)): for lifts on the ranges of
isometries `i₁`, `i₂` onto the projections and a map `f` natural for the passages through the host,
`i₂^* (f ⊗ 1) i₁` is the lift of `f`. -/
theorem liftAtOfIso_isLiftOf (H₁ : HostHyps pc c s₁) (H₂ : HostHyps pc c s₂) {L₁ L₂ : Type} [Fintype L₁]
    [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (i₁ : Matrix (X₁ × (Gh × Gm)) L₁ ℂ) (hi₁ : i₁ᴴ * i₁ = 1) (hii₁ : i₁ * i₁ᴴ = hostPiFull pc c s₁)
    (i₂ : Matrix (X₂ × (Gh × Gm)) L₂ ℂ) (hi₂ : i₂ᴴ * i₂ = 1) (hii₂ : i₂ * i₂ᴴ = hostPiFull pc c s₂)
    (cX₁ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × X₁)
      (X₁ × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ) (hcX₁ : cX₁ [] = s₁)
    (cX₂ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × X₂)
      (X₂ × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ) (hcX₂ : cX₂ [] = s₂)
    (R₁ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q T) × L₁)
      (L₁ × (CodeFamily.Tup (shoreFamily M) sort × strType q T)) ℂ)
    (hR₁ : ∀ T, IsLiftPassage (liftAtOfIso H₁ i₁ hi₁ hii₁ cX₁ hcX₁) T (R₁ T))
    (R₂ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q T) × L₂)
      (L₂ × (CodeFamily.Tup (shoreFamily M) sort × strType q T)) ℂ)
    (hR₂ : ∀ T, IsLiftPassage (liftAtOfIso H₂ i₂ hi₂ hii₂ cX₂ hcX₂) T (R₂ T))
    (hf : s₂ * (f ⊗ₖ (1 : Matrix Eh Eh ℂ)) = ((1 : Matrix Eh Eh ℂ) ⊗ₖ f) * s₁) :
    IsLiftOf (⟨liftAtOfIso H₁ i₁ hi₁ hii₁ cX₁ hcX₁, R₁, hR₁⟩ : PlaceLift (M := M) (sort := sort) (pc := pc) X₁ cX₁)
      (⟨liftAtOfIso H₂ i₂ hi₂ hii₂ cX₂ hcX₂, R₂, hR₂⟩ : PlaceLift (M := M) (sort := sort) (pc := pc) X₂ cX₂) f
      (i₂ᴴ * (f ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ)) * i₁) := by
  set F₁ := f ⊗ₖ (1 : Matrix (Gh × Gm) (Gh × Gm) ℂ) with hF₁
  have hP1 : hostPiFull pc c s₁ * i₁ = i₁ := by rw [← hii₁, Matrix.mul_assoc, hi₁, Matrix.mul_one]
  have hnat := hostPiFull_natural pc c hf
  have kc : ∀ Y : Matrix (Gh × Gm) (Gh × Gm) ℂ, F₁ * ((1 : Matrix X₁ X₁ ℂ) ⊗ₖ Y) = ((1 : Matrix X₂ X₂ ℂ) ⊗ₖ Y) * F₁ := by
    intro Y
    rw [hF₁, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have act : ∀ (A₁ : Matrix (X₁ × (Gh × Gm)) (X₁ × (Gh × Gm)) ℂ) (A₂ : Matrix (X₂ × (Gh × Gm)) (X₂ × (Gh × Gm)) ℂ),
      hostPiFull pc c s₁ * A₁ = A₁ * hostPiFull pc c s₁ → hostPiFull pc c s₂ * A₂ = A₂ * hostPiFull pc c s₂ →
      F₁ * A₁ = A₂ * F₁ →
      i₂ᴴ * F₁ * i₁ * (i₁ᴴ * A₁ * i₁) = i₂ᴴ * A₂ * i₂ * (i₂ᴴ * F₁ * i₁) := by
    intro A₁ A₂ h₁ h₂ h₃
    calc i₂ᴴ * F₁ * i₁ * (i₁ᴴ * A₁ * i₁) = i₂ᴴ * (F₁ * ((i₁ * i₁ᴴ) * A₁ * i₁)) := by simp only [Matrix.mul_assoc]
      _ = i₂ᴴ * (F₁ * A₁ * i₁) := by
          rw [hii₁, h₁, Matrix.mul_assoc A₁, hP1, Matrix.mul_assoc]
      _ = i₂ᴴ * (A₂ * (i₂ * i₂ᴴ) * F₁ * i₁) := by
          rw [hii₂, Matrix.mul_assoc A₂ (hostPiFull pc c s₂) F₁, hnat, ← Matrix.mul_assoc A₂ F₁,
            Matrix.mul_assoc (A₂ * F₁), hP1, h₃]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hφ : ((1 : Matrix Gm Gm ℂ) ⊗ₖ i₂ᴴ) * hostWFull pc c s₂ * (f ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ (i₂ᴴ * F₁ * i₁)) * (((1 : Matrix Gm Gm ℂ) ⊗ₖ i₁ᴴ) * hostWFull pc c s₁) := by
    rw [hF₁, Matrix.mul_assoc, hostWFull_natural pc c hf]
    conv_lhs => rw [← hostWFull_cut H₁, ← hii₁]
    simp only [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]
  have hψ : hostVFull pc c s₂ * (i₂ ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((i₂ᴴ * F₁ * i₁) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ f) * (hostVFull pc c s₁ * (i₁ ⊗ₖ (1 : Matrix Gh Gh ℂ))) := by
    have e1 : (i₂ ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((i₂ᴴ * F₁ * i₁) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
        (hostPiFull pc c s₂ ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((F₁ ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
          (i₁ ⊗ₖ (1 : Matrix Gh Gh ℂ))) := by
      rw [← hii₂, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
      simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, hostVFull_cut H₂, ← Matrix.mul_assoc, hF₁,
      hostVFull_natural pc c hf, Matrix.mul_assoc]
  exact ⟨fun η => ⟨act _ _ (hostPiFull_lact η) (hostPiFull_lact η) (kc _),
    act _ _ (hostPiFull_ract η) (hostPiFull_ract η) (kc _)⟩, hφ, hψ⟩

end Shores

end SymPlGH.Paper.Section15Steps
