module

public import SymPlGH.Paper.Section15StepsLiftsProductBlocks
public import SymPlGH.Paper.Section15StepsLiftsJuxt

/-!
# Section 15.11, Lemma 15.43 (8b), rule (L2): the lift of a product

For two objects `X`, `X'` with their lifts at the place, the product of the lifts over `𝒩` carries the paddings
`φ_Π = (φ ⊗ 1)(1 ⊗ φ') : X X' M → M L L'` and `ψ_Π = (ψ ⊗ 1)(1 ⊗ ψ') : L L' H → H X X'`, on `L ⊗ L'`, with the
product `bal = r ⊗_𝒩 l'` over `𝒩`.

* `prodPhi`, `prodPsi`: the two paddings of the product, with their blocks `φ_{l x} φ'_{l' x'}`,
  `ψ_{x l} ψ'_{x' l'}`.
* the blocks of a single lift: `lift_psiBlk_Q`, `lift_Q_psiBlk`, `lift_psiBlk_mul_adj`, `lift_psiBlk_adj_mul`,
  `lift_psiBlk_left`, `lift_phiBlk_P`, `lift_phiBlk_right`, `lift_phiBlk_mul_adj`.
* the paddings of the product: `prodPsi_mul_adj` (`ψ_Π ψ_Π^* = H`), `prodPsi_ptrR` (`∂^H (ψ_Π^* ψ_Π) = m bal`),
  `prodPhi_ptrL` (`∂_M (φ_Π φ_Π^*) = m bal`), `prodPhi_bal` (`bal φ_Π = φ_Π`), `prodPsi_left`, `prodPhi_right`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

variable {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo')
    (Xo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

section BalanceBlocks

variable {F : CodeFamily Bool} {n : ℕ} (srt : Fin n → Bool) {A L₁ : Type} [Fintype A] [DecidableEq A]
  [Fintype L₁] [DecidableEq L₁]

/-- The blocks of `(P ⊗ 1) bal(r, l)`. -/
theorem blocks_kron_balance (Pm : Matrix A A ℂ) (rA : (F.Tup srt → ℂ) → Matrix A A ℂ)
    (lB : (F.Tup srt → ℂ) → Matrix L₁ L₁ ℂ) (l k : L₁) :
    (Matrix.of fun a a' => ((Pm ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * balanceWith srt rA lB) (a, l) (a', k)) =
      ∑ p : F.Tup srt × F.Tup srt, coUnit (F.frameMul srt) (F.frameUnit srt) p •
        (lB (Pi.single p.2 1) l k • (Pm * rA (Pi.single p.1 1))) := by
  ext a a'
  rw [balanceWith, Matrix.mul_sum]
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  ring

/-- The blocks of `bal(r, l) (1 ⊗ Q)`. -/
theorem blocks_balance_kron (Qm : Matrix A A ℂ) (rB : (F.Tup srt → ℂ) → Matrix L₁ L₁ ℂ)
    (lA : (F.Tup srt → ℂ) → Matrix A A ℂ) (l k : L₁) :
    (Matrix.of fun h h' => (balanceWith srt rB lA * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ Qm)) (l, h) (k, h')) =
      ∑ p : F.Tup srt × F.Tup srt, coUnit (F.frameMul srt) (F.frameUnit srt) p •
        (rB (Pi.single p.1 1) l k • (lA (Pi.single p.2 1) * Qm)) := by
  ext h h'
  rw [balanceWith, Matrix.sum_mul]
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.smul_mul, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun _ _ => by ring

end BalanceBlocks

/-! ### The blocks of a single lift -/

section Single

variable (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
include hpc

theorem lift_psi_Q : Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc) = Y.Λ.ψ := by
  have hQ := (isPlace_legs hpc).2.1
  have e : Y.Λ.ψ * (Y.Λ.ψᴴ * Y.Λ.ψ) = Y.Λ.ψ := by rw [← Matrix.mul_assoc, lift_psi_partial hpc Y]
  conv_lhs => rw [← e]
  rw [Matrix.mul_assoc, Y.Λ.ψ_source, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hQ,
    ← Y.Λ.ψ_source, e]

theorem lift_Q_psi : (legHs (shoreKindCharts M) sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ = Y.Λ.ψ := by
  rw [← Y.Λ.ψ_range, lift_psi_partial hpc Y]

theorem lift_phi_P : Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) = Y.Λ.φ := by
  rw [← Y.Λ.φ_source, ← Matrix.mul_assoc, lift_phi_partial hpc Y]

theorem lift_psiBlk_Q (x : Xo) (l : Y.Λ.L) :
    psiBlk Y.Λ.ψ x l * legHs (shoreKindCharts M) sort pc = psiBlk Y.Λ.ψ x l := by
  rw [← psiBlk_kronR, lift_psi_Q hpc Y]

theorem lift_Q_psiBlk (x : Xo) (l : Y.Λ.L) :
    legHs (shoreKindCharts M) sort pc * psiBlk Y.Λ.ψ x l = psiBlk Y.Λ.ψ x l := by
  rw [← psiBlk_kronL, lift_Q_psi hpc Y]

theorem lift_phiBlk_P (l : Y.Λ.L) (x : Xo) : phiBlk Y.Λ.φ l x * legMs (q := q) sort pc = phiBlk Y.Λ.φ l x := by
  rw [← phiBlk_kronR, lift_phi_P hpc Y]

theorem lift_psiBlk_mul_adj (x y : Xo) :
    ∑ l, psiBlk Y.Λ.ψ x l * (psiBlk Y.Λ.ψ y l)ᴴ = if x = y then legHs (shoreKindCharts M) sort pc else 0 := by
  ext h h'
  rw [← mul_adj_apply_psi, Y.Λ.ψ_range]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

omit hpc in
theorem lift_psiBlk_left (η : G → ℂ) (x : Xo) (l : Y.Λ.L) :
    adjLeft (Y := strType q [false]) (shoreFamily M) sort η * psiBlk Y.Λ.ψ x l =
      ∑ k, Y.Λ.bim.l η k l • psiBlk Y.Λ.ψ x k := by
  have hl : Y.Λ.ψ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ := Y.Λ.ψ_left η
  rw [← psiBlk_kronL, ← hl, psiBlk_mapL]

omit hpc in
theorem lift_phiBlk_right (η : G → ℂ) (l : Y.Λ.L) (x : Xo) :
    phiBlk Y.Λ.φ l x * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η =
      ∑ k, Y.Λ.bim.r η l k • phiBlk Y.Λ.φ k x := by
  have hr : Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) =
      (1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.bim.r η * Y.Λ.φ := Y.Λ.φ_right η
  rw [← phiBlk_kronR, hr, phiBlk_mapL]

theorem lift_phiBlk_mul_adj (l k : Y.Λ.L) :
    ∑ x, phiBlk Y.Λ.φ l x * (phiBlk Y.Λ.φ k x)ᴴ =
      ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        (Y.Λ.bim.l (Pi.single p.2 1) l k • (legMs (q := q) sort pc *
          adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1))) := by
  rw [← blocks_kron_balance, ← Y.Λ.φ_range]
  ext a a'
  rw [Matrix.of_apply, mul_adj_apply_phi]

theorem lift_psiBlk_adj_mul (l k : Y.Λ.L) :
    ∑ x, (psiBlk Y.Λ.ψ x l)ᴴ * psiBlk Y.Λ.ψ x k =
      ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        (Y.Λ.bim.r (Pi.single p.1 1) l k • (adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1) *
          legHs (shoreKindCharts M) sort pc)) := by
  rw [← blocks_balance_kron, ← Y.Λ.ψ_source]
  ext h h'
  rw [Matrix.of_apply, adj_mul_apply_psi]

theorem lift_trace_phiBlk (l k : Y.Λ.L) :
    (∑ x, phiBlk Y.Λ.φ l x * (phiBlk Y.Λ.φ k x)ᴴ).trace = legSize M * if l = k then 1 else 0 := by
  have e := congrFun (congrFun (lift_ptrL_phi hpc Y) l) k
  simp only [ptrL, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_adj_apply_phi] at e
  rw [Matrix.trace]
  simpa [Matrix.diag] using e

theorem lift_trace_psiBlk (l k : Y.Λ.L) :
    (∑ x, (psiBlk Y.Λ.ψ x l)ᴴ * psiBlk Y.Λ.ψ x k).trace = legSize M * if l = k then 1 else 0 := by
  have e := congrFun (congrFun (lift_ptrR_psi hpc Y) l) k
  simp only [ptrR, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, adj_mul_apply_psi] at e
  rw [Matrix.trace]
  simpa [Matrix.diag] using e

end Single

/-! ### The paddings of the product of two lifts -/

section Product

variable (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX')

/-- **The padding `φ_Π = (φ ⊗ 1)(1 ⊗ φ') : X X' M → M L L'` of the product of two lifts.** -/
def prodPhi : Matrix (Gm × (Y.Λ.L × Y'.Λ.L)) ((Xo × Xo') × Gm) ℂ :=
  Matrix.of fun p r => ∑ a₁ : Gm, Y.Λ.φ (p.1, p.2.1) (r.1.1, a₁) * Y'.Λ.φ (a₁, p.2.2) (r.1.2, r.2)

/-- **The padding `ψ_Π = (ψ ⊗ 1)(1 ⊗ ψ') : L L' H → H X X'` of the product of two lifts.** -/
def prodPsi : Matrix (Gh × (Xo × Xo')) ((Y.Λ.L × Y'.Λ.L) × Gh) ℂ :=
  Matrix.of fun p r => ∑ h₁ : Gh, Y.Λ.ψ (p.1, p.2.1) (r.1.1, h₁) * Y'.Λ.ψ (h₁, p.2.2) (r.1.2, r.2)

/-- The product over `𝒩` of the two lifts, `bal = r ⊗_𝒩 l'`. -/
abbrev prodBal : Matrix (Y.Λ.L × Y'.Λ.L) (Y.Λ.L × Y'.Λ.L) ℂ := balanceWith sort Y.Λ.bim.r Y'.Λ.bim.l

theorem phiBlk_prodPhi (l : Y.Λ.L) (l' : Y'.Λ.L) (x : Xo) (x' : Xo') :
    phiBlk (prodPhi Y Y') (l, l') (x, x') = phiBlk Y.Λ.φ l x * phiBlk Y'.Λ.φ l' x' := by
  ext a a'
  simp only [phiBlk, prodPhi, Matrix.of_apply, Matrix.mul_apply]

theorem psiBlk_prodPsi (x : Xo) (x' : Xo') (l : Y.Λ.L) (l' : Y'.Λ.L) :
    psiBlk (prodPsi Y Y') (x, x') (l, l') = psiBlk Y.Λ.ψ x l * psiBlk Y'.Λ.ψ x' l' := by
  ext a a'
  simp only [psiBlk, prodPsi, Matrix.of_apply, Matrix.mul_apply]

variable {Y Y'}

theorem prodBal_apply (l k : Y.Λ.L) (l' k' : Y'.Λ.L) :
    prodBal Y Y' (l, l') (k, k') =
      ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
        (Y.Λ.bim.r (Pi.single p.1 1) l k * Y'.Λ.bim.l (Pi.single p.2 1) l' k') := by
  simp only [prodBal, balanceWith, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]

theorem phiBlk_kron_mul {Lo Xa : Type} [Fintype Lo] [DecidableEq Lo] [Fintype Xa] [DecidableEq Xa]
    (A : Matrix Gm Gm ℂ) (B : Matrix Lo Lo ℂ) (φ : Matrix (Gm × Lo) (Xa × Gm) ℂ) (l : Lo) (x : Xa) :
    phiBlk ((A ⊗ₖ B) * φ) l x = A * ∑ k, B l k • phiBlk φ k x := by
  have e : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix Lo Lo ℂ)) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e, Matrix.mul_assoc, phiBlk_kronL, phiBlk_mapL]

/-- **`ψ_Π ψ_Π^* = H ⊗ 1`.** -/
theorem prodPsi_mul_adj (hpc : IsPlace M sort pc) :
    prodPsi Y Y' * (prodPsi Y Y')ᴴ = legHs (shoreKindCharts M) sort pc ⊗ₖ (1 : Matrix (Xo × Xo') (Xo × Xo') ℂ) := by
  have key : ∀ (x y : Xo) (x' y' : Xo'), ∑ L : Y.Λ.L × Y'.Λ.L, psiBlk (prodPsi Y Y') (x, x') L *
      (psiBlk (prodPsi Y Y') (y, y') L)ᴴ = if x = y ∧ x' = y' then legHs (shoreKindCharts M) sort pc else 0 := by
    intro x y x' y'
    rw [Fintype.sum_prod_type]
    simp only [psiBlk_prodPsi, conjTranspose_mul]
    have e1 : ∀ l, ∑ l', psiBlk Y.Λ.ψ x l * psiBlk Y'.Λ.ψ x' l' * ((psiBlk Y'.Λ.ψ y' l')ᴴ * (psiBlk Y.Λ.ψ y l)ᴴ) =
        psiBlk Y.Λ.ψ x l * (∑ l', psiBlk Y'.Λ.ψ x' l' * (psiBlk Y'.Λ.ψ y' l')ᴴ) * (psiBlk Y.Λ.ψ y l)ᴴ := by
      intro l
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun l _ => e1 l), lift_psiBlk_mul_adj hpc Y']
    by_cases h₂ : x' = y'
    · simp only [h₂, if_true, and_true]
      simp only [lift_psiBlk_Q hpc Y]
      exact lift_psiBlk_mul_adj hpc Y x y
    · simp [h₂]
  ext ⟨h, x, x'⟩ ⟨h', y, y'⟩
  rw [mul_adj_apply_psi, key]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp

theorem ptrR_eq_trace {Li Lj Hh : Type} [Fintype Hh] (W : Matrix (Li × Hh) (Lj × Hh) ℂ) (i : Li) (j : Lj) :
    ptrR W i j = (Matrix.of fun h h' => W (i, h) (j, h')).trace := by
  simp [ptrR, Matrix.trace, Matrix.diag]

theorem ptrL_eq_trace {Li Lj Aa : Type} [Fintype Aa] (W : Matrix (Aa × Li) (Aa × Lj) ℂ) (i : Li) (j : Lj) :
    ptrL W i j = (Matrix.of fun a a' => W (a, i) (a', j)).trace := by
  simp [ptrL, Matrix.trace, Matrix.diag]

/-- **`∂^H (ψ_Π^* ψ_Π) = m bal`**: the leg `H` cancels against the product, leaving the product over `𝒩`. -/
theorem prodPsi_ptrR (hpc : IsPlace M sort pc) :
    ptrR ((prodPsi Y Y')ᴴ * prodPsi Y Y') = legSize M • prodBal Y Y' := by
  ext ⟨l₁, l₁'⟩ ⟨l₂, l₂'⟩
  rw [ptrR_eq_trace]
  have hblk : (Matrix.of fun h h' => ((prodPsi Y Y')ᴴ * prodPsi Y Y') ((l₁, l₁'), h) ((l₂, l₂'), h')) =
      ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        (Y.Λ.bim.r (Pi.single p.1 1) l₁ l₂ • ∑ k, Y'.Λ.bim.l (Pi.single p.2 1) k l₂' •
          ∑ x', (psiBlk Y'.Λ.ψ x' l₁')ᴴ * psiBlk Y'.Λ.ψ x' k) := by
    have e0 : (Matrix.of fun h h' => ((prodPsi Y Y')ᴴ * prodPsi Y Y') ((l₁, l₁'), h) ((l₂, l₂'), h')) =
        ∑ x', (psiBlk Y'.Λ.ψ x' l₁')ᴴ * (∑ x, (psiBlk Y.Λ.ψ x l₁)ᴴ * psiBlk Y.Λ.ψ x l₂) * psiBlk Y'.Λ.ψ x' l₂' := by
      ext h h'
      rw [Matrix.of_apply, adj_mul_apply_psi, Fintype.sum_prod_type]
      simp only [psiBlk_prodPsi, conjTranspose_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Matrix.mul_assoc]
    rw [e0, lift_psiBlk_adj_mul hpc Y]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.mul_assoc, lift_Q_psiBlk hpc Y', lift_psiBlk_left Y', Finset.mul_sum, Matrix.mul_smul]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
  rw [hblk]
  simp only [Matrix.trace_sum, Matrix.trace_smul, lift_trace_psiBlk hpc Y', smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.smul_apply, prodBal_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

theorem phiBlk_sum_smul {Lo Xa ι : Type} [Fintype ι] (c : ι → ℂ) (W : ι → Matrix (Gm × Lo) (Xa × Gm) ℂ) (l : Lo)
    (x : Xa) :
    phiBlk (∑ i, c i • W i) l x = ∑ i, c i • phiBlk (W i) l x := by
  ext a a'
  simp only [phiBlk, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply]

/-- **`bal φ_Π = φ_Π`**: the padding of the product lands in the product over `𝒩`. -/
theorem prodPhi_bal (hpc : IsPlace M sort pc) :
    (1 : Matrix Gm Gm ℂ) ⊗ₖ prodBal Y Y' * prodPhi Y Y' = prodPhi Y Y' := by
  have hP := (isPlace_legs hpc).1
  refine phiBlk_ext fun ⟨l, l'⟩ ⟨x, x'⟩ => ?_
  have hR : phiBlk Y'.Λ.φ l' x' = ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
      (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) *
        ∑ k', Y'.Λ.bim.l (Pi.single p.2 1) l' k' • phiBlk Y'.Λ.φ k' x') := by
    conv_lhs => rw [← balance_mul_phi Y' hP]
    rw [balanceWith, Matrix.sum_mul]
    simp only [Matrix.smul_mul]
    rw [phiBlk_sum_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [phiBlk_kron_mul]
  rw [phiBlk_mapL, phiBlk_prodPhi, hR, Fintype.sum_prod_type]
  simp only [phiBlk_prodPhi, prodBal_apply, Finset.mul_sum, Matrix.mul_smul, ← Matrix.mul_assoc,
    lift_phiBlk_right Y, Finset.sum_mul, Matrix.smul_mul, smul_smul, Finset.sum_smul]
  simp only [Finset.smul_sum, smul_smul]
  refine (sum_three_out (fun (k : Y.Λ.L) (k' : Y'.Λ.L) (p : G × G) =>
    (coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
      (Y.Λ.bim.r (Pi.single p.1 1) l k * Y'.Λ.bim.l (Pi.single p.2 1) l' k')) •
      (phiBlk Y.Λ.φ k x * phiBlk Y'.Λ.φ k' x'))).trans ?_
  refine (Finset.sum_comm).trans ?_
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  congr 1
  ring

/-- **`∂_M (φ_Π φ_Π^*) = m bal`.** -/
theorem prodPhi_ptrL (hpc : IsPlace M sort pc) :
    ptrL (prodPhi Y Y' * (prodPhi Y Y')ᴴ) = legSize M • prodBal Y Y' := by
  ext ⟨l, l'⟩ ⟨k, k'⟩
  rw [ptrL_eq_trace]
  have hblk : (Matrix.of fun a a' => (prodPhi Y Y' * (prodPhi Y Y')ᴴ) (a, (l, l')) (a', (k, k'))) =
      ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        (Y'.Λ.bim.l (Pi.single p.2 1) l' k' • ∑ k₂, Y.Λ.bim.r (Pi.single p.1 1) l k₂ •
          ∑ x, phiBlk Y.Λ.φ k₂ x * (phiBlk Y.Λ.φ k x)ᴴ) := by
    have e0 : (Matrix.of fun a a' => (prodPhi Y Y' * (prodPhi Y Y')ᴴ) (a, (l, l')) (a', (k, k'))) =
        ∑ x, phiBlk Y.Λ.φ l x * (∑ x', phiBlk Y'.Λ.φ l' x' * (phiBlk Y'.Λ.φ k' x')ᴴ) * (phiBlk Y.Λ.φ k x)ᴴ := by
      ext a a'
      rw [Matrix.of_apply, mul_adj_apply_phi, Fintype.sum_prod_type]
      simp only [phiBlk_prodPhi, conjTranspose_mul, Finset.mul_sum, Finset.sum_mul]
      simp only [Matrix.mul_assoc]
    rw [e0, lift_phiBlk_mul_adj hpc Y']
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [← Matrix.mul_assoc, lift_phiBlk_P hpc Y, lift_phiBlk_right Y, Finset.sum_mul, Matrix.smul_mul]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
  rw [hblk]
  simp only [Matrix.trace_sum, Matrix.trace_smul, lift_trace_phiBlk hpc Y, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.smul_apply, prodBal_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

theorem prodPhi_P (hpc : IsPlace M sort pc) :
    prodPhi Y Y' * ((1 : Matrix (Xo × Xo') (Xo × Xo') ℂ) ⊗ₖ legMs (q := q) sort pc) = prodPhi Y Y' := by
  refine phiBlk_ext fun ⟨l, l'⟩ ⟨x, x'⟩ => ?_
  rw [phiBlk_kronR, phiBlk_prodPhi, Matrix.mul_assoc, lift_phiBlk_P hpc Y']

theorem prodPhi_right (η : G → ℂ) :
    prodPhi Y Y' * ((1 : Matrix (Xo × Xo') (Xo × Xo') ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) =
      (1 : Matrix Gm Gm ℂ) ⊗ₖ ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.Λ.bim.r η) * prodPhi Y Y' := by
  refine phiBlk_ext fun ⟨l, l'⟩ ⟨x, x'⟩ => ?_
  rw [phiBlk_kronR, phiBlk_prodPhi, Matrix.mul_assoc, lift_phiBlk_right Y', phiBlk_mapL, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, phiBlk_prodPhi, ite_mul, one_mul, zero_mul, ite_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, Matrix.mul_smul, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

theorem prodPsi_left (η : G → ℂ) :
    prodPsi Y Y' * ((Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix (Xo × Xo') (Xo × Xo') ℂ)) *
        prodPsi Y Y' := by
  refine psiBlk_ext fun ⟨x, x'⟩ ⟨l, l'⟩ => ?_
  rw [psiBlk_kronL, psiBlk_prodPsi, ← Matrix.mul_assoc, lift_psiBlk_left Y, psiBlk_mapL, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, psiBlk_prodPsi, mul_ite, mul_one, mul_zero, ite_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Matrix.smul_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq]

theorem prodPsi_Q (hpc : IsPlace M sort pc) :
    (legHs (shoreKindCharts M) sort pc ⊗ₖ (1 : Matrix (Xo × Xo') (Xo × Xo') ℂ)) * prodPsi Y Y' = prodPsi Y Y' := by
  refine psiBlk_ext fun ⟨x, x'⟩ ⟨l, l'⟩ => ?_
  rw [psiBlk_kronL, psiBlk_prodPsi, ← Matrix.mul_assoc, lift_Q_psiBlk hpc Y]

theorem prodPsi_partial (hpc : IsPlace M sort pc) :
    prodPsi Y Y' * (prodPsi Y Y')ᴴ * prodPsi Y Y' = prodPsi Y Y' := by
  rw [prodPsi_mul_adj hpc, prodPsi_Q hpc]

end Product

end SymPlGH.Paper.Section15Steps
