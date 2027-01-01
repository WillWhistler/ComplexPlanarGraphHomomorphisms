module

public import SymPlGH.Paper.Section15StepsLiftsEncodingMorita
public import SymPlGH.Paper.Section15StepsLiftsLetterActions
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsReadoutGen

/-!
# Section 15.11: the two encodings of a lift agree, over a variable kind chart `K`

The encodings `A = (1 ⊗ φ^*)(Ω ⊗ 1)` and `B = (ψ ⊗ 1_M)(1 ⊗ Ω)` of a lift at the place, for the charts `K` of Part D.

* `legCap_mul_one_legMsGen`, `legCap_mul_legHs_oneGen`: the cap is cut by the legs.
* `capSliceGen`, `liftEncodingRGen`: the encoding at one letter of `H` and the second encoding `B`.
* `capVec_cut_MGen`, `liftEncodingR_eq_liftEncodingGen`: `Ω` is cut by `M`, and `B = A`.
* `phi_adjoint_adjRightGen`, `liftEncoding_adjRightGen`: `φ^*` and `A` carry the right action of the lift to that on
  `M`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

section FromEncoding
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The cap is cut by the leg `M`**: `ev (1 ⊗ P) = ev`, when `P` is idempotent. -/
theorem legCap_mul_one_legMsGen (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    legCap K sort pc *
        ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ legMs (q := q) sort pc) =
      legCap K sort pc := by
  unfold legCap
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hP]

/-- **The encoding at one letter `h` of `H`**: `K_h : X^♮ → M ⊗ X^♮`, `y ↦ Ω(h, ·) ⊗ y`. -/
def capSliceGen {L : Type} [Fintype L] [DecidableEq L] (h : G × strType q [false]) :
    Matrix ((G × strType q [true]) × L) L ℂ :=
  Matrix.of fun a x => capVecGen M K sort pc (h, a.1) * if a.2 = x then 1 else 0

/-- **The cap is cut by the leg `H`**: `ev (Q ⊗ 1) = ev`, when `Q` is idempotent. -/
theorem legCap_mul_legHs_oneGen
    (hQ : legHs K sort pc * legHs K sort pc = legHs K sort pc) :
    legCap K sort pc *
        (legHs K sort pc ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      legCap K sort pc := by
  unfold legCap
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hQ]

/-- **The second encoding** `B_Y = (ψ ⊗ 1_M)(1 ⊗ Ω)` of a lift in `H ⊗ X ⊗ M`. -/
def liftEncodingRGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (M := M) (K := K) (sort := sort) (pc := pc) Xo cX) :
    Matrix ((G × strType q [false]) × (Xo × (G × strType q [true]))) Y.Λ.L ℂ :=
  Matrix.of fun a x => ∑ h : G × strType q [false], Y.Λ.ψ (a.1, a.2.1) (x, h) * capVecGen M K sort pc (h, a.2.2)

end FromEncoding

section FromEncodingMorita
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **`Ω` is cut by the leg `M`**: `∑_{m'} P(m, m') Ω(h, m') = Ω(h, m)`. -/
theorem capVec_cut_MGen (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hPh : (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc) (h : G × strType q [false]) (m : G × strType q [true]) :
    ∑ m' : G × strType q [true], legMs (q := q) sort pc m m' * capVecGen M K sort pc (h, m') = capVecGen M K sort pc (h, m) := by
  set Pm := legMs (q := q) sort pc with hPm
  set ev := legCap K sort pc with hev
  have e := legCap_mul_one_legMsGen (M := M) (K := K) (pc := pc) hP
  rw [← hPm, ← hev] at e
  have hentry : ∀ g : G, ∑ m' : G × strType q [true], ev g (h, m') * Pm m' m = ev g (h, m) := by
    intro g
    have := congrFun (congrFun e g) (h, m)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at this
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact this
  have hstar : ∀ m' : G × strType q [true], star (Pm m' m) = Pm m m' := by
    intro m'
    have := congrFun (congrFun hPh m) m'
    rw [Matrix.conjTranspose_apply] at this
    exact this
  simp only [capVecGen, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, CodeFamily.frameUnit, mul_one,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← hev]
  have h2 := congrArg star (hentry g)
  rw [star_sum] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [star_mul', hstar, mul_comm]

/-- ** The two encodings of a lift agree**: `B = A`, from the Morita identity of the lift
(`hmorita`, the field `morita` of the lift). -/
theorem liftEncodingR_eq_liftEncodingGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (M := M) (K := K) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hPh : (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc)
    (hmorita : ∀ l : Y.Λ.L → ℂ,
      (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ Y.Λ.φ) *
          ((Y.Λ.ψ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)).submatrix
            (Equiv.prodAssoc (G × strType q [false]) Xo (G × strType q [true])).symm
            (Equiv.prodAssoc Y.Λ.L (G × strType q [false]) (G × strType q [true])).symm)) *ᵥ
        (fun p : Y.Λ.L × ((G × strType q [false]) × (G × strType q [true])) =>
          l p.1 * ((legCap K sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) p.2) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ (Y.Λ.φ * Y.Λ.φᴴ)) *ᵥ
        (fun p : (G × strType q [false]) × ((G × strType q [true]) × Y.Λ.L) =>
          ((legCap K sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) (p.1, p.2.1) * l p.2.2)) :
    liftEncodingRGen (K := K) Y = liftEncodingGen (K := K) Y := by
  set φ := Y.Λ.φ with hφ
  set ψ := Y.Λ.ψ with hψ
  set Ψ' := (ψ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)).submatrix
    (Equiv.prodAssoc (G × strType q [false]) Xo (G × strType q [true])).symm
    (Equiv.prodAssoc Y.Λ.L (G × strType q [false]) (G × strType q [true])).symm with hΨ
  set I1 := (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) with hI1
  -- the vector forms of the two encodings
  have eB : ∀ l : Y.Λ.L → ℂ, Ψ' *ᵥ (fun p : Y.Λ.L × ((G × strType q [false]) × (G × strType q [true])) =>
      l p.1 * capVecGen M K sort pc p.2) = liftEncodingRGen (K := K) Y *ᵥ l := by
    intro l
    funext ⟨h, ξ, m⟩
    simp only [hΨ, liftEncodingRGen, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_mul, hψ]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have eA : ∀ l : Y.Λ.L → ℂ, (I1 ⊗ₖ φᴴ) *ᵥ (fun p : (G × strType q [false]) × ((G × strType q [true]) × Y.Λ.L) =>
      capVecGen M K sort pc (p.1, p.2.1) * l p.2.2) = liftEncodingGen (K := K) Y *ᵥ l := by
    intro l
    funext ⟨⟨h₁, h₂⟩, ξ, m⟩
    simp only [hI1, liftEncodingGen, Prod.mk.injEq, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_mul, hφ]
    rw [sum_three_last_first]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  -- `φ^* φ = 1 ⊗ P` fixes the image of `B`
  have hsrc : φᴴ * φ = (1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc := Y.Λ.φ_source
  have hfixM : (I1 ⊗ₖ ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc)) * liftEncodingRGen (K := K) Y = liftEncodingRGen (K := K) Y := by
    set Pm := legMs (q := q) sort pc with hPm
    have hc := capVec_cut_MGen (M := M) (K := K) (pc := pc) hP hPh
    ext ⟨h, ξ, m⟩ x
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hI1, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    simp only [liftEncodingRGen, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [← hc h' m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => by ring
  have hfixB : ∀ l : Y.Λ.L → ℂ, (I1 ⊗ₖ (φᴴ * φ)) *ᵥ (liftEncodingRGen (K := K) Y *ᵥ l) = liftEncodingRGen (K := K) Y *ᵥ l := by
    intro l
    rw [hsrc, Matrix.mulVec_mulVec, hfixM]
  have hpi : φᴴ * (φ * φᴴ) = φᴴ := by
    have hsi : ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) =
        (1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]
    have h1 : φ * (φᴴ * φ) = φ := by rw [hsrc]; exact mul_balance_of_gram _ _ hsrc hsi
    have h2 := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h2
    rw [← Matrix.mul_assoc]; exact h2
  have hcap : (legCap K sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort = capVecGen M K sort pc := rfl
  -- apply `1 ⊗ φ^*` to the Morita identity
  have key : ∀ l : Y.Λ.L → ℂ, liftEncodingRGen (K := K) Y *ᵥ l = liftEncodingGen (K := K) Y *ᵥ l := by
    intro l
    have hm := congrArg (fun v => (I1 ⊗ₖ φᴴ) *ᵥ v) (hmorita l)
    simp only [hcap, Matrix.mulVec_mulVec] at hm
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hI1, Matrix.one_mul,
      ← Matrix.mulVec_mulVec, eB, hpi] at hm
    rw [← hI1, hfixB] at hm
    rw [hm, eA]
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

end FromEncodingMorita

section FromLetterActions
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Fs" => shoreFamily M
local notation "Ks" => K

variable {M K sort pc}

/-- **The adjoint of `φ` carries the right action of the lift to that on `M`**:
`φ^* (1 ⊗ r_L(η)) = (1 ⊗ r_M(η)) φ^*`. -/
theorem phi_adjoint_adjRightGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (M := M) (K := K) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (η : G → ℂ) :
    (Y.Λ.φ)ᴴ * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) =
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η) * (Y.Λ.φ)ᴴ := by
  set φ := Y.Λ.φ with hφ
  set Pm := legMs (q := q) sort pc with hPm
  have hsrc : φᴴ * φ = (1 : Matrix Xo Xo ℂ) ⊗ₖ Pm := Y.Λ.φ_source
  have hsi : ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) = (1 : Matrix Xo Xo ℂ) ⊗ₖ Pm := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]
  have hpi : φᴴ * (φ * φᴴ) = φᴴ := by
    have h1 : φ * (φᴴ * φ) = φ := by rw [hsrc]; exact mul_balance_of_gram _ _ hsrc hsi
    have h2 := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h2
    rw [← Matrix.mul_assoc]; exact h2
  have hcomm : ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) * (φ * φᴴ) =
      (φ * φᴴ) * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) := by
    have hc1 : ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) *
        (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) = (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one]
    have hc2 : ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) *
        balanceWith sort (adjRight Fs sort ((Ks).strCarrier [true])) Y.Λ.bim.l =
        balanceWith sort (adjRight Fs sort ((Ks).strCarrier [true])) Y.Λ.bim.l *
        ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) := by
      rw [balanceWith, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one, Y.Λ.bim.comm]
    have hr : φ * φᴴ = (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        balanceWith sort (adjRight Fs sort ((Ks).strCarrier [true])) Y.Λ.bim.l := Y.Λ.φ_range
    rw [hr, ← Matrix.mul_assoc, hc1, Matrix.mul_assoc, hc2, ← Matrix.mul_assoc]
  have hPr : ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η) =
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hPm, legMs, adjLeft_adjRight_comm]
  have hPφ : ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) * φᴴ = φᴴ := by
    rw [← hsrc, Matrix.mul_assoc, hpi]
  calc φᴴ * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η)
      = φᴴ * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) * φ * φᴴ := by
        conv_lhs => rw [← hpi]
        rw [Matrix.mul_assoc, ← hcomm]
        simp only [Matrix.mul_assoc]
    _ = φᴴ * φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η) * φᴴ := by
        have hR : φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η) =
            ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) * φ := Y.Λ.φ_right η
        rw [Matrix.mul_assoc φᴴ _ φ, ← hR]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hsrc, hPr, Matrix.mul_assoc, hPφ]

/-- **The encoding `A = (1 ⊗ φ^*)(Ω ⊗ 1)` carries the right action of the lift to that on `M`.** -/
theorem liftEncoding_adjRightGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (M := M) (K := K) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (η : G → ℂ) :
    liftEncodingGen (K := K) Y * Y.Λ.bim.r η =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η)) * liftEncodingGen (K := K) Y := by
  have hφ := phi_adjoint_adjRightGen (K := K) Y hP η
  have hR : ∀ (a : (G × strType q [false]) × (Xo × (G × strType q [true]))) (x : Y.Λ.L),
      liftEncodingGen (K := K) Y a x = ((Y.Λ.φ)ᴴ * capSliceGen (M := M) (K := K) (pc := pc) (L := Y.Λ.L) a.1) a.2 x := by
    intro a x
    simp only [liftEncodingGen, capSliceGen, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hs : ∀ h : G × strType q [false], capSliceGen (M := M) (K := K) (pc := pc) (L := Y.Λ.L) h * Y.Λ.bim.r η =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.bim.r η) *
        capSliceGen (M := M) (K := K) (pc := pc) (L := Y.Λ.L) h := by
    intro h
    ext ⟨m₁, x₁⟩ x
    simp only [capSliceGen, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have key : ∀ h : G × strType q [false], (Y.Λ.φ)ᴴ * capSliceGen (M := M) (K := K) (pc := pc) (L := Y.Λ.L) h * Y.Λ.bim.r η =
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight Fs sort ((Ks).strCarrier [true]) η) *
        ((Y.Λ.φ)ᴴ * capSliceGen (M := M) (K := K) (pc := pc) (L := Y.Λ.L) h) := by
    intro h
    rw [Matrix.mul_assoc, hs, ← Matrix.mul_assoc, hφ, Matrix.mul_assoc]
  ext ⟨h, ξ, m⟩ x
  have k := congrFun (congrFun (key h) (ξ, m)) x
  rw [Matrix.mul_apply, Matrix.mul_apply] at k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [hR]
  refine k.trans ?_
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, ite_and, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

variable (M K sort pc)

end Shores

end FromLetterActions

end SymPlGH.Paper.Section15Steps
