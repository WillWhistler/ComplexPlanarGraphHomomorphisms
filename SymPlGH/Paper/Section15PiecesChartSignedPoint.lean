module

public import SymPlGH.Paper.Section15PiecesChartSignedSummand
public import SymPlGH.Paper.Section15PiecesChartProduct
public import SymPlGH.Paper.Section15PiecesT3_1572GapDefs

/-!
# The column of a chart product of points

At the family of Lemma 15.67(a), for a bundle `B̲` with its bundled product `μ = m^♮ U^*` and two coefficients `a`, `b`
of `𝒩 ⊗ B̲` whose first is a point (its left and right actions of `𝒩` agree, `n a = a n`), the column of the numbered
product `a b` (`liftChartProduct`, Lemma 15.71) is the product `1_𝒩 ⊗ m̲` after the product over `𝒩` of the two
columns: `col(a b) = (1 ⊗ m̲)(col a ⊗_𝒩 col b)`.

* `vecColB`: the column of a coefficient on the one-letter word;
* `vecColB_liftChartProduct`: **the column of the chart product of a point and a coefficient.**

Paper: Lemma 15.71 (Step 8, the numbered product), Lemma 15.72(ii); Lemma 15.75 (the calculus of the lifts).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)
  (B : LiftObj M xfer roots conj keep positive d hpc) (U : Matrix (B.L × B.L) (B.juxt B).L ℂ)
  (ml : Matrix B.L (B.juxt B).L ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "QB" => frobRefPass R (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)

set_option quotPrecheck false in
set_option hygiene false in
local notation "μB" => bundleProductMap M xfer roots conj keep positive d hpc B U ml

/-- **The column of a coefficient on the one-letter word** `[B]`: the map `n ↦ n a` from `𝒩`. -/
def vecColB (a : Fin k × B.L → ℂ) : Matrix (LL k [B]) (LL k []) ℂ :=
  SymPlGH.Paper.Section15Steps.vecCol M xfer roots conj keep positive d lxfer hpc R [B]
    fun p => a (chartSingleLift M xfer roots conj keep positive d hpc k B p)

/-- The entries of the column: `col(a)(i, h; j) = Σ_β mul i (j, β) a(β, h)`. -/
theorem vecColB_apply (a : Fin k × B.L → ℂ) (i j : Fin k) (h : B.L) (u : WL []) :
    vecColB M xfer roots conj keep positive d lxfer hpc R B a (i, (h, ())) (j, u) =
      ∑ β, (frobRegAlg R).mul i (j, β) * a (β, h) := by
  simp only [vecColB, SymPlGH.Paper.Section15Steps.vecCol, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
  erw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β _ => ?_
  erw [Finset.sum_eq_single (h, ())]
  · simp only [Matrix.one_apply_eq, mul_one, leftMulR, Matrix.of_apply, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  · intro w _ hw
    rw [Matrix.one_apply_ne (Ne.symm hw), mul_zero, zero_mul]
  · simp

/-- The product over `𝒩` of two columns, on the two-letter word. -/
def colProd (a b : Fin k × B.L → ℂ) : Matrix (LL k [B, B]) (LL k []) ℂ :=
  liftWordProd M xfer roots conj keep positive d lxfer hpc R
    (vecColB M xfer roots conj keep positive d lxfer hpc R B a) (vecColB M xfer roots conj keep positive d lxfer hpc R B b)

/-- The column of `a` placed before the identity of `[B]`. -/
def colBeforeOne (a : Fin k × B.L → ℂ) : Matrix (LL k [B, B]) (LL k [B]) ℂ :=
  liftWordProd M xfer roots conj keep positive d lxfer hpc R
    (vecColB M xfer roots conj keep positive d lxfer hpc R B a) (1 : Matrix (LL k [B]) (LL k [B]) ℂ)

/-- **The interchange law for two columns**: `col a ⊗_𝒩 col b = (col a ⊗_𝒩 1)(col b)`. -/
theorem colProd_eq (a b : Fin k × B.L → ℂ) :
    colProd M xfer roots conj keep positive d lxfer hpc R B a b =
      colBeforeOne M xfer roots conj keep positive d lxfer hpc R B a * vecColB M xfer roots conj keep positive d lxfer hpc R B b := by
  have h := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R
    (vecColB M xfer roots conj keep positive d lxfer hpc R B a) (1 : Matrix (LL k []) (LL k []) ℂ)
    (1 : Matrix (LL k [B]) (LL k [B]) ℂ) (vecColB M xfer roots conj keep positive d lxfer hpc R B b)
    (fun w => by rw [Matrix.one_mul, Matrix.mul_one]) (fun z => by rw [Matrix.one_mul, Matrix.mul_one])
  rw [Matrix.mul_one, Matrix.one_mul, liftWordProd_nil_left] at h
  exact h

/-- The entries of the column before the identity. -/
theorem colBefore_apply (a : Fin k × B.L → ℂ) (i n : Fin k) (h l l' : B.L) :
    colBeforeOne M xfer roots conj keep positive d lxfer hpc R B a (i, (h, (l, ()))) (n, (l', ())) =
      (∑ β, (frobRegAlg R).mul i (n, β) * a (β, h)) * if l = l' then 1 else 0 := by
  unfold colBeforeOne
  erw [liftWordProd_one_right_apply]
  erw [vecColB_apply]
  congr 1
  by_cases hl : l = l'
  · subst hl; rw [if_pos rfl]; exact if_pos rfl
  · rw [if_neg hl]
    exact if_neg fun h' => hl (congrArg Prod.fst h')

/-- The entries of the chart product: `(a b)(x, g) = Σ a(i,h) b(n,l) Q⁻¹(r,t; h,n) mul x (i,r) μ(g; t,l)`. -/
theorem liftChartProduct_apply (a b : Fin k × B.L → ℂ) (x : Fin k) (g : B.L) :
    liftChartProduct (frobRegAlg R) (QB) (μB) a b (x, g) =
      ∑ n : Fin k, ∑ l : B.L, ∑ t : B.L, b (n, l) * μB g (t, l) *
        ∑ i₁ : Fin k, ∑ h : B.L, ∑ r : Fin k,
          a (i₁, h) * (QB).cinv (r, t) (h, n) * (frobRegAlg R).mul x (i₁, r) := by
  simp only [liftChartProduct, liftChartPair, chartPure, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  conv_lhs => enter [2, i₁]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, n, 2, i₁]; rw [Finset.sum_comm]
  conv_lhs => enter [2, n]; rw [Finset.sum_comm]
  conv_lhs => enter [2, n, 2, l, 2, i₁, 2, h]; rw [Finset.sum_comm]
  conv_lhs => enter [2, n, 2, l, 2, i₁]; rw [Finset.sum_comm]
  conv_lhs => enter [2, n, 2, l]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun r _ => ?_
  ring

/-- The entries of the product after the column before the identity. -/
theorem prodWord_colBefore_apply (a : Fin k × B.L → ℂ) (i x : Fin k) (g l : B.L) :
    (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ prodWord M xfer roots conj keep positive d hpc B U ml) *
        colBeforeOne M xfer roots conj keep positive d lxfer hpc R B a) (i, (g, ())) (x, (l, ())) =
      ∑ h, μB g (h, l) * ∑ β, (frobRegAlg R).mul i (x, β) * a (β, h) := by
  rw [Matrix.mul_apply]
  erw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · have hs : ∀ F : WL [B, B] → ℂ, ∑ y, F y = ∑ h : B.L, ∑ l' : B.L, F (h, l', PUnit.unit) := fun F => by
      change ∑ y : B.L × (B.L × PUnit), F y = _
      simp only [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Fintype.sum_unique _
    rw [hs]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, prodWord_apply, colBefore_apply]
    rw [Finset.sum_eq_single l]
    · simp only [ite_true, mul_one]
    · intro l' _ hl'; rw [if_neg hl', mul_zero, mul_zero]
    · simp
  · intro i' _ hi'
    refine Fintype.sum_eq_zero _ fun w => ?_
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hi'), zero_mul, zero_mul]
  · simp

/-- **The column of the chart product of a point and a coefficient** is the product `1_𝒩 ⊗ m̲` after the product
over `𝒩` of the two columns, for the bundled product `μ = m^♮ U^*`: `col(a b) = (1 ⊗ m̲)(col a ⊗_𝒩 col b)`, when the
right action of `𝒩` on `a` through the passage is its left action (`hpt`, `a n = n a`). -/
theorem vecColB_liftChartProduct (a b : Fin k × B.L → ℂ)
    (hpt : ∀ (n x : Fin k) (t : B.L), ∑ i₁ : Fin k, ∑ h : B.L, ∑ r : Fin k,
      a (i₁, h) * (QB).cinv (r, t) (h, n) * (frobRegAlg R).mul x (i₁, r) =
        ∑ β, (frobRegAlg R).mul x (n, β) * a (β, t)) :
    vecColB M xfer roots conj keep positive d lxfer hpc R B (liftChartProduct (frobRegAlg R) (QB) (μB) a b) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ prodWord M xfer roots conj keep positive d hpc B U ml) *
        colProd M xfer roots conj keep positive d lxfer hpc R B a b := by
  rw [colProd_eq, ← Matrix.mul_assoc]
  ext ⟨i, g, ⟨⟩⟩ ⟨j, u⟩
  rw [vecColB_apply]
  simp only [liftChartProduct_apply, hpt]
  rw [Matrix.mul_apply]
  erw [Fintype.sum_prod_type]
  have hs : ∀ x : Fin k, ∀ F : WL [B] → ℂ, ∑ y, F y = ∑ l : B.L, F (l, PUnit.unit) := fun x F => by
    change ∑ y : B.L × PUnit, F y = _
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Fintype.sum_unique _
  rw [Finset.sum_congr rfl (fun x _ => hs x _)]
  simp only [prodWord_colBefore_apply, vecColB_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  -- the left side: from (x, n, l, t, β) to (l, t, β, n, x)
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, n]; rw [Finset.sum_comm]
  conv_lhs => enter [2, n, 2, l]; rw [Finset.sum_comm]
  conv_lhs => enter [2, n, 2, l, 2, t]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, l]; rw [Finset.sum_comm]
  conv_lhs => enter [2, l, 2, t]; rw [Finset.sum_comm]
  -- the right side: from (x, l, n, t, β) to (l, t, β, n, x)
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, l]; rw [Finset.sum_comm]
  conv_rhs => enter [2, l, 2, n]; rw [Finset.sum_comm]
  conv_rhs => enter [2, l, 2, n, 2, t]; rw [Finset.sum_comm]
  conv_rhs => enter [2, l]; rw [Finset.sum_comm]
  conv_rhs => enter [2, l, 2, t]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun n _ => ?_
  have hA := frobRegAlg_assoc R i j n β
  calc ∑ x, (frobRegAlg R).mul i (j, x) * (b (n, l) * μB g (t, l) * ((frobRegAlg R).mul x (n, β) * a (β, t)))
      = b (n, l) * μB g (t, l) * a (β, t) * ∑ x, (frobRegAlg R).mul i (j, x) * (frobRegAlg R).mul x (n, β) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = b (n, l) * μB g (t, l) * a (β, t) * ∑ x, (frobRegAlg R).mul i (x, β) * (frobRegAlg R).mul x (j, n) := by
        rw [hA]
    _ = _ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring

variable (hper : 2 < period)

/-- **A map of the calculus at a cut commutes with the right actions of `𝒩`.** -/
theorem cutLiftCalc_map_comm_wordRight {e : Fin k → ℂ} {U U' : List (LiftObj M xfer roots conj keep positive d hpc)}
    {f : Matrix (LL k U') (LL k U) ℂ} (hf : f ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps U U')
    (w : Fin k → ℂ) :
    f * wordRight M xfer roots conj keep positive d lxfer hpc R U w =
      wordRight M xfer roots conj keep positive d lxfer hpc R U' w * f := by
  induction hf using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨g, hg, rfl⟩ := hh
    rw [Matrix.mul_assoc, hg.2.2.1 w, ← Matrix.mul_assoc,
      wordLeft_wordRight_comm M xfer roots conj keep positive d lxfer hpc R U' e w, Matrix.mul_assoc]
  | zero => rw [Matrix.zero_mul, Matrix.mul_zero]
  | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
  | smul c x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]

/-- The right action on the lift of the empty word: `(i, j) ↦ Σ_s mul i (j, s) w s`. -/
theorem wordRight_nil_apply (w : Fin k → ℂ) (i j : Fin k) (u u' : WL []) :
    wordRight M xfer roots conj keep positive d lxfer hpc R [] w (i, u) (j, u') =
      ∑ s, (frobRegAlg R).mul i (j, s) * w s := by
  simp only [wordRight, SymPlGH.Paper.numberedRightAct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  change ∑ t, (frobRefPass R (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [])).cinv (s, u) (u', t) * w t = w s
  simp only [frobRefPass, Matrix.conjTranspose_apply]
  erw [liftWordCarrier_nil_pass M xfer roots conj keep positive d lxfer hpc R]
  simp only [passNil, Matrix.of_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The right action on the lift of a one-letter word, through the passage of `𝒩` through the bundle. -/
theorem wordRight_single_apply (w : Fin k → ℂ) (i i' : Fin k) (h h' : B.L) :
    wordRight M xfer roots conj keep positive d lxfer hpc R [B] w (i, (h, ())) (i', (h', ())) =
      ∑ s, (frobRegAlg R).mul i (i', s) * ∑ t, (QB).cinv (s, h) (h', t) * w t := by
  simp only [wordRight, SymPlGH.Paper.numberedRightAct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  simp only [frobRefPass, Matrix.conjTranspose_apply]
  congr 1
  change wordPass M xfer roots conj keep positive d lxfer hpc R [B] ((h', ()), t) (s, (h, ())) = _
  rw [wordPass_cons, wordPass_nil]
  simp only [passComp, passNil, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **On a point the right action through the passage is the left action**: if the column of `a` commutes with the
right actions of `𝒩`, then `a e_n = e_n a`, in the entries of the hypothesis of `vecColB_liftChartProduct`. -/
theorem point_right_eq_left (a : Fin k × B.L → ℂ)
    (hcomm : ∀ w, vecColB M xfer roots conj keep positive d lxfer hpc R B a *
        wordRight M xfer roots conj keep positive d lxfer hpc R [] w =
      wordRight M xfer roots conj keep positive d lxfer hpc R [B] w * vecColB M xfer roots conj keep positive d lxfer hpc R B a)
    (n x : Fin k) (t : B.L) :
    ∑ i₁ : Fin k, ∑ h : B.L, ∑ r : Fin k, a (i₁, h) * (QB).cinv (r, t) (h, n) * (frobRegAlg R).mul x (i₁, r) =
      ∑ β, (frobRegAlg R).mul x (n, β) * a (β, t) := by
  have hu := (frobRegAlg R).unit_mul
  have hc : ∀ j : Fin k, (vecColB M xfer roots conj keep positive d lxfer hpc R B a *
        wordRight M xfer roots conj keep positive d lxfer hpc R [] (Pi.single n 1)) (x, (t, ())) (j, PUnit.unit) =
      (wordRight M xfer roots conj keep positive d lxfer hpc R [B] (Pi.single n 1) *
        vecColB M xfer roots conj keep positive d lxfer hpc R B a) (x, (t, ())) (j, PUnit.unit) := fun j => by
    rw [hcomm]
  have hL : ∀ j : Fin k, (vecColB M xfer roots conj keep positive d lxfer hpc R B a *
        wordRight M xfer roots conj keep positive d lxfer hpc R [] (Pi.single n 1)) (x, (t, ())) (j, PUnit.unit) =
      ∑ m, (∑ β, (frobRegAlg R).mul x (m, β) * a (β, t)) * (frobRegAlg R).mul m (j, n) := fun j => by
    rw [Matrix.mul_apply]
    erw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    erw [Fintype.sum_unique]
    erw [vecColB_apply, wordRight_nil_apply]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hR : ∀ j : Fin k, (wordRight M xfer roots conj keep positive d lxfer hpc R [B] (Pi.single n 1) *
        vecColB M xfer roots conj keep positive d lxfer hpc R B a) (x, (t, ())) (j, PUnit.unit) =
      ∑ x', ∑ h, (∑ s, (frobRegAlg R).mul x (x', s) * (QB).cinv (s, t) (h, n)) *
        ∑ β, (frobRegAlg R).mul x' (j, β) * a (β, h) := fun j => by
    rw [Matrix.mul_apply]
    erw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ => ?_
    have hs : ∀ F : WL [B] → ℂ, ∑ y, F y = ∑ h : B.L, F (h, PUnit.unit) := fun F => by
      change ∑ y : B.L × PUnit, F y = _
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ => Fintype.sum_unique _
    rw [hs]
    refine Finset.sum_congr rfl fun h _ => ?_
    erw [wordRight_single_apply, vecColB_apply]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum := congrArg (fun F : Fin k → ℂ => ∑ j, (frobRegAlg R).unit j * F j) (funext hc)
  simp only [hL, hR] at hsum
  -- the left side, summed against the unit
  have e1 : ∑ j, (frobRegAlg R).unit j * ∑ m, (∑ β, (frobRegAlg R).mul x (m, β) * a (β, t)) *
      (frobRegAlg R).mul m (j, n) = ∑ β, (frobRegAlg R).mul x (n, β) * a (β, t) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ m, ∑ j, (frobRegAlg R).unit j * ((∑ β, (frobRegAlg R).mul x (m, β) * a (β, t)) *
        (frobRegAlg R).mul m (j, n)) = (∑ β, (frobRegAlg R).mul x (m, β) * a (β, t)) * if m = n then 1 else 0 := by
      intro m
      rw [← hu m n, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  -- the right side, summed against the unit
  have e2 : ∑ j, (frobRegAlg R).unit j * ∑ x', ∑ h, (∑ s, (frobRegAlg R).mul x (x', s) * (QB).cinv (s, t) (h, n)) *
      ∑ β, (frobRegAlg R).mul x' (j, β) * a (β, h) =
      ∑ x', ∑ h, (∑ s, (frobRegAlg R).mul x (x', s) * (QB).cinv (s, t) (h, n)) * a (x', h) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hβ : ∀ β, ∑ j, (frobRegAlg R).unit j * ((∑ s, (frobRegAlg R).mul x (x', s) * (QB).cinv (s, t) (h, n)) *
        ((frobRegAlg R).mul x' (j, β) * a (β, h))) =
        (∑ s, (frobRegAlg R).mul x (x', s) * (QB).cinv (s, t) (h, n)) * a (β, h) * if x' = β then 1 else 0 := by
      intro β
      rw [← hu x' β, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_comm]
    simp only [hβ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [e1, e2] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

end SymPlGH.Paper.Section15Steps
