module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueTests
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGlueCuts
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnCutRows
/-!
# Section 15.11, Lemma 15.38 (7f) on the other side: the tests at the two junctions of the glued string

The two sides exchanged (Lemma 15.39): on `𝒩 ⊗ S 𝒥' S'` for mirror strings `S = S₀ b`, `S' = b' S₁` and
`𝒥' = A' A'`, the raw tests `E₁`, `E₂` are the Gram matrix of the contraction `d`, `d^* d = E₁ E₂`; the cut `F` after
`S` compresses `E₁` to `λ'` times the fine test `K₁ = [col(last of S) = col(a₁)]`, and the cut `G` after `S 𝒥'`
compresses `E₂` to `λ' K₂`, `λ' = |T|/q` (35b at the two junctions). The fine tests commute with both cuts, and `E₂`
commutes with `F`.

* `lastRowInd_blockCommColumn`: the fine indicators of the last letter commute with the entries;
* `glueFine1Column`, `glueFine2Column`, `glueD_gramColumn`, `glueF_test1Column`, `glueG_test2Column` and the
  commutations.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)
  (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

set_option quotPrecheck false
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "NN" => (outerCodeFamily _ _ M.hL M.hR).Tup (listL k)
local notation "XX" => strType q (S₀ ++ [b])
local notation "YY" => strType q (b' :: S₁)
local notation "JJ" => Fin q × Fin q
local notation "rowR" => fun x : Fin q => (charts.left.row x).2

/-- **The fine indicators of the last letter commute with the entries of the passage** through `S₀ b`. -/
theorem lastRowInd_blockCommColumn (φ : pair.leftSupport) : ∀ S₀ : List Bool,
    BlockCommAll ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) false (lastRowIndColumn (charts := charts) S₀ b φ)
  | [] => by
    have e : lastRowIndColumn (charts := charts) [] b φ = legColAction (charts := charts) φ ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
      ext ⟨y, u⟩ ⟨y', u'⟩
      cases u; cases u'
      change Matrix.diagonal (fun z : Fin q × Unit => if (charts.left.row z.1).2 = φ then (1 : ℂ) else 0) (y, ()) (y', ()) =
        Matrix.diagonal (fun x : Fin q => if (charts.left.row x).2 = φ then (1 : ℂ) else 0) y y' * 1
      by_cases h : y = y'
      · subst h; simp
      · simp [Matrix.diagonal_apply, h]
    have hb : BlockCommAll ((mirrorKindCharts M).legCarrier b) false (legColAction (charts := charts) φ) := by
      intro a c
      cases b
      · exact legColAction_comm_Rv M a c φ
      · exact legColAction_comm_R1 M a c φ
    have h := hb.tensor (BlockCommAll.one (Carrier.unitC (OF)) false)
    intro a c
    rw [e]
    exact h a c
  | a :: S₀ => by
    have e : lastRowIndColumn (charts := charts) (a :: S₀) b φ =
        (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ lastRowIndColumn (charts := charts) S₀ b φ := by
      ext ⟨y, z⟩ ⟨y', z'⟩
      change Matrix.diagonal (fun w : Fin q × strType q (S₀ ++ [b]) =>
          if (charts.left.row (strLast S₀ b w.2)).2 = φ then (1 : ℂ) else 0) (y, z) (y', z') =
        (1 : Matrix (Fin q) (Fin q) ℂ) y y' * lastRowIndColumn (charts := charts) S₀ b φ z z'
      simp only [lastRowIndColumn, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h1 : y = y' <;> by_cases h2 : z = z' <;> simp [h1, h2]
    have h := (BlockCommAll.one ((mirrorKindCharts M).legCarrier a) false).tensor (lastRowInd_blockCommColumn φ S₀)
    intro a' c
    rw [e]
    exact h a' c

/-- **The raw test `E₁` at the first junction**: the last letter of `S` equals `a₁`. -/
def glueTest1Column : Matrix (NN × ((XX × JJ) × YY)) (NN × ((XX × JJ) × YY)) ℂ :=
  (1 : Matrix NN NN ℂ) ⊗ₖ Matrix.diagonal fun x : (XX × JJ) × YY => if strLast S₀ b x.1.1 = x.1.2.1 then 1 else 0

/-- **The raw test `E₂` at the second junction**: `a₂` equals the first letter of `S'`. -/
def glueTest2Column : Matrix (NN × ((XX × JJ) × YY)) (NN × ((XX × JJ) × YY)) ℂ :=
  (1 : Matrix NN NN ℂ) ⊗ₖ Matrix.diagonal fun x : (XX × JJ) × YY => if x.1.2.2 = x.2.1 then 1 else 0

/-- **The fine test `K₁` at the first junction**: the fine classes of columns of the last letter of `S` and of
`a₁` agree. -/
def glueFine1Column : Matrix (NN × ((XX × JJ) × YY)) (NN × ((XX × JJ) × YY)) ℂ :=
  (1 : Matrix NN NN ℂ) ⊗ₖ Matrix.diagonal fun x : (XX × JJ) × YY =>
    if (charts.left.row (strLast S₀ b x.1.1)).2 = (charts.left.row x.1.2.1).2 then 1 else 0

/-- **The fine test `K₂` at the second junction**: the fine classes of columns of `a₂` and of the first letter
of `S'` agree. -/
def glueFine2Column : Matrix (NN × ((XX × JJ) × YY)) (NN × ((XX × JJ) × YY)) ℂ :=
  (1 : Matrix NN NN ℂ) ⊗ₖ Matrix.diagonal fun x : (XX × JJ) × YY =>
    if (charts.left.row x.1.2.2).2 = (charts.left.row x.2.1).2 then 1 else 0

/-- **The Gram matrix of the contraction**: `θ^* θ` tests the last letter of `S` against `a₁` and `a₂`
against the first letter of `S'`. -/
theorem thetaContract_gramColumn :
    (thetaContract (q := q) S₀ b b' S₁)ᴴ * thetaContract (q := q) S₀ b b' S₁ =
      Matrix.diagonal fun x : (XX × JJ) × YY =>
        (if strLast S₀ b x.1.1 = x.1.2.1 then 1 else 0) * (if x.1.2.2 = x.2.1 then 1 else 0) := by
  ext x x'
  rw [Matrix.mul_apply, ← Equiv.sum_comp (strAppendEquiv (S₀ ++ [b]) (b' :: S₁)).symm]
  rw [Finset.sum_eq_single (x.1.1, x.2)]
  · simp only [thetaContract, Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.apply_symm_apply,
      Matrix.diagonal_apply]
    obtain ⟨⟨u, a1, a2⟩, v⟩ := x
    obtain ⟨⟨u', a1', a2'⟩, v'⟩ := x'
    simp only [strLast]
    by_cases h1 : u = u' <;> by_cases h2 : v = v'
    · subst h1; subst h2
      by_cases h3 : (strAppendEquiv S₀ [b] u).2.1 = a1 <;> by_cases h4 : a2 = v.1 <;>
        by_cases h5 : (strAppendEquiv S₀ [b] u).2.1 = a1' <;> by_cases h6 : a2' = v.1 <;>
        simp_all [eq_comm]
    all_goals simp_all
  · rintro ⟨u, v⟩ _ hne
    simp only [thetaContract, Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.apply_symm_apply]
    have : ¬(u = x.1.1 ∧ v = x.2) := fun h => hne (Prod.ext h.1 h.2)
    by_cases h1 : u = x.1.1
    · have h2 : v ≠ x.2 := fun h => this ⟨h1, h⟩
      simp [h2]
    · simp [h1]
  · simp

/-- **`d^* d = E₁ E₂`**, the Gram matrix of the contraction `d = 1 ⊗ θ`. -/
theorem glueD_gramColumn :
    (glueDColumn M k S₀ b b' S₁)ᴴ * glueDColumn M k S₀ b b' S₁ = glueTest1Column M k S₀ b b' S₁ * glueTest2Column M k S₀ b b' S₁ := by
  rw [glueDColumn, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, thetaContract_gramColumn,
    glueTest1Column, glueTest2Column, ← mul_kronecker_mul, Matrix.one_mul, Matrix.diagonal_mul_diagonal]

/-- The product of the last two letters of `S A A`: `m : (S A A) ⊗ A → S A A`, `[a₂ = y]`. -/
def transferLastMulColumn : Matrix (XX × JJ) ((XX × JJ) × Fin q) ℂ :=
  leftMul (Y := XX) (leftMul (Y := Fin q) (coordinateCopy (C := Fin q))ᴴ)

theorem transferLastMul_homColumn :
    Carrier.Hom ((((mirrorKindCharts M).strCarrier (S₀ ++ [b])).tensor (M.AR.tensor M.AR)).tensor M.AR)
      (((mirrorKindCharts M).strCarrier (S₀ ++ [b])).tensor (M.AR.tensor M.AR)) (transferLastMulColumn S₀ b) :=
  hom_leftMul _ (hom_leftMul M.AR (AL_AL_rightActColumn M))

/-- The indicator of the last coordinate `a₂` of `S A A`. -/
def transferLastIndColumn (y : Fin q) : Matrix (XX × JJ) (XX × JJ) ℂ :=
  Matrix.diagonal fun z => if z.2.2 = y then 1 else 0

/-- The indicator of a fine class of columns at the last coordinate `a₂` of `S A A`. -/
def transferLastRowIndColumn (φ : pair.leftSupport) : Matrix (XX × JJ) (XX × JJ) ℂ :=
  Matrix.diagonal fun z => if (charts.left.row z.2.2).2 = φ then 1 else 0

theorem transferLastMul_insColColumn (y : Fin q) :
    transferLastMulColumn S₀ b * insCol (XX × JJ) y = transferLastIndColumn S₀ b y := by
  ext ⟨x, a1, a2⟩ ⟨x', a1', a2'⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single ((x', a1', a2'), y)]
  · simp only [transferLastMulColumn, leftMul, insCol, transferLastIndColumn, Matrix.of_apply, Matrix.conjTranspose_apply,
      coordinateCopy, Matrix.diagonal_apply]
    by_cases h1 : x = x' <;> by_cases h2 : a1 = a1' <;> by_cases h3 : a2 = a2' <;> by_cases h4 : a2 = y <;>
      simp [h1, h2, h3, h4, eq_comm]
  · rintro ⟨w, y'⟩ _ hne
    simp only [insCol, Matrix.of_apply]
    rw [if_neg (fun h => hne (Prod.ext h.1 h.2)), mul_zero]
  · simp

theorem sum_transferLastIndColumn (φ : pair.leftSupport) :
    ∑ y : Fin q, (if (charts.left.row y).2 = φ then (1 : ℂ) else 0) • transferLastIndColumn S₀ b y =
      transferLastRowIndColumn (charts := charts) S₀ b φ := by
  ext z z'
  simp only [Matrix.sum_apply, Matrix.smul_apply, transferLastIndColumn, transferLastRowIndColumn, Matrix.diagonal_apply,
    smul_eq_mul]
  by_cases h : z = z'
  · subst h; simp [Finset.sum_ite_eq']
  · simp [h]

/-- **(35b) at the entries for `S₀ b`**: `B D_y B = λ' H'_{col(y)} B` for every entry `B = B_{rsup c}`. -/
theorem block_lastInd_blockColumn (y : Fin q) (c : (OF).X false) :
    passageBlock (((mirrorKindCharts M).strCarrier (S₀ ++ [b])).pass false) charts.left.referenceClass c *
        lastInd S₀ b y * passageBlock (((mirrorKindCharts M).strCarrier (S₀ ++ [b])).pass false) charts.left.referenceClass c =
      lamRColumn pair • (lastRowIndColumn (charts := charts) S₀ b (charts.left.row y).2 *
        passageBlock (((mirrorKindCharts M).strCarrier (S₀ ++ [b])).pass false) charts.left.referenceClass c) := by
  rw [← strLastMul_insCol]
  refine (block_mul_insCol_block (F := OF) (fun _ : Fin 1 => false) 0 charts.left.referenceClass
    (strLastMul_homColumn M b S₀) y c).trans ?_
  simp only [strLastMul_insCol]
  rw [← sum_lastIndColumn, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Matrix.smul_mul, smul_smul]
  congr 1
  exact ALBlockRef_eqColumn M y' y

/-- **(35b) at the entries for `S₀ b A A`**: `B D_y B = λ H_{row(y)} B` at the last letter `a₂`. -/
theorem block_transferLastInd_blockColumn (y : Fin q) (c : (OF).X false) :
    passageBlock ((((mirrorKindCharts M).strCarrier (S₀ ++ [b])).tensor (M.AR.tensor M.AR)).pass false)
        charts.left.referenceClass c * transferLastIndColumn S₀ b y *
        passageBlock ((((mirrorKindCharts M).strCarrier (S₀ ++ [b])).tensor (M.AR.tensor M.AR)).pass false)
          charts.left.referenceClass c =
      lamRColumn pair • (transferLastRowIndColumn (charts := charts) S₀ b (charts.left.row y).2 *
        passageBlock ((((mirrorKindCharts M).strCarrier (S₀ ++ [b])).tensor (M.AR.tensor M.AR)).pass false)
          charts.left.referenceClass c) := by
  rw [← transferLastMul_insColColumn]
  refine (block_mul_insCol_block (F := OF) (fun _ : Fin 1 => false) 0 charts.left.referenceClass
    (transferLastMul_homColumn M S₀ b) y c).trans ?_
  simp only [transferLastMul_insColColumn]
  rw [← sum_transferLastIndColumn, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Matrix.smul_mul, smul_smul]
  congr 1
  exact ALBlockRef_eqColumn M y' y

/-- The indicator of the first letter of `S'`. -/
def firstIndColumn (y : Fin q) : Matrix YY YY ℂ := Matrix.diagonal fun v : YY => if v.1 = y then 1 else 0

/-- The indicator of the coordinate `a₁` of `𝒥`. -/
def jFirstIndColumn (y : Fin q) : Matrix JJ JJ ℂ := Matrix.diagonal fun j : JJ => if j.1 = y then 1 else 0

theorem test1_eq_sumColumn :
    (Matrix.diagonal fun x : (XX × JJ) × YY => if strLast S₀ b x.1.1 = x.1.2.1 then (1 : ℂ) else 0) =
      ∑ y : Fin q, (lastInd S₀ b y ⊗ₖ jFirstIndColumn y) ⊗ₖ (1 : Matrix YY YY ℂ) := by
  simp only [lastInd, jFirstIndColumn]
  rw [sum_diagonal_kron_one]
  congr 1
  funext u
  simp [Finset.sum_ite_eq', eq_comm]

theorem fine1_eq_sumColumn :
    (Matrix.diagonal fun x : (XX × JJ) × YY =>
        if (charts.left.row (strLast S₀ b x.1.1)).2 = (charts.left.row x.1.2.1).2 then (1 : ℂ) else 0) =
      ∑ y : Fin q, (lastRowIndColumn (charts := charts) S₀ b (charts.left.row y).2 ⊗ₖ jFirstIndColumn y) ⊗ₖ
        (1 : Matrix YY YY ℂ) := by
  simp only [lastRowIndColumn, jFirstIndColumn]
  rw [sum_diagonal_kron_one]
  congr 1
  funext u
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem fine1_eq_sum_classesColumn :
    (Matrix.diagonal fun x : (XX × JJ) × YY =>
        if (charts.left.row (strLast S₀ b x.1.1)).2 = (charts.left.row x.1.2.1).2 then (1 : ℂ) else 0) =
      ∑ φ : pair.leftSupport, (lastRowIndColumn (charts := charts) S₀ b φ ⊗ₖ
        (legColAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) ⊗ₖ (1 : Matrix YY YY ℂ) := by
  have e : ∀ φ : pair.leftSupport, legColAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ) =
      Matrix.diagonal fun j : JJ => if (charts.left.row j.1).2 = φ then 1 else 0 := by
    intro φ
    ext ⟨a, c⟩ ⟨a', c'⟩
    simp only [legColAction, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : a = a' <;> by_cases h2 : c = c' <;> simp [h1, h2]
  simp only [e, lastRowIndColumn]
  rw [sum_diagonal_kron_one]
  congr 1
  funext u
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h : (charts.left.row (strLast S₀ b u.1.1)).2 = (charts.left.row u.1.2.1).2
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem test2_eq_sumColumn :
    (Matrix.diagonal fun x : (XX × JJ) × YY => if x.1.2.2 = x.2.1 then (1 : ℂ) else 0) =
      ∑ y : Fin q, transferLastIndColumn S₀ b y ⊗ₖ firstIndColumn b' S₁ y := by
  simp only [transferLastIndColumn, firstIndColumn]
  rw [sum_diagonal_kron]
  congr 1
  funext u
  simp [Finset.sum_ite_eq', eq_comm]

theorem fine2_eq_sumColumn :
    (Matrix.diagonal fun x : (XX × JJ) × YY =>
        if (charts.left.row x.1.2.2).2 = (charts.left.row x.2.1).2 then (1 : ℂ) else 0) =
      ∑ y : Fin q, transferLastRowIndColumn (charts := charts) S₀ b (charts.left.row y).2 ⊗ₖ firstIndColumn b' S₁ y := by
  simp only [transferLastRowIndColumn, firstIndColumn]
  rw [sum_diagonal_kron]
  congr 1
  funext u
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem transferLastInd_eqColumn (y : Fin q) :
    transferLastIndColumn S₀ b y = (1 : Matrix XX XX ℂ) ⊗ₖ Matrix.diagonal fun j : JJ => if j.2 = y then 1 else 0 := by
  ext ⟨x, j⟩ ⟨x', j'⟩
  simp only [transferLastIndColumn, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : x = x' <;> by_cases h2 : j = j' <;> simp [h1, h2]

theorem transferLastRowInd_eqColumn (φ : pair.leftSupport) :
    transferLastRowIndColumn (charts := charts) S₀ b φ =
      (1 : Matrix XX XX ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legColAction (charts := charts) φ) := by
  ext ⟨x, a1, a2⟩ ⟨x', a1', a2'⟩
  simp only [transferLastRowIndColumn, legColAction, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases h1 : x = x' <;> by_cases h2 : a1 = a1' <;> by_cases h3 : a2 = a2' <;> simp [h1, h2, h3]

theorem fine2_eq_sum_classesColumn :
    (Matrix.diagonal fun x : (XX × JJ) × YY =>
        if (charts.left.row x.1.2.2).2 = (charts.left.row x.2.1).2 then (1 : ℂ) else 0) =
      ∑ φ : pair.leftSupport, transferLastRowIndColumn (charts := charts) S₀ b φ ⊗ₖ
        Matrix.diagonal (fun v : YY => if (charts.left.row v.1).2 = φ then 1 else 0) := by
  simp only [transferLastRowIndColumn]
  rw [sum_diagonal_kron]
  congr 1
  funext u
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h : (charts.left.row u.1.2.2).2 = (charts.left.row u.2.1).2
  · simp [h]
  · simp [h, Ne.symm h]

variable {M k S₀ b b' S₁} in
/-- **`F E₁ F = λ K₁ F`** (35b at the first junction). -/
theorem glueF_test1Column :
    glueFColumn M k r S₀ b b' S₁ * glueTest1Column M k S₀ b b' S₁ * glueFColumn M k r S₀ b b' S₁ =
      lamRColumn pair • (glueFine1Column M k S₀ b b' S₁ * glueFColumn M k r S₀ b b' S₁) := by
  rw [glueF_slotFormColumn, glueTest1Column, glueFine1Column, test1_eq_sumColumn, fine1_eq_sumColumn]
  refine slotForm_test_slotForm (F := OF) (listL k) r _ _ _ _ fun c => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  erw [block_lastInd_blockColumn M S₀ b y c]
  rw [Matrix.smul_kronecker, Matrix.smul_kronecker]

variable {M k S₀ b b' S₁} in
/-- **`G E₂ G = λ K₂ G`** (35b at the second junction). -/
theorem glueG_test2Column :
    glueGColumn M k r S₀ b b' S₁ * glueTest2Column M k S₀ b b' S₁ * glueGColumn M k r S₀ b b' S₁ =
      lamRColumn pair • (glueFine2Column M k S₀ b b' S₁ * glueGColumn M k r S₀ b b' S₁) := by
  rw [glueG_slotFormColumn, glueTest2Column, glueFine2Column, test2_eq_sumColumn, fine2_eq_sumColumn]
  refine slotForm_test_slotForm (F := OF) (listL k) r _ _ _ _ fun c => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  erw [block_transferLastInd_blockColumn M S₀ b y c]
  rw [Matrix.smul_kronecker]

theorem legColAction_blockComm_ALColumn (φ : pair.leftSupport) :
    BlockCommAll M.AR false (legColAction (charts := charts) φ) :=
  fun a c => legColAction_comm_AR M a c φ

variable {M k S₀ b b' S₁} in
/-- **`F E₂ = E₂ F`**: the second raw test is beside the cut after `S`. -/
theorem glueF_test2Column :
    glueFColumn M k r S₀ b b' S₁ * glueTest2Column M k S₀ b b' S₁ = glueTest2Column M k S₀ b b' S₁ * glueFColumn M k r S₀ b b' S₁ := by
  rw [glueF_slotFormColumn, glueTest2Column, test2_eq_sumColumn]
  refine slotForm_comm_test (F := OF) (listL k) r _ _ fun c => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [transferLastInd_eqColumn, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

variable {M k S₀ b b' S₁} in
/-- **`F K₂ = K₂ F`**. -/
theorem glueF_fine2Column :
    glueFColumn M k r S₀ b b' S₁ * glueFine2Column M k S₀ b b' S₁ = glueFine2Column M k S₀ b b' S₁ * glueFColumn M k r S₀ b b' S₁ := by
  rw [glueF_slotFormColumn, glueFine2Column, fine2_eq_sum_classesColumn]
  refine slotForm_comm_test (F := OF) (listL k) r _ _ fun c => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [transferLastRowInd_eqColumn, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

variable {M k S₀ b b' S₁} in
/-- **`F K₁ = K₁ F`**: the fine indicators of the last letter of `S` commute with the entries through `S`. -/
theorem glueF_fine1Column :
    glueFColumn M k r S₀ b b' S₁ * glueFine1Column M k S₀ b b' S₁ = glueFine1Column M k S₀ b b' S₁ * glueFColumn M k r S₀ b b' S₁ := by
  rw [glueF_slotFormColumn, glueFine1Column, fine1_eq_sum_classesColumn]
  refine slotForm_comm_test (F := OF) (listL k) r _ _ fun c => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  have h := lastRowInd_blockCommColumn M b φ S₀ charts.left.referenceClass c
  erw [h]

variable {M k S₀ b b' S₁} in
/-- **`G K₁ = K₁ G`**. -/
theorem glueG_fine1Column :
    glueGColumn M k r S₀ b b' S₁ * glueFine1Column M k S₀ b b' S₁ = glueFine1Column M k S₀ b b' S₁ * glueGColumn M k r S₀ b b' S₁ := by
  rw [glueG_slotFormColumn, glueFine1Column, fine1_eq_sum_classesColumn]
  refine slotForm_comm_test (F := OF) (listL k) r _ _ fun c => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  have h := (lastRowInd_blockCommColumn M b φ S₀).tensor ((legColAction_blockComm_ALColumn M φ).tensor
    (BlockCommAll.one M.AR false)) charts.left.referenceClass c
  erw [h]

variable {M k S₀ b b' S₁} in
/-- **`G K₂ = K₂ G`**. -/
theorem glueG_fine2Column :
    glueGColumn M k r S₀ b b' S₁ * glueFine2Column M k S₀ b b' S₁ = glueFine2Column M k S₀ b b' S₁ * glueGColumn M k r S₀ b b' S₁ := by
  rw [glueG_slotFormColumn, glueFine2Column, fine2_eq_sum_classesColumn]
  refine slotForm_comm_test (F := OF) (listL k) r _ _ fun c => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [transferLastRowInd_eqColumn, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  have h := (BlockCommAll.one ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) false).tensor
    ((BlockCommAll.one M.AR false).tensor (legColAction_blockComm_ALColumn M φ)) charts.left.referenceClass c
  erw [h]

end Corner

end SymPlGH.Paper.Section15Steps
