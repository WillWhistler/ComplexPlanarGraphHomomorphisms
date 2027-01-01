module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueCuts

/-!
# Section 15.11, Lemma 15.38 (7f): the tests at the two junctions of the glued string

On `𝒩 ⊗ S 𝒥 S'`, `S = S₀ b`, `𝒥 = A A`, `S' = b' S₁`, the raw tests `E₁ = [last of S = a₁]` and
`E₂ = [a₂ = first of S']` are the Gram matrix of the contraction `d = 1 ⊗ thetaContract`, `d^* d = E₁ E₂`.
The cut `F` after `S` compresses `E₁` to `λ` times the fine test `K₁ = [row(last of S) = row(a₁)]`, and the cut
`G` after `S 𝒥` compresses `E₂` to `λ K₂`, `K₂ = [row(a₂) = row(first of S')]` (35b at the two junctions).
The fine tests commute with both cuts, and `E₂` commutes with `F`.

* `slotForm_one_kron`, `one_kron_slotForm`, `slotForm_smul`: a factor `1 ⊗ T` beside `∑_c R_{γ(e_c)} ⊗ M_c`.
* `block_mul_insCol_block`: the entry form of (35b), `B (m ι_y) B = ∑_{y'} B^A_{y' y} (m ι_{y'}) B`.
* `BlockCommAll`, `lastRowInd_blockComm`: the fine indicators of the last letter commute with the entries.
* `glueTest1`, `glueTest2`, `glueFine1`, `glueFine2`; `thetaContract_gram`, `glueD_gram` (`d^* d = E₁ E₂`),
  `glueF_test1` (`F E₁ F = λ K₁ F`), `glueG_test2` (`G E₂ G = λ K₂ G`) and the commutations.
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

section Generic

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) (r : Fin N) (x0 : F.X (sort r))
  {Z A : Type} [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A]

theorem one_kron_slotForm (T : Matrix Z Z ℂ) (Mc : F.X (sort r) → Matrix Z Z ℂ) :
    ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ T) * slotForm sort r Mc = slotForm sort r fun c => T * Mc c := by
  simp only [slotForm, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem slotForm_one_kron (T : Matrix Z Z ℂ) (Mc : F.X (sort r) → Matrix Z Z ℂ) :
    slotForm sort r Mc * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ T) = slotForm sort r fun c => Mc c * T := by
  simp only [slotForm, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_kronecker_mul, Matrix.mul_one]

theorem slotForm_smul (a : ℂ) (Mc : F.X (sort r) → Matrix Z Z ℂ) :
    slotForm sort r (fun c => a • Mc c) = a • slotForm sort r Mc := by
  simp only [slotForm, Finset.smul_sum, Matrix.kronecker_smul]

/-- **A cut compresses a slot test entry by entry**: with `T` commuting with every `M_c`, and
`M_c T M_c = a T' M_c`, `S_M (1 ⊗ T) S_M = a (1 ⊗ T') S_M`. -/
theorem slotForm_test_slotForm (Mc : F.X (sort r) → Matrix Z Z ℂ) (T T' : Matrix Z Z ℂ) (a : ℂ)
    (h : ∀ c, Mc c * T * Mc c = a • (T' * Mc c)) :
    slotForm sort r Mc * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ T) * slotForm sort r Mc =
      a • (((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ T') * slotForm sort r Mc) := by
  rw [slotForm_one_kron, slotForm_mul, one_kron_slotForm, ← slotForm_smul]
  congr 1
  funext c
  exact h c

theorem slotForm_comm_test (Mc : F.X (sort r) → Matrix Z Z ℂ) (T : Matrix Z Z ℂ)
    (h : ∀ c, Mc c * T = T * Mc c) :
    slotForm sort r Mc * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ T) =
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ T) * slotForm sort r Mc := by
  rw [slotForm_one_kron, one_kron_slotForm]
  congr 1
  funext c
  exact h c

/-- **(35b) entry by entry**: for a natural product `m : Z ⊗ A → Z`,
`B_{x₀ c} (m ι_y) B_{x₀ c} = ∑_{y'} B^A_{y' y} (m ι_{y'}) B_{x₀ c}`. -/
theorem block_mul_insCol_block {PZ : F.Carrier Z} {PA : F.Carrier A} {m : Matrix Z (Z × A) ℂ}
    (hm : Carrier.Hom (PZ.tensor PA) PZ m) (y : A) (c : F.X (sort r)) :
    passageBlock (PZ.pass (sort r)) x0 c * (m * insCol Z y) * passageBlock (PZ.pass (sort r)) x0 c =
      ∑ y', passageBlock (PA.pass (sort r)) x0 x0 y' y • (m * insCol Z y' * passageBlock (PZ.pass (sort r)) x0 c) := by
  have h1 := hm (sort r) x0 c
  rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage] at h1
  have hc : ∀ h, passageBlock (PZ.pass (sort r)) h c * passageBlock (PZ.pass (sort r)) x0 c =
      if h = x0 then passageBlock (PZ.pass (sort r)) x0 c else 0 := by
    intro h
    rw [(PZ.magic (sort r)).columnProduct c h x0]
    split_ifs with e
    · subst e; rfl
    · rfl
  calc passageBlock (PZ.pass (sort r)) x0 c * (m * insCol Z y) * passageBlock (PZ.pass (sort r)) x0 c
      = m * (∑ h, passageBlock (PZ.pass (sort r)) h c ⊗ₖ passageBlock (PA.pass (sort r)) x0 h) * insCol Z y *
          passageBlock (PZ.pass (sort r)) x0 c := by
        rw [← Matrix.mul_assoc, h1]
    _ = m * (∑ h, ∑ y', passageBlock (PA.pass (sort r)) x0 h y' y •
          (insCol Z y' * (passageBlock (PZ.pass (sort r)) h c * passageBlock (PZ.pass (sort r)) x0 c))) := by
        rw [Matrix.mul_assoc m, Matrix.mul_assoc m, Matrix.sum_mul, Matrix.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [kron_mul_insCol, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_assoc]
    _ = _ := by
        simp only [hc]
        rw [Finset.sum_eq_single x0]
        · rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [if_pos rfl, Matrix.mul_smul, Matrix.mul_assoc]
        · intro h _ hh
          simp [hh]
        · simp

/-- A matrix commuting with every entry of the passage of a code through a carrier. -/
def BlockCommAll (P : F.Carrier Z) (s : Bool) (T : Matrix Z Z ℂ) : Prop :=
  ∀ a c : F.X s, passageBlock (P.pass s) a c * T = T * passageBlock (P.pass s) a c

theorem BlockCommAll.one (P : F.Carrier Z) (s : Bool) : BlockCommAll P s 1 := fun _ _ => by
  rw [Matrix.mul_one, Matrix.one_mul]

theorem BlockCommAll.tensor {P : F.Carrier Z} {Q : F.Carrier A} {s : Bool} {T : Matrix Z Z ℂ}
    {T' : Matrix A A ℂ} (h : BlockCommAll P s T) (h' : BlockCommAll Q s T') :
    BlockCommAll (P.tensor Q) s (T ⊗ₖ T') := fun a c => by
  rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, h, h']

theorem BlockCommAll.sum {ι : Type} [Fintype ι] {P : F.Carrier Z} {s : Bool} {T : ι → Matrix Z Z ℂ}
    (h : ∀ i, BlockCommAll P s (T i)) : BlockCommAll P s (∑ i, T i) := fun a c => by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => h i a c

theorem kronecker_sum_left_gen {ι A B C E : Type} [Fintype ι] (N : ι → Matrix A B ℂ) (M : Matrix C E ℂ) :
    (∑ i, N i) ⊗ₖ M = ∑ i, N i ⊗ₖ M := by
  ext a b
  simp [Matrix.sum_apply, Finset.sum_mul]

theorem sum_diagonal_kron {ι V W : Type} [Fintype ι] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (f : ι → V → ℂ) (g : ι → W → ℂ) :
    ∑ y, Matrix.diagonal (f y) ⊗ₖ Matrix.diagonal (g y) = Matrix.diagonal fun u : V × W => ∑ y, f y u.1 * g y u.2 := by
  ext u u'
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
  by_cases h : u = u'
  · subst h; simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases h1 : u.1 = u'.1
    · have h2 : u.2 ≠ u'.2 := fun h2 => h (Prod.ext h1 h2)
      simp [h2]
    · simp [h1]

theorem sum_diagonal_kron_one {ι V W U : Type} [Fintype ι] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype U] [DecidableEq U] (f : ι → V → ℂ) (g : ι → W → ℂ) :
    ∑ y, (Matrix.diagonal (f y) ⊗ₖ Matrix.diagonal (g y)) ⊗ₖ (1 : Matrix U U ℂ) =
      Matrix.diagonal fun u : (V × W) × U => ∑ y, f y u.1.1 * g y u.1.2 := by
  rw [← kronecker_sum_left_gen, sum_diagonal_kron, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  congr 1
  funext u
  simp


end Generic

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)
  (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

set_option quotPrecheck false
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "NN" => (outerCodeFamily _ _ M.hL M.hR).Tup (listR k)
local notation "XX" => strType q (S₀ ++ [b])
local notation "YY" => strType q (b' :: S₁)
local notation "JJ" => Fin q × Fin q
local notation "rowR" => fun x : Fin q => (charts.right.row x).2

/-- **The fine indicators of the last letter commute with the entries of the passage** through `S₀ b`. -/
theorem lastRowInd_blockComm (φ : pair.rightSupport) : ∀ S₀ : List Bool,
    BlockCommAll ((shoreKindCharts M).strCarrier (S₀ ++ [b])) true (lastRowInd (charts := charts) S₀ b φ)
  | [] => by
    have e : lastRowInd (charts := charts) [] b φ = legRowAction (charts := charts) φ ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
      ext ⟨y, u⟩ ⟨y', u'⟩
      cases u; cases u'
      change Matrix.diagonal (fun z : Fin q × Unit => if (charts.right.row z.1).2 = φ then (1 : ℂ) else 0) (y, ()) (y', ()) =
        Matrix.diagonal (fun x : Fin q => if (charts.right.row x).2 = φ then (1 : ℂ) else 0) y y' * 1
      by_cases h : y = y'
      · subst h; simp
      · simp [Matrix.diagonal_apply, h]
    have hb : BlockCommAll ((shoreKindCharts M).legCarrier b) true (legRowAction (charts := charts) φ) := by
      intro a c
      cases b
      · exact legRowAction_comm_Lv M a c φ
      · exact legRowAction_comm_L1 M a c φ
    have h := hb.tensor (BlockCommAll.one (Carrier.unitC (OF)) true)
    intro a c
    rw [e]
    exact h a c
  | a :: S₀ => by
    have e : lastRowInd (charts := charts) (a :: S₀) b φ =
        (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ lastRowInd (charts := charts) S₀ b φ := by
      ext ⟨y, z⟩ ⟨y', z'⟩
      change Matrix.diagonal (fun w : Fin q × strType q (S₀ ++ [b]) =>
          if (charts.right.row (strLast S₀ b w.2)).2 = φ then (1 : ℂ) else 0) (y, z) (y', z') =
        (1 : Matrix (Fin q) (Fin q) ℂ) y y' * lastRowInd (charts := charts) S₀ b φ z z'
      simp only [lastRowInd, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h1 : y = y' <;> by_cases h2 : z = z' <;> simp [h1, h2]
    have h := (BlockCommAll.one ((shoreKindCharts M).legCarrier a) true).tensor (lastRowInd_blockComm φ S₀)
    intro a' c
    rw [e]
    exact h a' c

/-- **The raw test `E₁` at the first junction**: the last letter of `S` equals `a₁`. -/
def glueTest1 : Matrix (NN × ((XX × JJ) × YY)) (NN × ((XX × JJ) × YY)) ℂ :=
  (1 : Matrix NN NN ℂ) ⊗ₖ Matrix.diagonal fun x : (XX × JJ) × YY => if strLast S₀ b x.1.1 = x.1.2.1 then 1 else 0

/-- **The raw test `E₂` at the second junction**: `a₂` equals the first letter of `S'`. -/
def glueTest2 : Matrix (NN × ((XX × JJ) × YY)) (NN × ((XX × JJ) × YY)) ℂ :=
  (1 : Matrix NN NN ℂ) ⊗ₖ Matrix.diagonal fun x : (XX × JJ) × YY => if x.1.2.2 = x.2.1 then 1 else 0

/-- **The fine test `K₁` at the first junction**: the fine classes of rows of the last letter of `S` and of
`a₁` agree. -/
def glueFine1 : Matrix (NN × ((XX × JJ) × YY)) (NN × ((XX × JJ) × YY)) ℂ :=
  (1 : Matrix NN NN ℂ) ⊗ₖ Matrix.diagonal fun x : (XX × JJ) × YY =>
    if (charts.right.row (strLast S₀ b x.1.1)).2 = (charts.right.row x.1.2.1).2 then 1 else 0

/-- **The fine test `K₂` at the second junction**: the fine classes of rows of `a₂` and of the first letter
of `S'` agree. -/
def glueFine2 : Matrix (NN × ((XX × JJ) × YY)) (NN × ((XX × JJ) × YY)) ℂ :=
  (1 : Matrix NN NN ℂ) ⊗ₖ Matrix.diagonal fun x : (XX × JJ) × YY =>
    if (charts.right.row x.1.2.2).2 = (charts.right.row x.2.1).2 then 1 else 0

/-- **The Gram matrix of the contraction**: `θ^* θ` tests the last letter of `S` against `a₁` and `a₂`
against the first letter of `S'`. -/
theorem thetaContract_gram :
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
theorem glueD_gram :
    (glueD M k S₀ b b' S₁)ᴴ * glueD M k S₀ b b' S₁ = glueTest1 M k S₀ b b' S₁ * glueTest2 M k S₀ b b' S₁ := by
  rw [glueD, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, thetaContract_gram,
    glueTest1, glueTest2, ← mul_kronecker_mul, Matrix.one_mul, Matrix.diagonal_mul_diagonal]

/-- The product of the last two letters of `S A A`: `m : (S A A) ⊗ A → S A A`, `[a₂ = y]`. -/
def transferLastMul : Matrix (XX × JJ) ((XX × JJ) × Fin q) ℂ :=
  leftMul (Y := XX) (leftMul (Y := Fin q) (coordinateCopy (C := Fin q))ᴴ)

theorem transferLastMul_hom :
    Carrier.Hom ((((shoreKindCharts M).strCarrier (S₀ ++ [b])).tensor (M.AL.tensor M.AL)).tensor M.AL)
      (((shoreKindCharts M).strCarrier (S₀ ++ [b])).tensor (M.AL.tensor M.AL)) (transferLastMul S₀ b) :=
  hom_leftMul _ (hom_leftMul M.AL (AL_AL_rightAct M))

/-- The indicator of the last coordinate `a₂` of `S A A`. -/
def transferLastInd (y : Fin q) : Matrix (XX × JJ) (XX × JJ) ℂ :=
  Matrix.diagonal fun z => if z.2.2 = y then 1 else 0

/-- The indicator of a fine class of rows at the last coordinate `a₂` of `S A A`. -/
def transferLastRowInd (φ : pair.rightSupport) : Matrix (XX × JJ) (XX × JJ) ℂ :=
  Matrix.diagonal fun z => if (charts.right.row z.2.2).2 = φ then 1 else 0

theorem transferLastMul_insCol (y : Fin q) :
    transferLastMul S₀ b * insCol (XX × JJ) y = transferLastInd S₀ b y := by
  ext ⟨x, a1, a2⟩ ⟨x', a1', a2'⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single ((x', a1', a2'), y)]
  · simp only [transferLastMul, leftMul, insCol, transferLastInd, Matrix.of_apply, Matrix.conjTranspose_apply,
      coordinateCopy, Matrix.diagonal_apply]
    by_cases h1 : x = x' <;> by_cases h2 : a1 = a1' <;> by_cases h3 : a2 = a2' <;> by_cases h4 : a2 = y <;>
      simp [h1, h2, h3, h4, eq_comm]
  · rintro ⟨w, y'⟩ _ hne
    simp only [insCol, Matrix.of_apply]
    rw [if_neg (fun h => hne (Prod.ext h.1 h.2)), mul_zero]
  · simp

theorem sum_transferLastInd (φ : pair.rightSupport) :
    ∑ y : Fin q, (if (charts.right.row y).2 = φ then (1 : ℂ) else 0) • transferLastInd S₀ b y =
      transferLastRowInd (charts := charts) S₀ b φ := by
  ext z z'
  simp only [Matrix.sum_apply, Matrix.smul_apply, transferLastInd, transferLastRowInd, Matrix.diagonal_apply,
    smul_eq_mul]
  by_cases h : z = z'
  · subst h; simp [Finset.sum_ite_eq']
  · simp [h]

/-- **(35b) at the entries for `S₀ b`**: `B D_y B = λ H_{row(y)} B` for every entry `B = B_{csup c}`. -/
theorem block_lastInd_block (y : Fin q) (c : (OF).X true) :
    passageBlock (((shoreKindCharts M).strCarrier (S₀ ++ [b])).pass true) charts.right.referenceClass c *
        lastInd S₀ b y * passageBlock (((shoreKindCharts M).strCarrier (S₀ ++ [b])).pass true) charts.right.referenceClass c =
      lamR pair • (lastRowInd (charts := charts) S₀ b (charts.right.row y).2 *
        passageBlock (((shoreKindCharts M).strCarrier (S₀ ++ [b])).pass true) charts.right.referenceClass c) := by
  rw [← strLastMul_insCol]
  refine (block_mul_insCol_block (F := OF) (fun _ : Fin 1 => true) 0 charts.right.referenceClass
    (strLastMul_hom M b S₀) y c).trans ?_
  simp only [strLastMul_insCol]
  rw [← sum_lastInd, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Matrix.smul_mul, smul_smul]
  congr 1
  exact ALBlockRef_eq M y' y

/-- **(35b) at the entries for `S₀ b A A`**: `B D_y B = λ H_{row(y)} B` at the last letter `a₂`. -/
theorem block_transferLastInd_block (y : Fin q) (c : (OF).X true) :
    passageBlock ((((shoreKindCharts M).strCarrier (S₀ ++ [b])).tensor (M.AL.tensor M.AL)).pass true)
        charts.right.referenceClass c * transferLastInd S₀ b y *
        passageBlock ((((shoreKindCharts M).strCarrier (S₀ ++ [b])).tensor (M.AL.tensor M.AL)).pass true)
          charts.right.referenceClass c =
      lamR pair • (transferLastRowInd (charts := charts) S₀ b (charts.right.row y).2 *
        passageBlock ((((shoreKindCharts M).strCarrier (S₀ ++ [b])).tensor (M.AL.tensor M.AL)).pass true)
          charts.right.referenceClass c) := by
  rw [← transferLastMul_insCol]
  refine (block_mul_insCol_block (F := OF) (fun _ : Fin 1 => true) 0 charts.right.referenceClass
    (transferLastMul_hom M S₀ b) y c).trans ?_
  simp only [transferLastMul_insCol]
  rw [← sum_transferLastInd, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Matrix.smul_mul, smul_smul]
  congr 1
  exact ALBlockRef_eq M y' y

/-- The indicator of the first letter of `S'`. -/
def firstInd (y : Fin q) : Matrix YY YY ℂ := Matrix.diagonal fun v : YY => if v.1 = y then 1 else 0

/-- The indicator of the coordinate `a₁` of `𝒥`. -/
def jFirstInd (y : Fin q) : Matrix JJ JJ ℂ := Matrix.diagonal fun j : JJ => if j.1 = y then 1 else 0

theorem test1_eq_sum :
    (Matrix.diagonal fun x : (XX × JJ) × YY => if strLast S₀ b x.1.1 = x.1.2.1 then (1 : ℂ) else 0) =
      ∑ y : Fin q, (lastInd S₀ b y ⊗ₖ jFirstInd y) ⊗ₖ (1 : Matrix YY YY ℂ) := by
  simp only [lastInd, jFirstInd]
  rw [sum_diagonal_kron_one]
  congr 1
  funext u
  simp [Finset.sum_ite_eq', eq_comm]

theorem fine1_eq_sum :
    (Matrix.diagonal fun x : (XX × JJ) × YY =>
        if (charts.right.row (strLast S₀ b x.1.1)).2 = (charts.right.row x.1.2.1).2 then (1 : ℂ) else 0) =
      ∑ y : Fin q, (lastRowInd (charts := charts) S₀ b (charts.right.row y).2 ⊗ₖ jFirstInd y) ⊗ₖ
        (1 : Matrix YY YY ℂ) := by
  simp only [lastRowInd, jFirstInd]
  rw [sum_diagonal_kron_one]
  congr 1
  funext u
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem fine1_eq_sum_classes :
    (Matrix.diagonal fun x : (XX × JJ) × YY =>
        if (charts.right.row (strLast S₀ b x.1.1)).2 = (charts.right.row x.1.2.1).2 then (1 : ℂ) else 0) =
      ∑ φ : pair.rightSupport, (lastRowInd (charts := charts) S₀ b φ ⊗ₖ
        (legRowAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) ⊗ₖ (1 : Matrix YY YY ℂ) := by
  have e : ∀ φ : pair.rightSupport, legRowAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ) =
      Matrix.diagonal fun j : JJ => if (charts.right.row j.1).2 = φ then 1 else 0 := by
    intro φ
    ext ⟨a, c⟩ ⟨a', c'⟩
    simp only [legRowAction, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : a = a' <;> by_cases h2 : c = c' <;> simp [h1, h2]
  simp only [e, lastRowInd]
  rw [sum_diagonal_kron_one]
  congr 1
  funext u
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h : (charts.right.row (strLast S₀ b u.1.1)).2 = (charts.right.row u.1.2.1).2
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem test2_eq_sum :
    (Matrix.diagonal fun x : (XX × JJ) × YY => if x.1.2.2 = x.2.1 then (1 : ℂ) else 0) =
      ∑ y : Fin q, transferLastInd S₀ b y ⊗ₖ firstInd b' S₁ y := by
  simp only [transferLastInd, firstInd]
  rw [sum_diagonal_kron]
  congr 1
  funext u
  simp [Finset.sum_ite_eq', eq_comm]

theorem fine2_eq_sum :
    (Matrix.diagonal fun x : (XX × JJ) × YY =>
        if (charts.right.row x.1.2.2).2 = (charts.right.row x.2.1).2 then (1 : ℂ) else 0) =
      ∑ y : Fin q, transferLastRowInd (charts := charts) S₀ b (charts.right.row y).2 ⊗ₖ firstInd b' S₁ y := by
  simp only [transferLastRowInd, firstInd]
  rw [sum_diagonal_kron]
  congr 1
  funext u
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem transferLastInd_eq (y : Fin q) :
    transferLastInd S₀ b y = (1 : Matrix XX XX ℂ) ⊗ₖ Matrix.diagonal fun j : JJ => if j.2 = y then 1 else 0 := by
  ext ⟨x, j⟩ ⟨x', j'⟩
  simp only [transferLastInd, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : x = x' <;> by_cases h2 : j = j' <;> simp [h1, h2]

theorem transferLastRowInd_eq (φ : pair.rightSupport) :
    transferLastRowInd (charts := charts) S₀ b φ =
      (1 : Matrix XX XX ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legRowAction (charts := charts) φ) := by
  ext ⟨x, a1, a2⟩ ⟨x', a1', a2'⟩
  simp only [transferLastRowInd, legRowAction, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases h1 : x = x' <;> by_cases h2 : a1 = a1' <;> by_cases h3 : a2 = a2' <;> simp [h1, h2, h3]

theorem fine2_eq_sum_classes :
    (Matrix.diagonal fun x : (XX × JJ) × YY =>
        if (charts.right.row x.1.2.2).2 = (charts.right.row x.2.1).2 then (1 : ℂ) else 0) =
      ∑ φ : pair.rightSupport, transferLastRowInd (charts := charts) S₀ b φ ⊗ₖ
        Matrix.diagonal (fun v : YY => if (charts.right.row v.1).2 = φ then 1 else 0) := by
  simp only [transferLastRowInd]
  rw [sum_diagonal_kron]
  congr 1
  funext u
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h : (charts.right.row u.1.2.2).2 = (charts.right.row u.2.1).2
  · simp [h]
  · simp [h, Ne.symm h]

variable {M k S₀ b b' S₁} in
/-- **`F E₁ F = λ K₁ F`** (35b at the first junction). -/
theorem glueF_test1 :
    glueF M k r S₀ b b' S₁ * glueTest1 M k S₀ b b' S₁ * glueF M k r S₀ b b' S₁ =
      lamR pair • (glueFine1 M k S₀ b b' S₁ * glueF M k r S₀ b b' S₁) := by
  rw [glueF_slotForm, glueTest1, glueFine1, test1_eq_sum, fine1_eq_sum]
  refine slotForm_test_slotForm (F := OF) (listR k) r _ _ _ _ fun c => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  erw [block_lastInd_block M S₀ b y c]
  rw [Matrix.smul_kronecker, Matrix.smul_kronecker]

variable {M k S₀ b b' S₁} in
/-- **`G E₂ G = λ K₂ G`** (35b at the second junction). -/
theorem glueG_test2 :
    glueG M k r S₀ b b' S₁ * glueTest2 M k S₀ b b' S₁ * glueG M k r S₀ b b' S₁ =
      lamR pair • (glueFine2 M k S₀ b b' S₁ * glueG M k r S₀ b b' S₁) := by
  rw [glueG_slotForm, glueTest2, glueFine2, test2_eq_sum, fine2_eq_sum]
  refine slotForm_test_slotForm (F := OF) (listR k) r _ _ _ _ fun c => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  erw [block_transferLastInd_block M S₀ b y c]
  rw [Matrix.smul_kronecker]

theorem legRowAction_blockComm_AL (φ : pair.rightSupport) :
    BlockCommAll M.AL true (legRowAction (charts := charts) φ) :=
  fun a c => legRowAction_comm_AL M a c φ

variable {M k S₀ b b' S₁} in
/-- **`F E₂ = E₂ F`**: the second raw test is beside the cut after `S`. -/
theorem glueF_test2 :
    glueF M k r S₀ b b' S₁ * glueTest2 M k S₀ b b' S₁ = glueTest2 M k S₀ b b' S₁ * glueF M k r S₀ b b' S₁ := by
  rw [glueF_slotForm, glueTest2, test2_eq_sum]
  refine slotForm_comm_test (F := OF) (listR k) r _ _ fun c => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [transferLastInd_eq, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

variable {M k S₀ b b' S₁} in
/-- **`F K₂ = K₂ F`**. -/
theorem glueF_fine2 :
    glueF M k r S₀ b b' S₁ * glueFine2 M k S₀ b b' S₁ = glueFine2 M k S₀ b b' S₁ * glueF M k r S₀ b b' S₁ := by
  rw [glueF_slotForm, glueFine2, fine2_eq_sum_classes]
  refine slotForm_comm_test (F := OF) (listR k) r _ _ fun c => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [transferLastRowInd_eq, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

variable {M k S₀ b b' S₁} in
/-- **`F K₁ = K₁ F`**: the fine indicators of the last letter of `S` commute with the entries through `S`. -/
theorem glueF_fine1 :
    glueF M k r S₀ b b' S₁ * glueFine1 M k S₀ b b' S₁ = glueFine1 M k S₀ b b' S₁ * glueF M k r S₀ b b' S₁ := by
  rw [glueF_slotForm, glueFine1, fine1_eq_sum_classes]
  refine slotForm_comm_test (F := OF) (listR k) r _ _ fun c => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  have h := lastRowInd_blockComm M b φ S₀ charts.right.referenceClass c
  erw [h]

variable {M k S₀ b b' S₁} in
/-- **`G K₁ = K₁ G`**. -/
theorem glueG_fine1 :
    glueG M k r S₀ b b' S₁ * glueFine1 M k S₀ b b' S₁ = glueFine1 M k S₀ b b' S₁ * glueG M k r S₀ b b' S₁ := by
  rw [glueG_slotForm, glueFine1, fine1_eq_sum_classes]
  refine slotForm_comm_test (F := OF) (listR k) r _ _ fun c => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  have h := (lastRowInd_blockComm M b φ S₀).tensor ((legRowAction_blockComm_AL M φ).tensor
    (BlockCommAll.one M.AL true)) charts.right.referenceClass c
  erw [h]

variable {M k S₀ b b' S₁} in
/-- **`G K₂ = K₂ G`**. -/
theorem glueG_fine2 :
    glueG M k r S₀ b b' S₁ * glueFine2 M k S₀ b b' S₁ = glueFine2 M k S₀ b b' S₁ * glueG M k r S₀ b b' S₁ := by
  rw [glueG_slotForm, glueFine2, fine2_eq_sum_classes]
  refine slotForm_comm_test (F := OF) (listR k) r _ _ fun c => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [transferLastRowInd_eq, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  have h := (BlockCommAll.one ((shoreKindCharts M).strCarrier (S₀ ++ [b])) true).tensor
    ((BlockCommAll.one M.AL true).tensor (legRowAction_blockComm_AL M φ)) charts.right.referenceClass c
  erw [h]

end Corner

end SymPlGH.Paper.Section15Steps
