module

public import SymPlGH.Paper.Section15StepsListFullPlaces
public import SymPlGH.Paper.Section15StepsLiftsPlaces
public import SymPlGH.Paper.Section15StepsLiftsBalance
public import SymPlGH.Evaluation.Frames.CompressTensor
public import SymPlGH.Evaluation.Frames.FrameAppendRight

/-!
# Section 15.11, Lemmas 15.40 and 15.43: the cancellation of a leg by a partial trace

With lists adjoined, the place `p_c` cuts the legs `M = l(p_c)(𝒩 ⊗ V)` and `H = r(p_c)(𝒩 ⊗ Vᵛ)`.
Tracing out the leg of the product over `𝒩` of `M` with a left module `B` gives `m 1_B`, by the
fullness of the places (Lemma 15.40, first part) and the counit law of `m^*(1)`; the same holds for a
right module and `H`.

* `trace_listLeft_single`: `Tr L(e_a) = 1` for every basis element of the list algebra.
* `framePassage_tensor_apply`, `framePassage_single`, `adjRight_single`: the passage through the
  string of one letter is the passage through the leg.
* `ptrL`, `ptrR`: the partial traces over a left and over a right factor.
* `ptrL_balance`: `∂_A[(P ⊗ 1) bal(r_A, l_B)] = m 1_B` when `Tr(P r_A(e_a)) = m` for every `a`;
  `ptrR_balance`, the mirror statement.
* `legM_trace_shore`, `legH_trace_shore`: these traces at the matrices of the shores, with
  `m = |S| |T| / q`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Opened SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The trace of a basis element of the list algebra -/

section Diag

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- `∑_z m(z; a, z) = 1` for every tuple `a`. -/
theorem frameMul_diag_sum : ∀ {N : ℕ} (sort : Fin N → σ) (a : F.Tup sort),
    ∑ z, F.frameMul sort z (a, z) = 1
  | 0, sort, a => by
    have : Unique (F.Tup sort) := ⟨⟨a⟩, fun c => funext fun i => i.elim0⟩
    simp [frameMul_zero]
  | N + 1, sort, a => by
    have ih := frameMul_diag_sum (fun i : Fin N => sort i.succ)
    rw [F.sum_tup_succ sort]
    simp only [frameMul_succ, Fin.cons_zero, Fin.tail_cons, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ih, mul_one]
    have hc := CodeFamily.cableBlocks_colSum_of (fun i : Fin N => F.cross (sort i.succ) (sort 0))
      (fun i => (F.magic _ _).columnSum) (Fin.tail a)
    have hdiag := congrFun (congrFun hc (a 0)) (a 0)
    simpa only [CodeFamily.headCross, Matrix.sum_apply, Matrix.one_apply_eq] using hdiag

/-- **`Tr L(e_a) = 1`** for every basis element of the list algebra. -/
theorem trace_listLeft_single {N : ℕ} (sort : Fin N → σ) (a : F.Tup sort) :
    (listLeft F sort (Pi.single a 1)).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, listLeft, leftMulM, Matrix.of_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact frameMul_diag_sum F sort a

end Diag

/-! ### The string of one letter -/

section Single

variable {F : CodeFamily Bool} {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The passage through a tensor carrier**, in coordinates: through the first factor, then through
the second. -/
theorem framePassage_tensor_apply {N : ℕ} (sort : Fin N → Bool) (P : F.Carrier Y) (Q : F.Carrier Z)
    (y : Y) (z : Z) (A C : F.Tup sort) (y' : Y) (z' : Z) :
    F.framePassage (P.tensor Q) sort ((y, z), A) (C, (y', z')) =
      ∑ H : F.Tup sort, F.framePassage P sort (y, H) (C, y') * F.framePassage Q sort (z, A) (H, z') := by
  have e : passageBlock (F.framePassage (P.tensor Q) sort) A C =
      ∑ H : F.Tup sort, passageBlock (F.framePassage P sort) H C ⊗ₖ
        passageBlock (F.framePassage Q sort) A H := by
    simp only [framePassage, passageBlock_cablePass, cableBlocks, Carrier.tensor_pass,
      passageBlock_successiveCarrierPassage]
    rw [ofFn_prod_sum (fun i h => passageBlock (P.pass (sort i)) h (C i) ⊗ₖ
      passageBlock (Q.pass (sort i)) (A i) h)]
    exact Finset.sum_congr rfl fun H _ => ofFn_prod_kronecker _ _
  have e2 := congrFun (congrFun e (y, z)) (y', z')
  simpa only [Matrix.sum_apply, Matrix.kroneckerMap_apply, passageBlock] using e2

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {q : ℕ} (K : KindCharts R F q)
  {N : ℕ} (sort : Fin N → Bool)

/-- **The passage through the string of one letter is the passage through the leg.** -/
theorem framePassage_single (b : Bool) (x : Fin q) (u : Unit) (A C : F.Tup sort) (x' : Fin q) (u' : Unit) :
    F.framePassage (K.strCarrier [b]) sort ((x, u), A) (C, (x', u')) =
      F.framePassage (K.legCarrier b) sort (x, A) (C, x') := by
  change F.framePassage ((K.legCarrier b).tensor (CodeFamily.Carrier.unitC F)) sort ((x, u), A) (C, (x', u')) = _
  rw [framePassage_tensor_apply]
  have hu : ∀ H : F.Tup sort, F.framePassage (CodeFamily.Carrier.unitC F) sort (u, A) (H, u') =
      if A = H then 1 else 0 := by
    intro H
    change cableBlocks (fun i => (CodeFamily.Carrier.unitC F).pass (sort i)) A H u u' = _
    rw [cableBlocks_unitC]
    split_ifs <;> simp
  simp only [hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The right action on the string of one letter is the right action on the leg.** -/
theorem adjRight_single (b : Bool) (η : F.Tup sort → ℂ) (g : F.Tup sort) (x : Fin q) (u : Unit)
    (g' : F.Tup sort) (x' : Fin q) (u' : Unit) :
    adjRight F sort (K.strCarrier [b]) η (g, (x, u)) (g', (x', u')) =
      adjRight F sort (K.legCarrier b) η (g, x) (g', x') := by
  simp only [adjRight, rightActM, Matrix.of_apply, Matrix.conjTranspose_apply, framePassage_single]

/-- A sum over the string of one letter is a sum over the leg. -/
theorem sum_strSingle (b : Bool) (f : strType q [b] → ℂ) : ∑ t, f t = ∑ x : Fin q, f (x, ()) :=
  Fintype.sum_equiv (Equiv.prodPUnit (Fin q) : strType q [b] ≃ Fin q) _ _ fun t => by
    obtain ⟨x, ⟨⟩⟩ := t; rfl

/-- The trace of `l(p) r(k)` on the string of one letter is the trace on the leg. -/
theorem trace_single (b : Bool) (p k : F.Tup sort → ℂ) :
    (adjLeft (Y := strType q [b]) F sort p * adjRight F sort (K.strCarrier [b]) k).trace =
      (adjLeft (Y := Fin q) F sort p * adjRight F sort (K.legCarrier b) k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, adjLeft,
    Matrix.kroneckerMap_apply, Matrix.one_apply, sum_strSingle (q := q) b]
  simp only [adjRight_single]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun x' _ => ?_
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (congrArg Prod.fst h1) h2
  · exact absurd (by rw [h2]) h1
  · rfl

/-- The trace of `r(p) l(k)` on the string of one letter is the trace on the leg. -/
theorem trace_single' (b : Bool) (p k : F.Tup sort → ℂ) :
    (adjRight F sort (K.strCarrier [b]) p * adjLeft (Y := strType q [b]) F sort k).trace =
      (adjRight F sort (K.legCarrier b) p * adjLeft (Y := Fin q) F sort k).trace := by
  rw [Matrix.trace_mul_comm, trace_single, Matrix.trace_mul_comm]

end Single

/-! ### Partial traces -/

section Partial

variable {A H X X' : Type} [Fintype A] [Fintype H]

/-- **The partial trace over a left factor.** -/
def ptrL (W : Matrix (A × X) (A × X') ℂ) : Matrix X X' ℂ := Matrix.of fun i j => ∑ a, W (a, i) (a, j)

/-- **The partial trace over a right factor.** -/
def ptrR (W : Matrix (X × H) (X' × H) ℂ) : Matrix X X' ℂ := Matrix.of fun i j => ∑ h, W (i, h) (j, h)

theorem ptrL_kron (U : Matrix A A ℂ) (V : Matrix X X' ℂ) : ptrL (U ⊗ₖ V) = U.trace • V := by
  ext i j
  simp [ptrL, Matrix.trace, Finset.sum_mul]

theorem ptrR_kron (U : Matrix X X' ℂ) (V : Matrix H H ℂ) : ptrR (U ⊗ₖ V) = V.trace • U := by
  ext i j
  simp [ptrR, Matrix.trace, Finset.mul_sum, Finset.sum_mul, mul_comm]

theorem ptrL_sum {ι : Type} (s : Finset ι) (W : ι → Matrix (A × X) (A × X') ℂ) :
    ptrL (∑ i ∈ s, W i) = ∑ i ∈ s, ptrL (W i) := by
  ext i j
  simp only [ptrL, Matrix.of_apply, Matrix.sum_apply]
  exact Finset.sum_comm

theorem ptrR_sum {ι : Type} (s : Finset ι) (W : ι → Matrix (X × H) (X' × H) ℂ) :
    ptrR (∑ i ∈ s, W i) = ∑ i ∈ s, ptrR (W i) := by
  ext i j
  simp only [ptrR, Matrix.of_apply, Matrix.sum_apply]
  exact Finset.sum_comm

theorem ptrL_smul (c : ℂ) (W : Matrix (A × X) (A × X') ℂ) : ptrL (c • W) = c • ptrL W := by
  ext i j
  simp [ptrL, Finset.mul_sum]

theorem ptrR_smul (c : ℂ) (W : Matrix (X × H) (X' × H) ℂ) : ptrR (c • W) = c • ptrR W := by
  ext i j
  simp [ptrR, Finset.mul_sum]

end Partial

/-! ### Cancellation of a leg against a module -/

section Cancel

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {A B : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B]

theorem leftAction_unit_sum {lB : (F.Tup sort → ℂ) → Matrix B B ℂ} (hl : IsLeftActionOf sort lB) :
    ∑ b, lB (Pi.single b 1) = 1 := by
  have e := hl.expand (F.frameUnit sort)
  rw [hl.unit] at e
  rw [e]
  simp [CodeFamily.frameUnit]

theorem rightAction_unit_sum {rB : (F.Tup sort → ℂ) → Matrix B B ℂ} (hr : IsRightActionOf sort rB) :
    ∑ b, rB (Pi.single b 1) = 1 := by
  have e := hr.expand (F.frameUnit sort)
  rw [hr.unit] at e
  rw [e]
  simp [CodeFamily.frameUnit]

/-- **One-sided cancellation on the left**: `∂_A[(P ⊗ 1) bal(r_A, l_B)] = m 1_B` when every
`Tr(P r_A(e_a))` is `m`. -/
theorem ptrL_balance (Pm : Matrix A A ℂ) (rA : (F.Tup sort → ℂ) → Matrix A A ℂ)
    {lB : (F.Tup sort → ℂ) → Matrix B B ℂ} (hl : IsLeftActionOf sort lB) (m : ℂ)
    (htr : ∀ a, (Pm * rA (Pi.single a 1)).trace = m) :
    ptrL ((Pm ⊗ₖ (1 : Matrix B B ℂ)) * balanceWith sort rA lB) = m • 1 := by
  unfold balanceWith
  rw [Matrix.mul_sum, ptrL_sum]
  simp only [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ptrL_smul, ptrL_kron, htr]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [← leftAction_unit_sum sort hl, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [smul_smul]
  rw [← Finset.sum_smul, ← Finset.sum_mul, coUnit_sum_fst, one_mul]

/-- **One-sided cancellation on the right**: `∂^A[bal(r_B, l_A) (1 ⊗ Q)] = m 1_B` when every
`Tr(l_A(e_b) Q)` is `m`. -/
theorem ptrR_balance (Qm : Matrix A A ℂ) (lA : (F.Tup sort → ℂ) → Matrix A A ℂ)
    {rB : (F.Tup sort → ℂ) → Matrix B B ℂ} (hr : IsRightActionOf sort rB) (m : ℂ)
    (htr : ∀ b, (lA (Pi.single b 1) * Qm).trace = m) :
    ptrR (balanceWith sort rB lA * ((1 : Matrix B B ℂ) ⊗ₖ Qm)) = m • 1 := by
  unfold balanceWith
  rw [Matrix.sum_mul, ptrR_sum]
  simp only [Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ptrR_smul, ptrR_kron, htr]
  rw [Fintype.sum_prod_type]
  rw [← rightAction_unit_sum sort hr, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [smul_smul]
  rw [← Finset.sum_smul, ← Finset.sum_mul, coUnit_sum_snd, one_mul]

end Cancel

/-! ### At the matrices of the shores -/

section Shores

open SymPlGH.Evaluation.Odd

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- **The leg `M` against the right action**, at a place of the distinguished classes:
`Tr(l(p_c) r(e_a)) = m` on `𝒩 ⊗ V`, `m = |S| |T| / q`. -/
theorem legM_trace_shore (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)
    (lnum rnum : Fin N) (hl : sort lnum = false) (hr : sort rnum = true)
    (a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)) (b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum))
    (ha : HEq a charts.left.referenceClass) (hb : HEq b charts.right.referenceClass)
    (e : CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort) :
    (legMs sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) *
        adjRight _ sort ((shoreKindCharts M).strCarrier [true]) (Pi.single e 1)).trace =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ := by
  rw [legMs, trace_single, (placesFull_shore M sort lnum rnum hl hr a b ha hb true _).1,
    trace_listLeft_single, mul_one]

/-- **The leg `H` against the left action**, at a place of the distinguished classes:
`Tr(l(e_b) r(p_c)) = m` on `𝒩 ⊗ Vᵛ`. -/
theorem legH_trace_shore (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)
    (lnum rnum : Fin N) (hl : sort lnum = false) (hr : sort rnum = true)
    (a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)) (b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum))
    (ha : HEq a charts.left.referenceClass) (hb : HEq b charts.right.referenceClass)
    (e : CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort) :
    (adjLeft (Y := strType q [false]) _ sort (Pi.single e 1) *
        legHs (shoreKindCharts M) sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b)).trace =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ := by
  rw [legHs, Matrix.trace_mul_comm, trace_single', (placesFull_shore M sort lnum rnum hl hr a b ha hb false _).2,
    trace_listLeft_single, mul_one]

end Shores

end SymPlGH.Paper.Section15Steps
