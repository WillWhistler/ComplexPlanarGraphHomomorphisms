module

public import SymPlGH.Paper.Section13NumberedLemmasWhole
public import SymPlGH.Paper.Section13PrintedFullFamilyClosure
public import SymPlGH.Paper.Section13PrintedBRigidityCurrents
public import SymPlGH.Core.ProbeCopyBlocks
public import SymPlGH.Even.Record.ActionReaderLine
public import SymPlGH.Paper.Section14StepsInvertedRestriction

/-!
# Lemma 13.24 as printed: closure and trace at every label wire that `L` passes

Lemma 13.24 is stated for a label wire `Y` that the label wire `L` (the code `s` of the family, with
`n + 2 ≥ 2` labels, whose self-passage fixes the copying tensor) passes by a passage between label wires
(`IsLabelPassage`) satisfying the Yang–Baxter relation with the self-passage of `L`. Nothing else is asked of
`Y` or of the passage.

* `regPass_of_isLabelPassage`: the passage of the list wire through `Y` commutes with the regular projection.
* `cupPassesOf_isLabelPassage`: the passage of `N` through `Y ⊗ Y` carries the cup of `Y` and its adjoint
  across.
* `lemma_13_24_printed`: **Lemma 13.24** in the printed form.
* `isLabelPassage_cross`: the passage `cross s t` of the code `s` through the code `t` is a passage between label
  wires, so the line carriers of the family are covered (`closure_and_trace_of_printed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.StepsNumbering

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.CarriedPassage SymPlGH.Paper.StepsFamilyClosure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)
variable {Y : Type} [Fintype Y] [DecidableEq Y]

local notation "H" => (Fin (n + 2) → F.X s)
local notation "O" => F.regularProjection s n
local notation "m" => F.regularMul s n

/-! ### The passage of the list wire through `Y` -/

/-- **The list wire passes `Y` regularly**: for a passage between label wires satisfying the Yang–Baxter
relation with the self-passage, the cable of `n + 2` slots commutes with the regular projection. -/
theorem regPass_of_isLabelPassage {C : Matrix (Y × F.X s) (F.X s × Y) ℂ} (hC : IsLabelPassage C)
    (hYB : ProbeHalfBraid (F.cross s s) C C) : RegPass F s n C :=
  regPass_of F s n C (SymPlGH.Paper.StepsInverted.blocks_of_isLabelPassage hC) hYB

/-- The inverse of the cable of a passage whose inverse has a magic array has a magic array. -/
theorem cableAdj_magic_of {C : Matrix (Y × F.X s) (F.X s × Y) ℂ} (hm : CheckerboardBlockProjections Cᴴ) :
    ∀ q : ℕ, CheckerboardBlockProjections (orderedCablePassage C (q + 1))ᴴ
  | 0 => by
    rw [orderedCablePassage_one, reindexMatrixPassage_conjTranspose]
    exact checkerboard_reindexCarrier _ hm
  | q + 1 => by
    have e : (orderedCablePassage C (q + 1 + 1))ᴴ = reindexCarrierPassage (Fin.appendEquiv (q + 1) 1).symm
        (successiveCarrierPassage (orderedCablePassage C (q + 1))ᴴ (orderedCablePassage C 1)ᴴ) := by
      rw [orderedCablePassage_append, reindexMatrixPassage_conjTranspose]
      congr 1
      simp only [successiveCarrierPassage, Matrix.conjTranspose_conjTranspose]
    rw [e]
    refine checkerboard_reindexCarrier _ ((cableAdj_magic_of hm q).successiveCarrier ?_)
    rw [orderedCablePassage_one, reindexMatrixPassage_conjTranspose]
    exact checkerboard_reindexCarrier _ hm

/-- **The cup condition for a passage** `C` of `L` through `Y`: the passage of `N` through `Y ⊗ Y` carries the
cup of `Y` and its adjoint across (`CupPasses`, read for the passage alone). -/
def CupPassesOf (C : Matrix (Y × F.X s) (F.X s × Y) ℂ) : Prop :=
  (∀ t b y₁ y₂, ∑ y, ∑ h, (numPass F s n C)ᴴ (t, y₁) (y, h) *
      (numPass F s n C)ᴴ (h, y₂) (y, b) = if y₁ = y₂ then O t b else 0) ∧
  (∀ t b y₁ y₂, ∑ y, ∑ h, (numPass F s n C)ᴴ (t, y) (y₁, h) *
      (numPass F s n C)ᴴ (h, y) (y₂, b) = if y₁ = y₂ then O t b else 0)

/-- **The passage of `N` through `Y ⊗ Y` carries the cup of `Y` across**, for a regular passage whose inverse
has a magic array. -/
theorem cupPassesOf_of {C : Matrix (Y × F.X s) (F.X s × Y) ℂ} (hm : CheckerboardBlockProjections Cᴴ)
    (reg : RegPass F s n C) : CupPassesOf F s n C := by
  set c := orderedCablePassage C (n + 2) with hc
  have magic : CheckerboardBlockProjections cᴴ := cableAdj_magic_of F s hm (n + 1)
  have hO : (O ⊗ₖ (1 : Matrix Y Y ℂ)) * cᴴ = cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ O) := by
    have r := congrArg Matrix.conjTranspose reg
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      F.regularProjection_adjoint s n] at r
    exact r
  have comm : ∀ a b, O * passageBlock cᴴ a b = passageBlock cᴴ a b * O := by
    intro a b
    ext i j
    have e := congrFun (congrFun hO (i, a)) (b, j)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply] at e
    simp only [passageBlock, Matrix.mul_apply]
    convert e using 1
    · rw [Finset.sum_comm]; rw [Finset.sum_eq_single a]
      · simp
      · intro c' _ hc'; simp [Ne.symm hc']
      · simp
    · rw [Finset.sum_eq_single b]
      · simp
      · intro c' _ hc'; refine Finset.sum_eq_zero fun x _ => ?_; simp [hc']
      · simp
  have cinv : ∀ (i : H) (a y : Y) (h : H), (numPass F s n C)ᴴ (i, a) (y, h) =
      (passageBlock cᴴ a y * O) i h := by
    intro i a y h
    rw [numPass_adjoint_apply, Matrix.mul_apply]
    rfl
  have idem := F.regularProjection_idem s n
  refine ⟨fun i b y₁ y₂ => ?_, fun i b y₁ y₂ => ?_⟩
  · simp only [cinv]
    have : ∀ y, ∑ h, (passageBlock cᴴ y₁ y * O) i h * (passageBlock cᴴ y₂ y * O) h b =
        (passageBlock cᴴ y₁ y * passageBlock cᴴ y₂ y * O) i b := by
      intro y
      rw [← Matrix.mul_apply, Matrix.mul_assoc, ← Matrix.mul_assoc O, comm, Matrix.mul_assoc, idem,
        ← Matrix.mul_assoc]
    simp only [this, magic.columnProduct]
    rw [← Matrix.sum_apply]
    by_cases h : y₁ = y₂
    · subst h; simp only [ite_true]; rw [← Matrix.sum_mul, magic.rowSum, Matrix.one_mul]
    · simp [h]
  · simp only [cinv]
    have : ∀ y, ∑ h, (passageBlock cᴴ y y₁ * O) i h * (passageBlock cᴴ y y₂ * O) h b =
        (passageBlock cᴴ y y₁ * passageBlock cᴴ y y₂ * O) i b := by
      intro y
      rw [← Matrix.mul_apply, Matrix.mul_assoc, ← Matrix.mul_assoc O, comm, Matrix.mul_assoc, idem,
        ← Matrix.mul_assoc]
    simp only [this, magic.rowProduct]
    rw [← Matrix.sum_apply]
    by_cases h : y₁ = y₂
    · subst h; simp only [ite_true]; rw [← Matrix.sum_mul, magic.columnSum, Matrix.one_mul]
    · simp [h]

/-- The cup condition for a passage between label wires satisfying the Yang–Baxter relation with the
self-passage. -/
theorem cupPassesOf_isLabelPassage {C : Matrix (Y × F.X s) (F.X s × Y) ℂ} (hC : IsLabelPassage C)
    (hYB : ProbeHalfBraid (F.cross s s) C C) : CupPassesOf F s n C :=
  cupPassesOf_of F s n (blocks_adjoint_of_isLabelPassage hC) (regPass_of_isLabelPassage F s n hC hYB)

/-! ### The closure -/

/-- The cup relations, read on vectors of `N`. -/
theorem cupOf_vec {C : Matrix (Y × F.X s) (F.X s × Y) ℂ} (hcup : CupPassesOf F s n C) {w : H → ℂ}
    (hw : InN F s n w) (y₁ y₂ : Y) :
    ∑ y, passVec F s n C y₁ y (passVec F s n C y₂ y w) = (if y₁ = y₂ then w else 0) ∧
      ∑ y, passVec F s n C y y₁ (passVec F s n C y y₂ w) = (if y₁ = y₂ then w else 0) := by
  have hw' := fun b => congrFun hw b
  simp only [Matrix.mulVec, dotProduct] at hw'
  constructor
  · funext t
    rw [Finset.sum_apply]
    simp only [passVec, Finset.mul_sum]
    have e : ∀ y, ∑ h, ∑ b, (numPass F s n C)ᴴ (t, y₁) (y, h) *
        ((numPass F s n C)ᴴ (h, y₂) (y, b) * w b) =
        ∑ b, (∑ h, (numPass F s n C)ᴴ (t, y₁) (y, h) * (numPass F s n C)ᴴ (h, y₂) (y, b)) * w b := by
      intro y; rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcup.1]
    by_cases h : y₁ = y₂
    · simp [h, ← hw' t]
    · simp [h]
  · funext t
    rw [Finset.sum_apply]
    simp only [passVec, Finset.mul_sum]
    have e : ∀ y, ∑ h, ∑ b, (numPass F s n C)ᴴ (t, y) (y₁, h) *
        ((numPass F s n C)ᴴ (h, y) (y₂, b) * w b) =
        ∑ b, (∑ h, (numPass F s n C)ᴴ (t, y) (y₁, h) * (numPass F s n C)ᴴ (h, y) (y₂, b)) * w b := by
      intro y; rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcup.2]
    by_cases h : y₁ = y₂
    · simp [h, ← hw' t]
    · simp [h]

/-- The closed value commutes with the right multiplications. -/
theorem closedValue_rightMulM_of {C : Matrix (Y × F.X s) (F.X s × Y) ℂ} (reg : RegPass F s n C)
    (hcup : CupPassesOf F s n C) (T : Matrix (H × Y) (H × Y) ℂ) (hT : CommutesBoth F s n C C T)
    {w : H → ℂ} (hw : InN F s n w) :
    closedValue F s n T * rightMulM m w = rightMulM m w * closedValue F s n T := by
  have star : ∀ v, InN F s n v → ∀ a b, ∑ c, numBlock F s n T a c *
      rightMulM m (passVec F s n C c b v) =
      ∑ c, rightMulM m (passVec F s n C a c v) * numBlock F s n T c b := by
    intro v hv a b
    have e := congrArg (fun M => numBlock F s n M a b) (hT.2 v hv).2
    simp only [block_mul, block_rightAct] at e
    exact e
  rw [closedValue_eq_sum_block]
  calc (∑ a, numBlock F s n T a a) * rightMulM m w
      = ∑ a, ∑ y₁, numBlock F s n T a y₁ * rightMulM m (∑ y, passVec F s n C y₁ y
          (passVec F s n C a y w)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [(cupOf_vec F s n hcup hw _ a).1, rightMulM_ite, mul_ite, Matrix.mul_zero]
        simp
    _ = ∑ a, ∑ y, ∑ y₁, numBlock F s n T a y₁ * rightMulM m (passVec F s n C y₁ y
          (passVec F s n C a y w)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [rightMulM_sum, Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ a, ∑ y, ∑ c, rightMulM m (passVec F s n C a c
          (passVec F s n C a y w)) * numBlock F s n T c y := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
        exact star _ (passVec_inN' F s n reg a y w) a y
    _ = ∑ c, ∑ y, rightMulM m (∑ a, passVec F s n C a c
          (passVec F s n C a y w)) * numBlock F s n T c y := by
        simp only [rightMulM_sum, Matrix.sum_mul]
        exact sum3_swap13_gen _
    _ = rightMulM m w * ∑ c, numBlock F s n T c c := by
        simp only [(cupOf_vec F s n hcup hw _ _).2, rightMulM_ite, ite_mul, Matrix.zero_mul]
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp

/-- **Lemma 13.24 (closure and trace)**, as printed. Let `L` be the label wire `s` of the family, with
`n + 2 ≥ 2` labels, whose self-passage fixes the copying tensor; let `Y` be a label wire that `L` passes by a
passage `C` between label wires (`IsLabelPassage C`) which satisfies the Yang–Baxter relation with the
self-passage; and let `T` be a map of `N ⊗ Y` that commutes with both actions. Then the map
`cup_Y^* (T ⊗ 1) cup_Y` of `N` (`closedValue`) is the multiplication by the element `cl(T) = closedValue T 1_N`
of the centre of `N`; for every central `k`, `tr(T lm_k) = tr_N(lm_{k cl(T)})`, the first trace that of
`N ⊗ Y` and the second that of `N`; and if `T` is positive semidefinite and `k` is a central projection, then
`tr_N(lm_{k cl(T)}) ≥ 0`, with equality only if `T lm_k = 0`. -/
theorem lemma_13_24_printed (C : Matrix (Y × F.X s) (F.X s × Y) ℂ) (hC : IsLabelPassage C)
    (hYB : ProbeHalfBraid (F.cross s s) C C) (T : Matrix (H × Y) (H × Y) ℂ)
    (hT : CommutesBoth F s n C C T) :
    IsCentral F s n (closedValue F s n T *ᵥ F.regularUnit s n) ∧
      closedValue F s n T = leftMulM m (closedValue F s n T *ᵥ F.regularUnit s n) * O ∧
      (∀ k, IsCentral F s n k →
        (T * leftAct F s n k).trace =
          (leftMulM m (prod F s n k (closedValue F s n T *ᵥ F.regularUnit s n)) * O).trace) ∧
      (T.PosSemidef → ∀ k, IsCentralProjection F s n k →
        0 ≤ (leftMulM m (prod F s n k (closedValue F s n T *ᵥ F.regularUnit s n)) * O).trace ∧
          ((leftMulM m (prod F s n k (closedValue F s n T *ᵥ F.regularUnit s n)) * O).trace = 0 →
            T * leftAct F s n k = 0)) := by
  have reg := regPass_of_isLabelPassage F s n hC hYB
  have hcup := cupPassesOf_isLabelPassage F s n hC hYB
  set V := closedValue F s n T with hVdef
  set z := V *ᵥ F.regularUnit s n with hz
  have hVO : V * O = V := by
    rw [hVdef, ← (closedValue_mul_kron F s n T O).1, hT.1.2]
  have hOV : O * V = V := by
    rw [hVdef, ← (closedValue_mul_kron F s n T O).2, hT.1.1]
  have hVl : ∀ x, InN F s n x → V * leftMulM m x = leftMulM m x * V := by
    intro x hx
    rw [hVdef, ← (closedValue_mul_kron F s n T _).1, ← (closedValue_mul_kron F s n T _).2]
    exact congrArg (closedValue F s n) (hT.2 x hx).1
  have hVρ : V = rightMulM m z := eq_rightMulM_of_commute F s n hVO hVl
  have hzN : InN F s n z := by
    change O *ᵥ (V *ᵥ F.regularUnit s n) = V *ᵥ F.regularUnit s n
    rw [Matrix.mulVec_mulVec, hOV]
  have hcent : IsCentral F s n z := by
    refine ⟨hzN, fun w hw => ?_⟩
    have c := closedValue_rightMulM_of F s n reg hcup T hT hw
    rw [← hVdef, hVρ] at c
    have e := congrArg (fun M => M *ᵥ F.regularUnit s n) c
    simp only [← Matrix.mulVec_mulVec, rightMulM_unit F s n hw, rightMulM_unit F s n hzN] at e
    rw [← leftMulM_mulVec_eq, ← leftMulM_mulVec_eq, leftMulM_mulVec_eq_prod,
      leftMulM_mulVec_eq_prod] at e
    exact e.symm
  have hVl' : V = leftMulM m z * O := hVρ.trans (rightMulM_eq_leftMulM_of_central F s n hcent)
  have htr : ∀ k, IsCentral F s n k →
      (T * leftAct F s n k).trace = (leftMulM m (prod F s n k z) * O).trace := by
    intro k hk
    rw [← trace_closedValue F s n, leftAct, (closedValue_mul_kron F s n T _).1, ← hVdef, hVl',
      Matrix.mul_assoc, regularProjection_leftMulM, leftMulM_mul, hcent.2 k hk.1,
      leftMulM_regularProjection]
  refine ⟨hcent, hVl', htr, fun hpos k hk => ?_⟩
  rw [← htr k hk.1]
  set Pk := leftAct (Y := Y) F s n k with hPk
  have hPkeq : Pk = (leftMulM m k * O) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [hPk, leftAct, leftMulM_regularProjection]
  have herm : Pkᴴ = Pk := by
    rw [hPkeq, Matrix.conjTranspose_kronecker, hk.2.1, Matrix.conjTranspose_one]
  have idem : Pk * Pk = Pk := by
    rw [hPkeq, ← Matrix.mul_kronecker_mul, hk.2.2, Matrix.one_mul]
  have comm : T * Pk = Pk * T := (hT.2 k hk.1.1).1
  have key : T * Pk = Pkᴴ * T * Pk := by
    rw [herm, ← comm, Matrix.mul_assoc, idem]
  have psd : (Pkᴴ * T * Pk).PosSemidef := hpos.conjTranspose_mul_mul_same Pk
  rw [key]
  exact ⟨psd.trace_nonneg, fun h => (psd.trace_eq_zero_iff).1 h⟩

/-- **Lemma 13.24 (closure and trace).** The printed statement: `lemma_13_24_printed`. -/
alias closure_and_trace := lemma_13_24_printed

/-! ### The codes of the family pass each other by passages between label wires -/

/-- The second reading of the crossing `cross s t` (the code `t` moving) is the entrywise conjugate of its
inverse. -/
theorem secondProbeExchange_cross (t : σ) :
    secondProbeExchange (F.cross s t) = (F.cross s t)ᴴ.map star := by
  have h1 : ∀ (a b : F.X s) (i j : F.X t), star (F.cross s t (j, a) (b, i)) = F.cross s t (i, a) (b, j) :=
    fun a b i j => by
      have e := congrFun (congrFun ((F.magic s t).hermitian a b) i) j
      simpa only [Matrix.conjTranspose_apply, passageBlock] using e
  have h2 : ∀ (a b : F.X t) (i j : F.X s), star (F.cross t s (j, a) (b, i)) = F.cross t s (i, a) (b, j) :=
    fun a b i j => by
      have e := congrFun (congrFun ((F.magic t s).hermitian a b) i) j
      simpa only [Matrix.conjTranspose_apply, passageBlock] using e
  ext ⟨p, q⟩ ⟨q', p'⟩
  simp only [secondProbeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Matrix.map_apply, Matrix.conjTranspose_apply, star_star]
  have e2 := h2 q' q p p'
  rw [F.opposite s t] at e2
  simp only [Matrix.conjTranspose_apply, star_star] at e2
  rw [e2, h1 p' p q' q]

/-- **The passage of the code `s` through the code `t` is a passage between label wires**: unitary, with both
unit flips and the product laws of both copying tensors. -/
theorem isLabelPassage_cross (t : σ) : IsLabelPassage (F.cross s t) := by
  have m2 : CheckerboardBlockProjections (secondProbeExchange (F.cross s t)) := by
    rw [secondProbeExchange_cross, ← F.opposite s t]
    exact blocks_map_star_printed (F.magic t s)
  exact ⟨(F.unitary s t).1, (F.unitary s t).2,
    (matrixPassNatural_copyProduct_iff _).mpr (F.magic s t).rowProduct,
    (matrixPassNatural_copyProduct_iff _).mpr m2.rowProduct,
    SymPlGH.TwoSorted.LabelWireRigidityCurrents.probeUnits_of_passage (F.magic s t) (F.unitFlip s t)⟩

/-- **The line carriers are covered by the printed Lemma 13.24**: the code `t` of the family, which `L` passes
by `cross s t`, is a label wire passed by a passage between label wires satisfying the Yang–Baxter relation
with the self-passage; so the form of `closure_and_trace` is the case `C = cross s t` of
`lemma_13_24_printed`. -/
theorem lineCarrier_isLabelPassage (t : σ) :
    IsLabelPassage ((F.lineCarrier t).pass s) ∧ ProbeHalfBraid (F.cross s s) ((F.lineCarrier t).pass s)
      ((F.lineCarrier t).pass s) :=
  ⟨isLabelPassage_cross F s t, F.braid s s t⟩

/-- `closure_and_trace` (the line carriers) recovered from the printed form. -/
theorem closure_and_trace_of_printed (t : σ)
    (T : Matrix (H × F.X t) (H × F.X t) ℂ)
    (hT : CommutesBoth F s n ((F.lineCarrier t).pass s) ((F.lineCarrier t).pass s) T) :
    IsCentral F s n (closedValue F s n T *ᵥ F.regularUnit s n) ∧
      closedValue F s n T = leftMulM m (closedValue F s n T *ᵥ F.regularUnit s n) * O ∧
      (∀ k, IsCentral F s n k →
        (T * leftAct F s n k).trace =
          (leftMulM m (prod F s n k (closedValue F s n T *ᵥ F.regularUnit s n)) * O).trace) ∧
      (T.PosSemidef → ∀ k, IsCentralProjection F s n k →
        0 ≤ (leftMulM m (prod F s n k (closedValue F s n T *ᵥ F.regularUnit s n)) * O).trace ∧
          ((leftMulM m (prod F s n k (closedValue F s n T *ᵥ F.regularUnit s n)) * O).trace = 0 →
            T * leftAct F s n k = 0)) :=
  lemma_13_24_printed F s n _ (lineCarrier_isLabelPassage F s t).1 (lineCarrier_isLabelPassage F s t).2 T hT

end SymPlGH.Paper.StepsNumbering
