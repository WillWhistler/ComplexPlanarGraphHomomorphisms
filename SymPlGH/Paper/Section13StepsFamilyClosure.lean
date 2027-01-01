module

public import SymPlGH.Paper.Section13StepsSingleParts
public import SymPlGH.Paper.Section13StepsFamilyNumbering
public import SymPlGH.Evaluation.Odd.Opened.Cable
public import SymPlGH.Evaluation.Odd.Opened.Joint
public import SymPlGH.Evaluation.Odd.Opened.Restrict
public import SymPlGH.Evaluation.Frames.FrameCarrier
public import SymPlGH.Evaluation.Frames.SlotCablePassage
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Core.Checkerboard.CheckerboardSourceCubeProduct
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Closure and trace for a family of label wires (Lemmas 13.24 and 13.29(e))

For an algebra of numberings `N` (`NumAlg`, the range of `O`) with a passage `Π : N ⊗ Y → Y ⊗ N`
whose inverse carries the cup of `Y` across (`CupN`), the closure `cl(T) = cup^* (T ⊗ 1) cup` of a map
`T` of `N ⊗ Y` commuting with both actions is the multiplication by a central element `z`, and
`tr(T lm_k) = tr(lm_{k z})` for central `k` (`closureN`); for `T` positive semidefinite and `k` a
central projection the trace is nonnegative, and zero only if `T lm_k = 0` (`closureN_nonneg`).

For a family of label wires the inverse of the cable of the crossings of the slots through the line
of a code `t` is magic (`cablePass_adj_magic`), so the passage of the list wire through the line of
`t`, restricted to the numberings, carries the cup across (`famCup_lineCarrier`); hence the closure
lemma holds for the family (`fam_closure`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFamilyClosure

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Paper.StepsSingleParts
open scoped Matrix Kronecker ComplexOrder

/-! ### The inverse of a cable of magic passages with magic inverses is magic -/

section Cable

variable {X : Type} [Fintype X] [DecidableEq X]

theorem jointPass_adj_successive {C E : Type} [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
    (P : Matrix (X × C) (C × X) ℂ) (Q : Matrix (X × E) (E × X) ℂ) :
    (jointPass P Q)ᴴ = successiveCarrierPassage Pᴴ Qᴴ := by
  ext ⟨⟨c, d⟩, z⟩ ⟨y, ⟨a, b⟩⟩
  rw [successiveCarrierPassage_apply]
  simp only [jointPass, Matrix.conjTranspose_apply, passageBlock, Matrix.mul_apply, star_sum,
    star_mul']

theorem reindexPass_adj_carrier {C C' : Type} [Fintype C] [DecidableEq C] [Fintype C']
    [DecidableEq C'] (e : C' ≃ C) (P : Matrix (X × C) (C × X) ℂ) :
    (reindexPass e P)ᴴ = reindexCarrierPassage e Pᴴ := by
  ext ⟨c, z⟩ ⟨y, a⟩
  rfl

/-- **The inverse of a cable is magic** when the inverses of its passages are magic. -/
theorem cablePass_adj_magic : ∀ {k : ℕ} {C : Fin k → Type} [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (P : ∀ i, Matrix (X × C i) (C i × X) ℂ),
    (∀ i, CheckerboardBlockProjections (P i)ᴴ) → CheckerboardBlockProjections (cablePass P)ᴴ
  | 0, C, _, _, P, _ => by
    have uniq : ∀ a c : ∀ i : Fin 0, C i, a = c := fun a c => funext fun i => i.elim0
    have blk : ∀ x x' : X, passageBlock (cablePass P)ᴴ x x' = if x = x' then 1 else 0 := by
      intro x x'
      ext b a
      rw [uniq b a]
      simp only [passageBlock, Matrix.conjTranspose_apply, cablePass, cableBlocks, List.ofFn_zero,
        List.prod_nil, Matrix.one_apply]
      by_cases h : x = x'
      · subst h; simp
      · simp [h, Ne.symm h]
    refine ⟨fun a x => ?_, fun a x z => ?_, fun x a c => ?_, fun a => ?_, fun x => ?_⟩
    · rw [blk]; split_ifs
      · exact Matrix.isHermitian_one
      · exact Matrix.isHermitian_zero
    · simp only [blk]
      by_cases h1 : a = x <;> by_cases h2 : a = z <;> by_cases h3 : x = z <;> simp_all
    · simp only [blk]
      by_cases h1 : a = x <;> by_cases h2 : c = x <;> by_cases h3 : a = c <;> simp_all
    · simp only [blk, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    · simp only [blk, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  | k + 1, C, _, _, P, h => by
    rw [cablePass_succ, reindexPass_adj_carrier, jointPass_adj_successive]
    exact checkerboard_reindexCarrier _ ((h 0).successiveCarrier
      (cablePass_adj_magic (fun i => P i.succ) fun i => h i.succ))

end Cable

/-! ### The closure in an algebra of numberings -/

section Closure

variable {K : Type} [Fintype K] [DecidableEq K] (A : NumAlg K) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The inverse passage carries the cup of `Y` across**, in both orders. -/
def CupN (Pn : Matrix (Y × K) (K × Y) ℂ) : Prop :=
  (∀ t b y₁ y₂, ∑ y, ∑ h, Pnᴴ (t, y₁) (y, h) * Pnᴴ (h, y₂) (y, b) = if y₁ = y₂ then A.O t b else 0) ∧
  (∀ t b y₁ y₂, ∑ y, ∑ h, Pnᴴ (t, y) (y₁, h) * Pnᴴ (h, y) (y₂, b) = if y₁ = y₂ then A.O t b else 0)

/-- **The closure** `cl(T) = cup_Y^* (T ⊗ 1) cup_Y` of a map `T` of `N ⊗ Y`. -/
def closedN (T : Matrix (K × Y) (K × Y) ℂ) : Matrix K K ℂ := Matrix.of fun a b => ∑ y, T (a, y) (b, y)

/-- A block of a map of `N ⊗ Y`. -/
def blkN {Y' : Type} (T : Matrix (K × Y') (K × Y) ℂ) (a : Y') (b : Y) : Matrix K K ℂ :=
  Matrix.of fun p q => T (p, a) (q, b)

theorem closedN_eq_sum_blk (T : Matrix (K × Y) (K × Y) ℂ) : closedN T = ∑ a, blkN T a a := by
  ext k' k
  simp [closedN, blkN, Matrix.sum_apply]

theorem blkN_mul (T U : Matrix (K × Y) (K × Y) ℂ) (a b : Y) :
    blkN (T * U) a b = ∑ c, blkN T a c * blkN U c b := by
  ext k' k
  simp only [blkN, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  exact Finset.sum_comm

theorem closedN_mul_kron (T : Matrix (K × Y) (K × Y) ℂ) (M : Matrix K K ℂ) :
    closedN (T * (M ⊗ₖ (1 : Matrix Y Y ℂ))) = closedN T * M ∧
      closedN ((M ⊗ₖ (1 : Matrix Y Y ℂ)) * T) = M * closedN T := by
  constructor
  · ext a b
    simp only [closedN, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [Finset.sum_comm]
  · ext a b
    simp only [closedN, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [Finset.sum_comm]

theorem trace_closedN (T : Matrix (K × Y) (K × Y) ℂ) : (closedN T).trace = T.trace := by
  simp [closedN, Matrix.trace, Fintype.sum_prod_type]

theorem rmul_ite (p : Prop) [Decidable p] (w : K → ℂ) :
    rightMulM A.m (if p then w else 0) = if p then rightMulM A.m w else 0 := by
  split_ifs
  · rfl
  · ext k' k; simp [rightMulM]

include A in
/-- The cup relations on vectors of `N`. -/
theorem cup_vecN (Pn : Matrix (Y × K) (K × Y) ℂ) (hcup : CupN A Pn) {w : K → ℂ} (hw : A.InNum w)
    (y₁ y₂ : Y) :
    ∑ y, listPv Pn y₁ y (listPv Pn y₂ y w) = (if y₁ = y₂ then w else 0) ∧
      ∑ y, listPv Pn y y₁ (listPv Pn y y₂ w) = (if y₁ = y₂ then w else 0) := by
  have hw' := fun b => congrFun hw b
  simp only [NumAlg.InNum, Matrix.mulVec, dotProduct] at hw'
  constructor
  · funext t
    rw [Finset.sum_apply]
    simp only [listPv, Finset.mul_sum]
    have e : ∀ y, ∑ h, ∑ b, Pnᴴ (t, y₁) (y, h) * (Pnᴴ (h, y₂) (y, b) * w b) =
        ∑ b, (∑ h, Pnᴴ (t, y₁) (y, h) * Pnᴴ (h, y₂) (y, b)) * w b := by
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
    simp only [listPv, Finset.mul_sum]
    have e : ∀ y, ∑ h, ∑ b, Pnᴴ (t, y) (y₁, h) * (Pnᴴ (h, y) (y₂, b) * w b) =
        ∑ b, (∑ h, Pnᴴ (t, y) (y₁, h) * Pnᴴ (h, y) (y₂, b)) * w b := by
      intro y; rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcup.2]
    by_cases h : y₁ = y₂
    · simp [h, ← hw' t]
    · simp [h]

theorem sum3_swap {A₁ A₂ A₃ : Type} [Fintype A₁] [Fintype A₂] [Fintype A₃] {M : Type}
    [AddCommMonoid M] (f : A₁ → A₂ → A₃ → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]

/-- **The closure commutes with the right multiplications**, the cup being carried across. -/
theorem closedN_rmul (Pn : Matrix (Y × K) (K × Y) ℂ) (hcup : CupN A Pn)
    (pvIn : ∀ y' y w, A.InNum w → A.InNum (listPv Pn y' y w))
    (T : Matrix (K × Y) (K × Y) ℂ) (hT : A.Commutes Pn Pn T) {w : K → ℂ} (hw : A.InNum w) :
    closedN T * rightMulM A.m w = rightMulM A.m w * closedN T := by
  have star : ∀ v, A.InNum v → ∀ a b, ∑ c, blkN T a c * rightMulM A.m (listPv Pn c b v) =
      ∑ c, rightMulM A.m (listPv Pn a c v) * blkN T c b := by
    intro v hv a b
    have e := congrArg (fun M => blkN M a b) (hT.2 v hv).2
    simp only [blkN_mul] at e
    have r : ∀ a' b', blkN (A.ract Pn v) a' b' = rightMulM A.m (listPv Pn a' b' v) :=
      fun a' b' => blk_ract A Pn v a' b'
    simp only [r] at e
    exact e
  rw [closedN_eq_sum_blk]
  calc (∑ a, blkN T a a) * rightMulM A.m w
      = ∑ a, ∑ y₁, blkN T a y₁ * rightMulM A.m (∑ y, listPv Pn y₁ y (listPv Pn a y w)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [(cup_vecN A Pn hcup hw _ a).1, rmul_ite, mul_ite, Matrix.mul_zero]
        simp
    _ = ∑ a, ∑ y, ∑ y₁, blkN T a y₁ * rightMulM A.m (listPv Pn y₁ y (listPv Pn a y w)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [rmul_sum, Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ a, ∑ y, ∑ c, rightMulM A.m (listPv Pn a c (listPv Pn a y w)) * blkN T c y := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
        exact star _ (pvIn a y w hw) a y
    _ = ∑ c, ∑ y, rightMulM A.m (∑ a, listPv Pn a c (listPv Pn a y w)) * blkN T c y := by
        simp only [rmul_sum, Matrix.sum_mul]
        exact sum3_swap _
    _ = rightMulM A.m w * ∑ c, blkN T c c := by
        simp only [(cup_vecN A Pn hcup hw _ _).2, rmul_ite, ite_mul, Matrix.zero_mul]
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp

theorem eq_of_mulVec_eqN {V W : Matrix K K ℂ} (hV : V * A.O = V) (hW : W * A.O = W)
    (h : ∀ x, A.InNum x → V *ᵥ x = W *ᵥ x) : V = W := by
  rw [← hV, ← hW]
  ext k b
  have e := congrFun (h _ (A.inN_col b)) k
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply] using e

/-- A map of `N` that commutes with the left multiplications is the right multiplication by the image
of `1_N`. -/
theorem eq_rmul_of_commute {V : Matrix K K ℂ} (hV : V * A.O = V)
    (comm : ∀ x, A.InNum x → V * leftMulM A.m x = leftMulM A.m x * V) :
    V = rightMulM A.m (V *ᵥ A.u) := by
  refine eq_of_mulVec_eqN A hV (A.rightMulM_O _) fun x hx => ?_
  calc V *ᵥ x = V *ᵥ (leftMulM A.m x *ᵥ A.u) := by rw [A.leftMulM_unit_vec hx]
    _ = (leftMulM A.m x * V) *ᵥ A.u := by rw [Matrix.mulVec_mulVec, comm x hx]
    _ = leftMulM A.m x *ᵥ (V *ᵥ A.u) := by rw [Matrix.mulVec_mulVec]
    _ = rightMulM A.m (V *ᵥ A.u) *ᵥ x := by rw [lmul_vec, rmul_vec]

theorem rmul_eq_lmul_of_central {z : K → ℂ} (hz : A.IsCentralNum z) :
    rightMulM A.m z = leftMulM A.m z * A.O := by
  refine eq_of_mulVec_eqN A (A.rightMulM_O _) (by rw [Matrix.mul_assoc, A.O_idem]) fun x hx => ?_
  rw [← Matrix.mulVec_mulVec, hx, rmul_vec, lmul_vec, hz.2 x hx]

/-- **Closure and trace (Lemma 13.24)**, in an algebra of numberings: for a map `T` of `N ⊗ Y` that
commutes with both actions, the inverse passage carrying the cup of `Y` across, the closure `cl(T)` is
the multiplication by the central element `z = cl(T) 1_N`, and `tr(T lm_k) = tr_N(lm_{k z})` for every
central `k`. -/
theorem closureN (Pn : Matrix (Y × K) (K × Y) ℂ) (hcup : CupN A Pn)
    (pvIn : ∀ y' y w, A.InNum w → A.InNum (listPv Pn y' y w))
    (T : Matrix (K × Y) (K × Y) ℂ) (hT : A.Commutes Pn Pn T) :
    A.IsCentralNum (closedN T *ᵥ A.u) ∧
      closedN T = leftMulM A.m (closedN T *ᵥ A.u) * A.O ∧
      ∀ k, A.IsCentralNum k →
        (T * A.lact k).trace = (leftMulM A.m (A.mul k (closedN T *ᵥ A.u)) * A.O).trace := by
  set V := closedN T with hVdef
  set z := V *ᵥ A.u with hz
  have hVO : V * A.O = V := by
    rw [hVdef, ← (closedN_mul_kron T A.O).1, hT.1.2]
  have hOV : A.O * V = V := by
    rw [hVdef, ← (closedN_mul_kron T A.O).2, hT.1.1]
  have hVl : ∀ x, A.InNum x → V * leftMulM A.m x = leftMulM A.m x * V := by
    intro x hx
    rw [hVdef, ← (closedN_mul_kron T _).1, ← (closedN_mul_kron T _).2]
    exact congrArg closedN (hT.2 x hx).1
  have hVρ : V = rightMulM A.m z := eq_rmul_of_commute A hVO hVl
  have hzN : A.InNum z := by
    change A.O *ᵥ (V *ᵥ A.u) = V *ᵥ A.u
    rw [Matrix.mulVec_mulVec, hOV]
  have hcent : A.IsCentralNum z := by
    refine ⟨hzN, fun w hw => ?_⟩
    have c := closedN_rmul A Pn hcup pvIn T hT hw
    rw [← hVdef, hVρ] at c
    have e := congrArg (fun M => M *ᵥ A.u) c
    simp only [← Matrix.mulVec_mulVec, A.rightMulM_unit_vec hw, A.rightMulM_unit_vec hzN] at e
    rw [rmul_vec, rmul_vec] at e
    exact e.symm
  have hVl' : V = leftMulM A.m z * A.O := hVρ.trans (rmul_eq_lmul_of_central A hcent)
  refine ⟨hcent, hVl', fun k hk => ?_⟩
  rw [← trace_closedN, NumAlg.lact, (closedN_mul_kron T _).1, ← hVdef, hVl', Matrix.mul_assoc,
    A.O_leftMulM, lmul_mul, hcent.2 k hk.1, A.leftMulM_O]

/-- A central projection of `N`: central, with `lm_k O` a projection. -/
def IsCentralProjN (k : K → ℂ) : Prop :=
  A.IsCentralNum k ∧ (leftMulM A.m k * A.O)ᴴ = leftMulM A.m k * A.O ∧
    (leftMulM A.m k * A.O) * (leftMulM A.m k * A.O) = leftMulM A.m k * A.O

/-- **Closure and trace, positivity (Lemma 13.24)**: if `T` is positive semidefinite and `k` a central
projection, `tr_N(lm_{k cl(T)})` is a nonnegative real, and it vanishes only if `T lm_k = 0`. -/
theorem closureN_nonneg (Pn : Matrix (Y × K) (K × Y) ℂ) (hcup : CupN A Pn)
    (pvIn : ∀ y' y w, A.InNum w → A.InNum (listPv Pn y' y w))
    (T : Matrix (K × Y) (K × Y) ℂ) (hT : A.Commutes Pn Pn T) (hpos : T.PosSemidef) (k : K → ℂ)
    (hk : IsCentralProjN A k) :
    0 ≤ (leftMulM A.m (A.mul k (closedN T *ᵥ A.u)) * A.O).trace ∧
      ((leftMulM A.m (A.mul k (closedN T *ᵥ A.u)) * A.O).trace = 0 → T * A.lact k = 0) := by
  rw [← (closureN A Pn hcup pvIn T hT).2.2 k hk.1]
  set Pk := A.lact (Y := Y) k with hPk
  have hPkeq : Pk = (leftMulM A.m k * A.O) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [hPk, NumAlg.lact, A.leftMulM_O]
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

end Closure

/-! ### For a family of label wires -/

section Family

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- **The passage of the list wire through the line of a code carries its cup across**: the inverse
of the cable of the crossings of the slots through the line of `t` is magic, and the regular projection
commutes with its blocks. -/
theorem famCup_lineCarrier (t : σ) : CupN (famAlg R) (F.compPass (F.lineCarrier t) sort R.ι) := by
  set c := F.framePassage (F.lineCarrier t) sort with hc
  have magic : CheckerboardBlockProjections cᴴ := by
    refine cablePass_adj_magic _ fun i => ?_
    change CheckerboardBlockProjections (F.cross (sort i) t)ᴴ
    rw [← F.opposite (sort i) t]
    exact F.magic t (sort i)
  set p := R.ι * R.ιᴴ with hp
  have hpH : pᴴ = p := by rw [hp, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h0 : (p ⊗ₖ (1 : Matrix (F.X t) (F.X t) ℂ)) * cᴴ = cᴴ * ((1 : Matrix (F.X t) (F.X t) ℂ) ⊗ₖ p) := by
    have h := congrArg Matrix.conjTranspose (R.comm (F.lineCarrier t))
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at h
    rw [← hpH]
    exact h
  have comm : ∀ a b, p * passageBlock cᴴ a b = passageBlock cᴴ a b * p := by
    intro a b
    ext i j
    have e := congrFun (congrFun h0 (i, a)) (b, j)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
    simp only [passageBlock, Matrix.mul_apply]
    exact e
  have cinv : ∀ (u : Fin k) (a y : F.X t) (h : Fin k), (F.compPass (F.lineCarrier t) sort R.ι)ᴴ (u, a) (y, h) =
      (R.ιᴴ * passageBlock cᴴ a y * R.ι) u h := by
    intro u a y h
    simp only [CodeFamily.compPass, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_apply,
      Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, passageBlock, ← hc]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.mul_sum]
    first
      | rfl
      | (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
      | exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have pι : p * R.ι = R.ι := by rw [hp, Matrix.mul_assoc, R.iso, Matrix.mul_one]
  have prod2 : ∀ (a b a' b' : F.X t) (u v : Fin k), ∑ h, (R.ιᴴ * passageBlock cᴴ a b * R.ι) u h *
      (R.ιᴴ * passageBlock cᴴ a' b' * R.ι) h v =
        (R.ιᴴ * (passageBlock cᴴ a b * passageBlock cᴴ a' b') * R.ι) u v := by
    intro a b a' b' u v
    rw [← Matrix.mul_apply]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R.ι R.ιᴴ, ← hp, ← Matrix.mul_assoc p, comm a' b',
      Matrix.mul_assoc (passageBlock cᴴ a' b') p R.ι, pι]
  refine ⟨fun u b y₁ y₂ => ?_, fun u b y₁ y₂ => ?_⟩
  · simp only [cinv, prod2, magic.columnProduct]
    by_cases h : y₁ = y₂
    · subst h
      simp only [if_true]
      rw [← Matrix.sum_apply, ← Matrix.sum_mul, ← Matrix.mul_sum, magic.rowSum, Matrix.mul_one, R.iso]
      rfl
    · simp [h]
  · simp only [cinv, prod2, magic.rowProduct]
    by_cases h : y₁ = y₂
    · subst h
      simp only [if_true]
      rw [← Matrix.sum_apply, ← Matrix.sum_mul, ← Matrix.mul_sum, magic.columnSum, Matrix.mul_one, R.iso]
      rfl
    · simp [h]

/-- **Closure and trace for a family of label wires (Lemma 13.29(e))**: for the line `Y` of a code `t`
of the family and a map `T` of `N ⊗ Y` that commutes with both actions of the algebra of numberings
of the family, the closure `cl(T)` is the multiplication by the central element `z = cl(T) 1_N`,
`tr(T lm_k) = tr_N(lm_{k z})` for every central `k`, and if `T` is positive semidefinite and `k` a
central projection, this trace is a nonnegative real that vanishes only if `T lm_k = 0`. -/
theorem fam_closure (t : σ) (T : Matrix (Fin k × F.X t) (Fin k × F.X t) ℂ)
    (hT : (famAlg R).Commutes (F.compPass (F.lineCarrier t) sort R.ι)
      (F.compPass (F.lineCarrier t) sort R.ι) T) :
    (famAlg R).IsCentralNum (closedN T *ᵥ (famAlg R).u) ∧
      closedN T = leftMulM (famAlg R).m (closedN T *ᵥ (famAlg R).u) * (famAlg R).O ∧
      (∀ k', (famAlg R).IsCentralNum k' →
        (T * (famAlg R).lact k').trace =
          (leftMulM (famAlg R).m ((famAlg R).mul k' (closedN T *ᵥ (famAlg R).u)) * (famAlg R).O).trace) ∧
      (T.PosSemidef → ∀ k', IsCentralProjN (famAlg R) k' →
        0 ≤ (leftMulM (famAlg R).m ((famAlg R).mul k' (closedN T *ᵥ (famAlg R).u)) * (famAlg R).O).trace ∧
        ((leftMulM (famAlg R).m ((famAlg R).mul k' (closedN T *ᵥ (famAlg R).u)) * (famAlg R).O).trace = 0 →
          T * (famAlg R).lact k' = 0)) := by
  have pvIn : ∀ y' y w, (famAlg R).InNum w →
      (famAlg R).InNum (listPv (F.compPass (F.lineCarrier t) sort R.ι) y' y w) :=
    fun _ _ _ _ => by simp [NumAlg.InNum, famAlg]
  obtain ⟨h1, h2, h3⟩ := closureN (famAlg R) _ (famCup_lineCarrier R t) pvIn T hT
  exact ⟨h1, h2, h3, fun hpos k' hk =>
    closureN_nonneg (famAlg R) _ (famCup_lineCarrier R t) pvIn T hT hpos k' hk⟩

end Family

end SymPlGH.Paper.StepsFamilyClosure
