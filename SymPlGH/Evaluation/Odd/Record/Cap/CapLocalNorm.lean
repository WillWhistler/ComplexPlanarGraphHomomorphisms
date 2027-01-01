module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalRule
public import SymPlGH.Evaluation.Odd.Record.Cap.CapDoubled
public import SymPlGH.Evaluation.Odd.Record.RootScalarAt
public import SymPlGH.Evaluation.Odd.Record.UnitComponents

@[expose] public section

attribute [local simp] Function.swap

/-!
# The squared norm before a local cap as the record of the doubled prefix

See Section 15. The
spine state before the `j`-th cap is the value at the unit of the prefix applied to the column of `L_h` as soon as
the last label of the prefix is `1` (`spineMat_eq_termX_prefixL`; the other comp labels are free). With the scalar
assertion at the root for the square `X^* X` of the value `X` of the prefix (`RootScalarAt`, applied once, at the
record term `X`), the sum of the squared norms of `X` at the columns of `L_h` is `Tr(L_h)` times the sum over the
inner labels of the adjoint coupons of the records of the doubled expression `P ; P†`, for any expression `P`
(`sum_normSqL_termX`); at the prefix this is the squared norm before the cap (`sum_normSqL_eq_doubledAt`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Evaluation.Summation
open scoped ComplexOrder

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- The last label of the prefix of depth `j`: the comp label of the node after the `j`-th layer. -/
def lastLab : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v), Expr.Labels R.Perms R.readerCount c → ℕ →
    R.Perms
  | _, _, .comp _ _, ℓ, 0 => ℓ.1
  | _, _, .comp _ rest, ℓ, j + 1 => lastLab rest ℓ.2.2 j
  | _, _, _, _, _ => 1

open Classical in
/-- **The matrix of the spine is the value at the unit of the prefix** when the last label of the prefix is `1`. -/
theorem spineMat_eq_termX_prefixL : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (j : ℕ), j < R.capCount c → R.lastLab c ℓ j = 1 →
      HEq (R.spineMat laws c ℓ j).2 (R.termX laws (R.spinePrefix c j).2 (R.spinePrefixLabels c ℓ j))
  | u, _, .comp m rest, ℓ, 0, _, hℓ => by
    have h1 : R.termX laws (Expr.id (S := R.signature) u) ℓ.1 = 1 := by
      rw [R.atUnit_term_id laws]
      simp only [lastLab] at hℓ
      simp [hℓ]
    exact heq_of_eq h1.symm
  | _, _, .comp m rest, ℓ, j + 1, hj, hℓ => by
    have hj' : j < R.capCount rest := by simpa [capCount] using hj
    have ih := spineMat_eq_termX_prefixL rest ℓ.2.2 j hj' hℓ
    have hrest : R.restCond rest ℓ.2.2 := by
      cases rest with
      | comp _ _ => trivial
      | coupon _ => simp [capCount] at hj'
      | id _ => simp [capCount] at hj'
      | read _ => simp [capCount] at hj'
      | tensor _ _ => simp [capCount] at hj'
    change HEq ((R.spineMat laws rest ℓ.2.2 j).2 * (if R.LayerCond m rest ℓ then R.termX laws m ℓ.2.1 else 0))
      (R.termX laws (Expr.comp m (R.spinePrefix rest j).2) (ℓ.1, ℓ.2.1, R.spinePrefixLabels rest ℓ.2.2 j))
    rw [R.atUnit_term_comp laws, R.topLabel_spinePrefix]
    have e : (if R.topLabel rest ℓ.2.2 * R.topLabel m ℓ.2.1 = ℓ.1 then
        R.termX laws (R.spinePrefix rest j).2 (R.spinePrefixLabels rest ℓ.2.2 j) * R.termX laws m ℓ.2.1 else 0) =
        R.termX laws (R.spinePrefix rest j).2 (R.spinePrefixLabels rest ℓ.2.2 j) *
          (if R.LayerCond m rest ℓ then R.termX laws m ℓ.2.1 else 0) := by
      simp only [LayerCond, hrest, and_true]
      split_ifs <;> simp
    rw [e]
    exact R.heq_mul_right ((R.spinePrefix_fst laws rest ℓ.2.2 j).symm) ih _

section Codes

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- **The last label of the prefix is the code at the offset of its node.** -/
theorem encode_getD_spineOffset : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (j : ℕ), j < R.capCount c →
      (Expr.encode code hr c ℓ).getD (R.spineOffset c j) (code 1) = code (R.lastLab c ℓ j)
  | _, _, .comp m rest, ℓ, 0, _ => by
    simp only [spineOffset, lastLab]
    exact R.encode_getD_zero code hr (Expr.comp m rest) ℓ (code 1)
  | _, _, .comp m rest, ℓ, j + 1, hj => by
    have hj' : j < R.capCount rest := by simpa [capCount] using hj
    simp only [spineOffset, lastLab]
    rw [show 1 + Expr.arity m + R.spineOffset rest j = (Expr.arity m + R.spineOffset rest j) + 1 by omega,
      R.encode_comp_getD_succ code hr, List.getD_append_right _ _ _ _ (by rw [Expr.length_encode]; omega),
      Expr.length_encode, Nat.add_sub_cancel_left]
    exact encode_getD_spineOffset rest ℓ.2.2 j hj'
  | _, _, .coupon _, _, _, hj => by simp [capCount] at hj
  | _, _, .id _, _, _, hj => by simp [capCount] at hj
  | _, _, .read _, _, _, hj => by simp [capCount] at hj
  | _, _, .tensor _ _, _, _, hj => by simp [capCount] at hj

end Codes

/-! ### The trace of the local reduced operator -/

section Trace

variable {laws}

/-- Left multiplication by a finite sum is the sum of the left multiplications. -/
theorem leftMul_finsum {ι : Type} (s : Finset ι) (f : ι → R.Reg → L.K) :
    R.leftMul (∑ i ∈ s, f i) = ∑ i ∈ s, R.leftMul (f i) :=
  SymPlGH.Evaluation.Odd.Record.RecordDatum.leftMul_sum ..

/-- Matrices on the empty word multiply as the underlying matrices. -/
theorem unitMat_mul (M N : Matrix R.Reg R.Reg L.K) :
    (Matrix.of fun (p q : R.Reg × WordIdx R.letterDim []) => M p.1 q.1) *
      (Matrix.of fun (p q : R.Reg × WordIdx R.letterDim []) => N p.1 q.1) =
      Matrix.of fun (p q : R.Reg × WordIdx R.letterDim []) => (M * N) p.1 q.1 := by
  ext p q
  simp [Matrix.mul_apply, Fintype.sum_prod_type]

/-- The trace of a matrix on the empty word is the trace of the underlying matrix. -/
theorem trace_unitMat (M : Matrix R.Reg R.Reg L.K) :
    (Matrix.of fun (p q : R.Reg × WordIdx R.letterDim []) => M p.1 q.1).trace = M.trace := by
  simp [Matrix.trace, Fintype.sum_prod_type]

variable (A : R.TermAdjoints laws)

/-- **The squared norms of the value of an expression at the columns of `L_h` are `Tr(L_h)` times the records of
the doubled expression** (for Lemma 15.23), the scalar assertion applied once at the value. -/
theorem sum_normSqL_termX (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root) {v : List (Fin R.letters)}
    (P : Expr R.signature [] v) (hG : A.Good P) (ℓP : Expr.Labels R.Perms R.readerCount P) :
    ∑ s, R.normSqL (R.termX laws P ℓP *ᵥ R.rootStart s) =
      R.rootMat.trace * ∑ x : adjInner A P hG,
        R.recordOf laws (Expr.comp P (adjExpr A P hG)) ((1 : R.Perms), ℓP, adjLabels A P hG ℓP x) := by
  set X := R.termX laws P ℓP with hX
  set γ : adjInner A P hG → R.Reg → L.K := fun x => R.closedVec laws (Expr.comp P (adjExpr A P hG))
    ((1 : R.Perms), ℓP, adjLabels A P hG ℓP x) with hγ
  set z := ∑ x, γ x with hz
  have hXX : R.adj X * X = Matrix.of fun p q => R.leftMul z p.1 q.1 := by
    rw [adj_mul_termX A P hG ℓP]
    simp only [termX_closed_eq laws]
    rw [hz, R.leftMul_finsum]
    ext p q
    simp [Matrix.sum_apply, hγ]
  have hgram : R.gramValue X = z := by
    funext i
    simp only [gramValue, hXX, Matrix.of_apply]
    exact congrFun (leftMul_mulVec_unit laws z) i
  have hcent : R.IsCentral z := R.isCentral_sum _ _ fun x _ => isCentral_closedVec laws _ _ rfl
  have hroot := hRS X (RootTermR.term P ℓP) (by rw [hgram]; exact hcent)
  rw [hgram] at hroot
  have htr : (R.adj X * X * R.rootMat).trace = (∑ i, R.reading i * z i) * R.rootMat.trace := by
    rw [hXX, rootMat, unitMat_mul, leftMul_mul_leftMul laws, hroot, leftMul_smul, trace_unitMat,
      Matrix.trace_smul, smul_eq_mul, ← trace_unitMat]
  have hrec : ∀ x, R.recordOf laws (Expr.comp P (adjExpr A P hG)) ((1 : R.Perms), ℓP, adjLabels A P hG ℓP x) =
      ∑ i, R.reading i * R.prod (γ x) R.root i := by
    intro x
    rw [R.recordOf_eq_weight laws]
    change ∑ s, γ x s * R.rootWeight s = _
    rw [R.rootWeight_sum laws, centralExpect_of_isCentral laws _ (isCentral_closedVec laws _ _ rfl)]
    rfl
  rw [sum_normSqL_rootStart, trace_gram_rootMat laws hself, htr, Finset.sum_congr rfl fun x _ => hrec x, mul_comm]
  congr 1
  have hsum : ∑ x, ∑ i, R.reading i * R.prod (γ x) R.root i = ∑ i, R.reading i * R.prod z R.root i := by
    rw [hz, R.prod_sum_left]
    simp only [Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsum, hroot]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show ∑ i, R.reading i * ((∑ i, R.reading i * z i) * R.root i) =
      (∑ i, R.reading i * z i) * ∑ i, R.reading i * R.root i by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, laws.reading_root, mul_one]

/-- **The squared norms before a cap, with the last label of the prefix `1`, are `Tr(L_h)` times the records of the
doubled prefix** (for Lemma 15.23): the spine state is the value of the prefix at the column of `L_h`. -/
theorem sum_normSqL_eq_doubledAt (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root)
    {v : List (Fin R.letters)} (m : Expr R.signature [] v) (rest : Expr R.signature v [])
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m rest)) (j : ℕ) (hj : j < R.capCount rest)
    (hℓ : R.lastLab (Expr.comp m rest) ℓ (j + 1) = 1) (hG : A.Good (R.spinePrefix (Expr.comp m rest) (j + 1)).2) :
    ∑ s, R.normSqL (R.spineState laws (Expr.comp m rest) ℓ (R.rootStart s) (j + 1)).2 =
      R.rootMat.trace * ∑ x : adjInner A _ hG,
        R.recordOf laws (Expr.comp (R.spinePrefix (Expr.comp m rest) (j + 1)).2
          (adjExpr A (R.spinePrefix (Expr.comp m rest) (j + 1)).2 hG))
          ((1 : R.Perms), R.spinePrefixLabels (Expr.comp m rest) ℓ (j + 1),
            adjLabels A _ hG (R.spinePrefixLabels (Expr.comp m rest) ℓ (j + 1)) x) := by
  have hfst := R.spinePrefix_fst laws (Expr.comp m rest) ℓ (j + 1)
  have hM := R.spineMat_eq_termX_prefixL laws (Expr.comp m rest) ℓ (j + 1) (by simpa [capCount] using hj) hℓ
  have h1 : ∀ s, R.normSqL (R.spineState laws (Expr.comp m rest) ℓ (R.rootStart s) (j + 1)).2 =
      R.normSqL (R.termX laws (R.spinePrefix (Expr.comp m rest) (j + 1)).2
        (R.spinePrefixLabels (Expr.comp m rest) ℓ (j + 1)) *ᵥ R.rootStart s) := by
    intro s
    obtain ⟨hw, hv⟩ := R.spineState_eq_mulVec laws (Expr.comp m rest) ℓ (R.rootStart s) (j + 1)
    exact normSqL_heq (hw.trans hfst.symm) (hv.trans (mulVec_heq hfst.symm hM _))
  rw [Finset.sum_congr rfl fun s _ => h1 s]
  exact R.sum_normSqL_termX A hRS hself _ hG _

end Trace

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
