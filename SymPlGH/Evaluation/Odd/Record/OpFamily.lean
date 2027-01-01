module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapReadout

@[expose] public section

attribute [local simp] Function.swap

/-!
# Families of operators on the span of a family of vectors

Lemma 15.24 (on a neutral list `C_I = D_I H_I D_I` is used with the full restricted tracial metric; for a
compressed basis matrix `B`, an operator stored by matrix elements `F = B^*TB` has action matrix `G⁻¹F`); for
Lemma 15.24 the compressed corner algebra is carried through its action on the span of the family of the physical
corner.

An operator `A` is read on a linearly independent family `h` through the vector `opStack h A` of its values
`(i, p) ↦ (A h_i)(p)`. The trace form of two such vectors is `∑_i tr((A h_i)^* (B h_i))` (`trForm_opStack`), an
anisotropic form on the operators restricted to the span of `h`; when `B` maps the span of `h` to itself it is read off
the block tables of `A` and `B` on `h` through the inverse Gram matrix of `h` (`trForm_opStack_eq`, Lemma 15.24: the
action matrix is $G^{-1}F$). A relation between the vectors `opStack h` of operators is the same relation between the
operators on the span (`mul_eq_sum_of_opStack`). So the linear algebra of flagged Gram columns (JoinTrace.lean) applies to
families of operators restricted to a span: their flagged members are linearly independent on the span and every member
is a combination of them (`eq_proj_of_gram` with the identity).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinAlg JoinCore
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-! ## Operators as vectors -/

variable (R) in
/-- **The values of an operator on a family**, as one vector: `(i, p) ↦ (A h_i)(p)`. -/
def opStack {m : Type} [Fintype m] {n : ℕ} (h : Fin n → Matrix m (R.Reg × Unit) L.K) (A : Matrix m m L.K) :
    Matrix (Fin n × m) (R.Reg × Unit) L.K :=
  Matrix.of fun ip q => (A * h ip.1) ip.2 q

/-- The trace form as a sum over the entries. -/
theorem trForm_eq_sum_entries {m : Type} [Fintype m] (X Y : Matrix m (R.Reg × Unit) L.K) :
    trForm R X Y = ∑ r, ∑ q, R.conj (X r q) * Y r q := by
  simp only [trForm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, RecordDatum.adj, Matrix.map_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- **The trace form of two stacked operators** is the sum over the family of the trace forms of their values. -/
theorem trForm_opStack {m : Type} [Fintype m] {n : ℕ} (h : Fin n → Matrix m (R.Reg × Unit) L.K)
    (A B : Matrix m m L.K) :
    trForm R (opStack R h A) (opStack R h B) = ∑ i, trForm R (A * h i) (B * h i) := by
  rw [trForm_eq_sum_entries, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trForm_eq_sum_entries]
  rfl

include laws in
/-- **The trace form is Hermitian.** -/
theorem trForm_conj_symm {m : Type} [Fintype m] (X Y : Matrix m (R.Reg × Unit) L.K) :
    trForm R X Y = R.conj (trForm R Y X) := by
  have htr : ∀ M : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K, Matrix.trace (R.adj M) = R.conj (Matrix.trace M) :=
    fun M => by simp [Matrix.trace, RecordDatum.adj, map_sum]
  unfold trForm
  rw [← htr, R.adj_mul, R.adj_adj laws]

/-- **The trace of the block table of an operator on a family** is the trace form of a member with the image of
another. -/
theorem gtr_blocksOf {m : Type} [Fintype m] [DecidableEq m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (X : Matrix m m L.K) (j j' : Fin n) : gtr (blocksOf R f X) j j' = trForm R (f j) (X * f j') := by
  simp only [gtr, blocksOf, trForm, Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_assoc]
  rw [Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  exact Fintype.sum_equiv (Fintype.equivFin R.Reg).symm _ _ fun _ => rfl

include laws in
/-- **The coordinates of a vector in the span of an independent family**: `v = ∑_l (G⁻¹ (tr(h_k^* v))_k)_l h_l`
(Lemma 15.24: the coordinate of a projected ambient vector is `G⁻¹ B^* e_i`, here with no projection). -/
theorem eq_sum_coord {m : Type} [Fintype m] [DecidableEq m] {n : ℕ} (h : Fin n → Matrix m (R.Reg × Unit) L.K)
    (hli : LinearIndependent L.K h) (v : Matrix m (R.Reg × Unit) L.K) (hv : v ∈ Submodule.span L.K (Set.range h)) :
    ∑ l, ((gramMat R h)⁻¹ *ᵥ fun k => trForm R (h k) v) l • h l = v := by
  have hunit : IsUnit (gramMat R h).det := isUnit_gramMat laws h hli
  have key := eq_proj_of_gram laws (1 : Matrix m m L.K) (R.adj_one) h (fun i => Matrix.one_mul _) v
    (by rwa [Matrix.one_mul]) ((gramMat R h)⁻¹ *ᵥ fun k => trForm R (h k) v) ?_
  · rwa [Matrix.one_mul] at key
  · have e : gramMat R h *ᵥ ((gramMat R h)⁻¹ *ᵥ fun k => trForm R (h k) v) = fun k => trForm R (h k) v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    intro i
    exact congrFun e i

include laws in
/-- **The trace form of two stacked operators, from their block tables** (Lemma 15.24: the action matrix is
$G^{-1}F$): when `B` maps the span of `h` to itself,
`⟨opStack h A, opStack h B⟩ = ∑_i ∑_l conj(tr(h_l^* A h_i)) (G⁻¹ (tr(h_k^* B h_i))_k)_l`. -/
theorem trForm_opStack_eq {m : Type} [Fintype m] [DecidableEq m] {n : ℕ} (h : Fin n → Matrix m (R.Reg × Unit) L.K)
    (hli : LinearIndependent L.K h) (A B : Matrix m m L.K)
    (hB : ∀ i, B * h i ∈ Submodule.span L.K (Set.range h)) :
    trForm R (opStack R h A) (opStack R h B) =
      ∑ i, ∑ l, R.conj (trForm R (h l) (A * h i)) *
        ((gramMat R h)⁻¹ *ᵥ fun k => trForm R (h k) (B * h i)) l := by
  rw [trForm_opStack]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← eq_sum_coord laws h hli (B * h i) (hB i)]
  rw [trForm_sum_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [trForm_conj_symm laws (A * h i) (h l), mul_comm]

/-- **A relation between stacked operators is the relation between the operators on the span.** -/
theorem mul_eq_sum_of_opStack {m : Type} [Fintype m] [DecidableEq m] {n K : ℕ}
    (h : Fin n → Matrix m (R.Reg × Unit) L.K) (A : Matrix m m L.K) (B : Fin K → Matrix m m L.K) (κ : Fin K → L.K)
    (hY : opStack R h A = ∑ k, κ k • opStack R h (B k)) :
    ∀ X ∈ Submodule.span L.K (Set.range h), A * X = ∑ k, κ k • (B k * X) := by
  have hi : ∀ i, A * h i = ∑ k, κ k • (B k * h i) := by
    intro i
    ext p q
    have := congrFun (congrFun hY (i, p)) q
    simpa [opStack, Matrix.sum_apply] using this
  intro X hX
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hi i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Matrix.mul_add, hx, hy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_add, smul_add]
  | smul c x _ hx =>
    rw [Matrix.mul_smul, hx, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, smul_comm]

include laws in
/-- **The flagged members of a family of operators on a span**: every member agrees on the span of `h` with the
combination of the flagged members (the flagged columns of the Gram matrix of the stacked operators) with the
coordinates of the Gram solve. -/
theorem mul_eq_sum_flagged {m : Type} [Fintype m] [DecidableEq m] {n N : ℕ}
    (h : Fin n → Matrix m (R.Reg × Unit) L.K) (A : Fin N → Matrix m m L.K) (c : Fin N) :
    ∀ X ∈ Submodule.span L.K (Set.range h),
      A c * X = ∑ k, ((gramMat R (VerificationData.selFam fun c => opStack R h (A c)))⁻¹ *ᵥ
        fun k' => trForm R (VerificationData.selFam (fun c => opStack R h (A c)) k') (opStack R h (A c))) k •
          (A ((sel₁ (blocksOf R (fun c => opStack R h (A c)) 1)).get k) * X) := by
  refine mul_eq_sum_of_opStack h (A c) _ _ ?_
  have hspan : opStack R h (A c) ∈ Submodule.span L.K (Set.range (VerificationData.selFam fun c => opStack R h (A c))) := by
    rw [VerificationData.span_selFam (laws := laws)]
    exact Submodule.subset_span ⟨c, rfl⟩
  exact (eq_sum_coord laws _ (VerificationData.linearIndependent_selFam _) _ hspan).symm

end SymPlGH.Evaluation.Odd.Record
