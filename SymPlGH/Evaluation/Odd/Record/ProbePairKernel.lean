module

public import SymPlGH.Evaluation.Odd.Record.LoopProbe
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLiftedRows

@[expose] public section

attribute [local simp] Function.swap

/-!
# The kernel of a state at two readings of one list, and parallel columns

Lemma 12.7 (the trace kernel `G(λ, μ) = Tr(M_λ M_μ)`, `M_λ` of the form `x x*` at the
column; on nonzero rows `G` is positive exactly for parallel rows of one summand), Lemma 15.21,
read in the labelled frame of Lemmas 13.25 and 13.27.

At a right lift `ρ` and a block `b`, write `Z_λ = X_λ · e` for the value at the unit of a state at the reading `λ`
times the column `e` of the first matrix unit `e_(b,0,0)`.

* `twPairCoef`, `twColMat_mul_pair_mul_twColMat`, `adj_twCol_mul_twCol`: **`Z_λ† Z_μ` is the coordinate `c(μ, λ)` of
  the closed value `X_λ† X_μ` at `e_(b,0,0)` times the column**, for any two readings: `e x e = x_(b,0,0) e`.
* `pair_mul_twColMat_comm`, `twKernAt_eq_conj_mul`: **between readings of one list** `X_λ† X_μ` is twisted by `1`,
  so it commutes with the column, and the kernel at the column is `conj c(μ, λ) · c(μ, λ)`.
* `twKernAt_ne_zero_of_twCol_smul`, `twCol_smul_of_twKernAt_ne_zero`: **between readings of one list the kernel at the
  column is nonzero exactly when the columns `Z_λ, Z_μ` are nonzero and parallel** (Lemma 12.7), the converse using that
  the kernel has one nonzero value on the readings of one list (Lemma 15.21): then the Gram operators agree, and
  `c(μ, μ) Z_μ = Z_μ Z_μ† Z_μ = Z_λ Z_λ† Z_μ = c(μ, λ) Z_λ`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (OneNonzeroValue)
open scoped BigOperators Kronecker ComplexOrder

namespace LiftedLetters

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} (M : MoritaLines R laws)

/-! ## Left multiplications on the reference of a closed word -/

variable {T} in
/-- The left multiplication by an element on the reference of a closed word. -/
def closedL (x : R.Reg → L.K) : Matrix (R.Reg × WordIdx T.dim []) (R.Reg × WordIdx T.dim []) L.K :=
  Matrix.of fun p q => R.leftMul x p.1 q.1

variable {T} in
include laws in
/-- Closed left multiplications are multiplicative. -/
theorem closedL_mul_closedL (x y : R.Reg → L.K) :
    closedL (T := T) x * closedL y = closedL (R.prod x y) := by
  have h := RecordDatum.leftMul_mul_leftMul laws x y
  ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
  have := congrFun (congrFun h i) j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, closedL, Matrix.of_apply] at this ⊢
  exact this

variable {T} in
/-- Closed left multiplication commutes with scalar multiplication. -/
theorem closedL_smul (k : L.K) (x : R.Reg → L.K) : closedL (T := T) (k • x) = k • closedL x := by
  ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
  simp only [closedL, Matrix.of_apply, Matrix.smul_apply, RecordDatum.leftMul_smul]

variable {T} in
/-- The twisted column matrix of a block is the closed left multiplication by its corner. -/
theorem twColMat_eq_closedL (b : Fin M.blocks) : twColMat (T := T) M b = closedL (M.corner b) := rfl

variable {T} in
include laws in
/-- **A right-linear closed map is the left multiplication by its value at the unit.** -/
theorem eq_closedL_of_rightLin {X : Matrix (R.Reg × WordIdx T.dim []) (R.Reg × WordIdx T.dim []) L.K}
    (hR : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K) X) :
    X = closedL (fun s => (X *ᵥ twUnitVec (R := R) (T := T)) (s, ())) := by
  ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  rw [R.closed_eq_leftMul laws hR i b]
  simp only [closedL, Matrix.of_apply, RecordDatum.leftMul_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  simp only [Matrix.mulVec, dotProduct, twUnitVec, Fintype.sum_prod_type, Fintype.sum_unique]
  exact Finset.sum_congr rfl fun u _ => mul_comm _ _

/-! ## The coefficient of two readings at a column -/

variable {T}

/-- The adjoint of a scalar multiple. -/
theorem adj_smul_eq {m k : Type} (a : L.K) (X : Matrix m k L.K) : R.adj (a • X) = R.conj a • R.adj X := by
  ext i j
  simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

include laws in
/-- `(Z Z†)` read in `ℂ` is the Gram matrix of `Z` read in `ℂ`. -/
theorem map_mul_adj {m k : Type} [Fintype k] (Z : Matrix m k L.K) :
    (Z * R.adj Z).map L.complexEmbedding = Z.map L.complexEmbedding * (Z.map L.complexEmbedding)ᴴ := by
  rw [Matrix.map_mul, R.map_adj_embedding laws]

variable (T laws mat A hreaders) in
/-- **The coefficient of two readings of a state at a column**: the coordinate at the first matrix unit of the block
`b` of the closed value `X_λ† X_μ` at the unit, `X` the values at the unit at the right lift `ρ`. -/
def twPairCoef (ρ : H) (b : Fin M.blocks) {w : List (Fin n)} (P : Expr S [] w)
    (μ lam : Expr.Labels R.Perms readers P) : L.K :=
  M.coord (fun s => ((R.adj (T.unitL laws mat A readers hreaders ρ P lam) *
    T.unitL laws mat A readers hreaders ρ P μ) *ᵥ twUnitVec (R := R) (T := T)) (s, ())) b ⟨0, M.size_pos b⟩
      ⟨0, M.size_pos b⟩

/-- The closed value `X_λ† X_μ` of two readings of a state is right linear. -/
theorem pair_rightLin (hA : TwistLaws R A act) (ρ : H) {w : List (Fin n)} (P : Expr S [] w)
    (μ lam : Expr.Labels R.Perms readers P) :
    RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K)
      (R.adj (T.unitL laws mat A readers hreaders ρ P lam) * T.unitL laws mat A readers hreaders ρ P μ) :=
  (RecordDatum.rightLin_adj_of_unitary laws (T.wordPassageAt_cinv_eq_adj laws _ _)
    (T.wordPassageAt_cinv_eq_adj laws _ _) (T.unitL_rightLin hA ρ P lam)).mul (T.unitL_rightLin hA ρ P μ)

/-- **The column sandwiches the closed value of two readings to its coefficient** (`e x e = x_(b,0,0) e`). -/
theorem twColMat_mul_pair_mul_twColMat (hA : TwistLaws R A act) (ρ : H) (b : Fin M.blocks) {w : List (Fin n)}
    (P : Expr S [] w) (μ lam : Expr.Labels R.Perms readers P) :
    twColMat (T := T) M b * (R.adj (T.unitL laws mat A readers hreaders ρ P lam) *
        T.unitL laws mat A readers hreaders ρ P μ) * twColMat (T := T) M b =
      twPairCoef laws T mat A hreaders M ρ b P μ lam • twColMat (T := T) M b := by
  rw [eq_closedL_of_rightLin (laws := laws) (pair_rightLin (mat := mat) (hreaders := hreaders) hA ρ P μ lam),
    twColMat_eq_closedL, closedL_mul_closedL (laws := laws), closedL_mul_closedL (laws := laws),
    M.corner_sandwich, closedL_smul]
  rfl

/-- **The product of the columns of two readings is their coefficient times the column**: `Z_λ† Z_μ = c(μ, λ) e`. -/
theorem adj_twCol_mul_twCol (hA : TwistLaws R A act) (ρ : H) (b : Fin M.blocks) {w : List (Fin n)}
    (P : Expr S [] w) (μ lam : Expr.Labels R.Perms readers P) :
    R.adj (T.unitL laws mat A readers hreaders ρ P lam * twColMat (T := T) M b) *
        (T.unitL laws mat A readers hreaders ρ P μ * twColMat (T := T) M b) =
      twPairCoef laws T mat A hreaders M ρ b P μ lam • twColMat (T := T) M b := by
  rw [RecordDatum.adj_mul, adj_twColMat,
    ← twColMat_mul_pair_mul_twColMat (T := T) (mat := mat) (hreaders := hreaders) M hA ρ b P μ lam]
  simp only [Matrix.mul_assoc]

/-- A column times the column is the column. -/
theorem twCol_mul_twColMat (ρ : H) (b : Fin M.blocks) {w : List (Fin n)} (P : Expr S [] w)
    (lam : Expr.Labels R.Perms readers P) :
    T.unitL laws mat A readers hreaders ρ P lam * twColMat (T := T) M b * twColMat (T := T) M b =
      T.unitL laws mat A readers hreaders ρ P lam * twColMat (T := T) M b := by
  rw [Matrix.mul_assoc, twColMat_mul_twColMat]

/-- **A nonzero column has a nonzero coefficient with itself.** -/
theorem twPairCoef_self_ne_zero (hA : TwistLaws R A act) (ρ : H) (b : Fin M.blocks) {w : List (Fin n)}
    (P : Expr S [] w) (lam : Expr.Labels R.Perms readers P)
    (hz : T.unitL laws mat A readers hreaders ρ P lam * twColMat (T := T) M b ≠ 0) :
    twPairCoef laws T mat A hreaders M ρ b P lam lam ≠ 0 := by
  intro h0
  apply hz
  apply RecordDatum.adj_mul_self_eq_zero laws
  rw [adj_twCol_mul_twCol (T := T) (mat := mat) (hreaders := hreaders) M hA ρ b P lam lam, h0, zero_smul]

/-! ## Two readings of one list -/

/-- **Between readings of one list the closed value of two readings commutes with the column**: it is twisted by
`1`. -/
theorem pair_mul_twColMat_comm (hA : TwistLaws R A act) (ρ : H) (b : Fin M.blocks) {w : List (Fin n)}
    (P : Expr S [] w) (μ lam : Expr.Labels R.Perms readers P) (htop : Expr.top P lam = Expr.top P μ) :
    (R.adj (T.unitL laws mat A readers hreaders ρ P lam) * T.unitL laws mat A readers hreaders ρ P μ) *
        twColMat (T := T) M b =
      twColMat (T := T) M b * (R.adj (T.unitL laws mat A readers hreaders ρ P lam) *
        T.unitL laws mat A readers hreaders ρ P μ) := by
  have hl : R.TwistedBy laws (storedList R A (Expr.top P lam) (nodeTwist T.σ [] w ρ))
      (T.unitL laws mat A readers hreaders ρ P lam) :=
    twX_twistedBy R laws T mat A readers (T.liftedReader readers hreaders) hA ρ P lam
  have hm : R.TwistedBy laws (storedList R A (Expr.top P μ) (nodeTwist T.σ [] w ρ))
      (T.unitL laws mat A readers hreaders ρ P μ) :=
    twX_twistedBy R laws T mat A readers (T.liftedReader readers hreaders) hA ρ P μ
  rw [htop] at hl
  have hY : R.TwistedBy laws 1
      (R.adj (T.unitL laws mat A readers hreaders ρ P lam) * T.unitL laws mat A readers hreaders ρ P μ) := by
    have := (hl.adj laws (storedList_mulHom laws hA _ _) (storedList_adj_mul laws hA _ _)).mul hm
    rwa [storedList_adj_mul laws hA] at this
  have h := hY (M.corner b)
  rw [Matrix.one_mulVec] at h
  have hr : (leftMulR (R.regAlgebra laws) (M.corner b) ⊗ₖ
      (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K)) = twColMat (T := T) M b := by
    ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    simp [twColMat, leftMulR, RecordDatum.leftMul, RecordDatum.regAlgebra, Matrix.kroneckerMap_apply]
  rw [hr] at h
  exact h

/-- **Between readings of one list the closed value of two readings acts on the column by its coefficient.** -/
theorem pair_mul_twColMat (hA : TwistLaws R A act) (ρ : H) (b : Fin M.blocks) {w : List (Fin n)}
    (P : Expr S [] w) (μ lam : Expr.Labels R.Perms readers P) (htop : Expr.top P lam = Expr.top P μ) :
    (R.adj (T.unitL laws mat A readers hreaders ρ P lam) * T.unitL laws mat A readers hreaders ρ P μ) *
        twColMat (T := T) M b =
      twPairCoef laws T mat A hreaders M ρ b P μ lam • twColMat (T := T) M b := by
  set Y := R.adj (T.unitL laws mat A readers hreaders ρ P lam) * T.unitL laws mat A readers hreaders ρ P μ with hY
  calc Y * twColMat (T := T) M b = Y * (twColMat (T := T) M b * twColMat (T := T) M b) := by
        rw [twColMat_mul_twColMat]
    _ = Y * twColMat (T := T) M b * twColMat (T := T) M b := (Matrix.mul_assoc _ _ _).symm
    _ = twColMat (T := T) M b * Y * twColMat (T := T) M b := by
        rw [pair_mul_twColMat_comm (T := T) (mat := mat) (hreaders := hreaders) M hA ρ b P μ lam htop]
    _ = twPairCoef laws T mat A hreaders M ρ b P μ lam • twColMat (T := T) M b :=
        twColMat_mul_pair_mul_twColMat (T := T) (mat := mat) (hreaders := hreaders) M hA ρ b P μ lam

/-- **The kernel at a column between readings of one list** (Lemma 12.7: `G(λ, μ) = |⟨t_λ, t_μ⟩|²`): it is
`conj c(μ, λ) · c(μ, λ)`. -/
theorem twKernAt_eq_conj_mul (hA : TwistLaws R A act) (ρ : H) (b : Fin M.blocks) {w : List (Fin n)}
    (P : Expr S [] w) (μ lam : Expr.Labels R.Perms readers P) (htop : Expr.top P lam = Expr.top P μ) :
    twKernAt R laws T mat A readers (T.liftedReader readers hreaders) M ρ b P μ lam =
      R.conj (twPairCoef laws T mat A hreaders M ρ b P μ lam) * twPairCoef laws T mat A hreaders M ρ b P μ lam := by
  have hYc := pair_mul_twColMat (T := T) (mat := mat) (hreaders := hreaders) M hA ρ b P μ lam htop
  have hcY := twColMat_mul_pair_mul_twColMat (T := T) (mat := mat) (hreaders := hreaders) M hA ρ b P μ lam
  have h1 := twKernAt_mul_trace (mat := mat) (M := M) hA (T.rightLin_liftedReader laws readers hreaders) ρ b P μ lam
  simp only [twX_liftedReader] at h1
  generalize twPairCoef laws T mat A hreaders M ρ b P μ lam = c at hYc hcY ⊢
  generalize R.adj (T.unitL laws mat A readers hreaders ρ P lam) * T.unitL laws mat A readers hreaders ρ P μ = Y
    at hYc hcY h1
  have e1 : (R.adj Y * twColMat (T := T) M b).trace = R.conj c * (twColMat (T := T) M b).trace := by
    calc (R.adj Y * twColMat (T := T) M b).trace
        = (R.adj Y * twColMat (T := T) M b * twColMat (T := T) M b).trace := by
          rw [Matrix.mul_assoc, twColMat_mul_twColMat]
      _ = (twColMat (T := T) M b * (R.adj Y * twColMat (T := T) M b)).trace := Matrix.trace_mul_comm _ _
      _ = (R.adj (twColMat (T := T) M b * Y * twColMat (T := T) M b)).trace := by
          rw [RecordDatum.adj_mul, RecordDatum.adj_mul, adj_twColMat]
      _ = R.conj c * (twColMat (T := T) M b).trace := by
          rw [hcY, adj_smul_eq, Matrix.trace_smul, smul_eq_mul, adj_twColMat]
  have htr : (R.adj Y * Y * twColMat (T := T) M b).trace = c * R.conj c * (twColMat (T := T) M b).trace := by
    rw [Matrix.mul_assoc, hYc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, e1, mul_assoc]
  rw [htr] at h1
  have hne : (twColMat (T := T) M b).trace ≠ 0 := fun h0 => by
    have := emb_trace_twColMat_pos (T := T) M b
    rw [h0, map_zero] at this
    exact lt_irrefl _ this
  rw [mul_right_cancel₀ hne h1, mul_comm]

/-- **Parallel nonzero columns of two readings of one list have a nonzero kernel at the column** (Lemma 12.7). -/
theorem twKernAt_ne_zero_of_twCol_smul (hA : TwistLaws R A act) (ρ : H) (b : Fin M.blocks) {w : List (Fin n)}
    (P : Expr S [] w) (μ lam : Expr.Labels R.Perms readers P) (htop : Expr.top P lam = Expr.top P μ)
    (hz : T.unitL laws mat A readers hreaders ρ P lam * twColMat (T := T) M b ≠ 0) {u : L.K} (hu : u ≠ 0)
    (hpar : T.unitL laws mat A readers hreaders ρ P μ * twColMat (T := T) M b =
      u • (T.unitL laws mat A readers hreaders ρ P lam * twColMat (T := T) M b)) :
    twKernAt R laws T mat A readers (T.liftedReader readers hreaders) M ρ b P μ lam ≠ 0 := by
  have h1 := adj_twCol_mul_twCol (T := T) (mat := mat) (hreaders := hreaders) M hA ρ b P μ lam
  rw [hpar, Matrix.mul_smul, adj_twCol_mul_twCol (T := T) (mat := mat) (hreaders := hreaders) M hA ρ b P lam lam,
    smul_smul] at h1
  have hs := twPairCoef_self_ne_zero (T := T) (mat := mat) (hreaders := hreaders) M hA ρ b P lam hz
  rw [twKernAt_eq_conj_mul (T := T) (mat := mat) (hreaders := hreaders) M hA ρ b P μ lam htop]
  generalize twPairCoef laws T mat A hreaders M ρ b P μ lam = c at h1 ⊢
  generalize twPairCoef laws T mat A hreaders M ρ b P lam lam = c₀ at h1 hs
  have hc : c = u * c₀ := by
    by_contra hne
    apply twColMat_ne_zero (T := T) M b
    have h2 : (c - u * c₀) • twColMat (T := T) M b = 0 := by rw [sub_smul, ← h1, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
  have hp : c ≠ 0 := by rw [hc]; exact mul_ne_zero hu hs
  exact mul_ne_zero ((map_ne_zero R.conj).mpr hp) hp

/-- **A nonzero kernel at a column between two readings of one list makes their columns nonzero and parallel** (Lemma
12.7: a positive cross value attains equality in the Cauchy–Schwarz inequality), when the kernel has one nonzero value
on the readings of that list (Lemma 15.21). -/
theorem twCol_smul_of_twKernAt_ne_zero (hA : TwistLaws R A act) (ρ : H) (b : Fin M.blocks) {w : List (Fin n)}
    (P : Expr S [] w) (μ lam : Expr.Labels R.Perms readers P) (htop : Expr.top P lam = Expr.top P μ)
    (hR1 : OneNonzeroValue fun (x y : {ℓ // (twGramKernelAt R laws T mat A readers (T.liftedReader readers hreaders) M
        hA (T.rightLin_liftedReader laws readers hreaders) ρ b P).top ℓ =
          twTopLabel readers P μ}) =>
      L.complexEmbedding ((twGramKernelAt R laws T mat A readers (T.liftedReader readers hreaders) M hA
        (T.rightLin_liftedReader laws readers hreaders) ρ b P).kern y.1 x.1))
    (hk : twKernAt R laws T mat A readers (T.liftedReader readers hreaders) M ρ b P μ lam ≠ 0) :
    T.unitL laws mat A readers hreaders ρ P lam * twColMat (T := T) M b ≠ 0 ∧
      ∃ u : L.K, u ≠ 0 ∧ T.unitL laws mat A readers hreaders ρ P μ * twColMat (T := T) M b =
        u • (T.unitL laws mat A readers hreaders ρ P lam * twColMat (T := T) M b) := by
  set Gk := twGramKernelAt R laws T mat A readers (T.liftedReader readers hreaders) M hA
    (T.rightLin_liftedReader laws readers hreaders) ρ b P with hGk
  have htop' : Gk.top lam = Gk.top μ := by
    change twTopLabel readers P lam = twTopLabel readers P μ
    rw [twTopLabel_eq_top readers P lam, twTopLabel_eq_top readers P μ]
    exact htop
  obtain ⟨hgl, hgm⟩ := Gk.gram_ne_zero_of_kern htop' hk
  have hzl : T.unitL laws mat A readers hreaders ρ P lam * twColMat (T := T) M b ≠ 0 :=
    (twGramAt_ne_zero_iff M ρ b P lam).mp hgl
  have hzm : T.unitL laws mat A readers hreaders ρ P μ * twColMat (T := T) M b ≠ 0 :=
    (twGramAt_ne_zero_iff M ρ b P μ).mp hgm
  have hgeq : Gk.gram lam = Gk.gram μ :=
    (Gk.kern_ne_zero_iff_gram_eq (twTopLabel readers P μ) hR1 ⟨lam, htop'⟩ ⟨μ, rfl⟩ hgl hgm).mp hk
  have hgeq' : (T.unitL laws mat A readers hreaders ρ P lam * twColMat (T := T) M b).map L.complexEmbedding *
      ((T.unitL laws mat A readers hreaders ρ P lam * twColMat (T := T) M b).map L.complexEmbedding)ᴴ =
      (T.unitL laws mat A readers hreaders ρ P μ * twColMat (T := T) M b).map L.complexEmbedding *
      ((T.unitL laws mat A readers hreaders ρ P μ * twColMat (T := T) M b).map L.complexEmbedding)ᴴ := hgeq
  have hmm := adj_twCol_mul_twCol (T := T) (mat := mat) (hreaders := hreaders) M hA ρ b P μ μ
  have hml := adj_twCol_mul_twCol (T := T) (mat := mat) (hreaders := hreaders) M hA ρ b P μ lam
  have hcm := twPairCoef_self_ne_zero (T := T) (mat := mat) (hreaders := hreaders) M hA ρ b P μ hzm
  have hcl := twCol_mul_twColMat (T := T) (mat := mat) (A := A) (hreaders := hreaders) M ρ b P lam
  have hcm' := twCol_mul_twColMat (T := T) (mat := mat) (A := A) (hreaders := hreaders) M ρ b P μ
  generalize twPairCoef laws T mat A hreaders M ρ b P μ μ = cmm at hmm hcm
  generalize twPairCoef laws T mat A hreaders M ρ b P μ lam = cml at hml
  generalize T.unitL laws mat A readers hreaders ρ P lam * twColMat (T := T) M b = Zl at hzl hgeq' hml hcl ⊢
  generalize T.unitL laws mat A readers hreaders ρ P μ * twColMat (T := T) M b = Zm at hzm hgeq' hmm hml hcm' ⊢
  have hsq : Zl * R.adj Zl = Zm * R.adj Zm := by
    have e : (Zl * R.adj Zl).map L.complexEmbedding = (Zm * R.adj Zm).map L.complexEmbedding := by
      rw [map_mul_adj (laws := laws), map_mul_adj (laws := laws)]
      exact hgeq'
    ext i j
    have := congrFun (congrFun e i) j
    simp only [Matrix.map_apply] at this
    exact L.complexEmbedding.injective this
  have key : cmm • Zm = cml • Zl := by
    have e1 : Zm * (R.adj Zm * Zm) = Zl * (R.adj Zl * Zm) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hsq]
    rw [hmm, hml, Matrix.mul_smul, Matrix.mul_smul, hcl, hcm'] at e1
    exact e1
  have e2 : Zm = (cmm⁻¹ * cml) • Zl := by
    rw [← smul_smul, ← key, smul_smul, inv_mul_cancel₀ hcm, one_smul]
  refine ⟨hzl, cmm⁻¹ * cml, fun h0 => hzm ?_, e2⟩
  rw [e2, h0, zero_smul]

/-! ## The column of the bent probe -/

section Bend

variable (dual : Fin n → Fin n) (cupL : ∀ a, Expr S [] [dual a, a])

end Bend

end LiftedLetters

/-! ## Selected words that differ -/

/-- **Two selected words with the same letters and the same positions are equal.** -/
theorem TSel.eq_of_letters_pos {n : ℕ} {readers : Fin n → ℕ} :
    ∀ {tu tu' : TSel readers}, tu.letters = tu'.letters → (∀ k < tu.length, tu.pos k = tu'.pos k) → tu = tu'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | ⟨a, i⟩ :: rest, ⟨a', i'⟩ :: rest', h, hp => by
      simp only [TSel.letters, List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, hr⟩ := h
      have h0 := hp 0 (by simp)
      simp only [TSel.pos, List.getElem?_cons_zero, Option.map_some, Option.getD_some] at h0
      have hrest : rest = rest' := TSel.eq_of_letters_pos hr (fun k hk => by
        have := hp (k + 1) (by simp; omega)
        simpa [TSel.pos] using this)
      rw [Fin.ext h0, hrest]

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {readers : Fin n → ℕ}

variable {laws : R.Laws} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

end LiftedLetters

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- A combination of two maps twisted by one matrix is twisted by it. -/
theorem TwistedBy.sub_smul {laws : R.Laws} {φ : Matrix R.Reg R.Reg L.K} {V Y : Type} [Fintype V] [Fintype Y]
    [DecidableEq V] [DecidableEq Y] {U U' : Matrix (R.Reg × V) (R.Reg × Y) L.K} (hU : R.TwistedBy laws φ U)
    (hU' : R.TwistedBy laws φ U') (u : L.K) : R.TwistedBy laws φ (U - u • U') := by
  intro x
  rw [Matrix.sub_mul, Matrix.smul_mul, hU x, hU' x, Matrix.mul_sub, Matrix.mul_smul]

end RecordDatum

/-! ## Parallel selected columns -/

namespace WordLines

open SymPlGH.Record.Direct (readsOn)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} (W : WordLines M)
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers}

end WordLines

end SymPlGH.Evaluation.Odd.Record
