module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftAdjoint
public import SymPlGH.Evaluation.Odd.Record.TwistKernel
public import SymPlGH.Evaluation.Odd.Record.RootColumn
public import SymPlGH.Evaluation.Odd.Record.RowsRoot
public import SymPlGH.Evaluation.Odd.Record.LoopTransportCodes

@[expose] public section

attribute [local simp] Function.swap

/-!
# The kernel test of a state in the labelled frame, read at the block of the reading

Lemma 12.7 (the port tests: `G(λ, μ) = Tr(M_λ M_μ)`, read at the character of the
column), Section 12 (the reading at the character of the root pair), read
in the labelled frame of Section 14.

The reading `ζ` of the datum is the character of one block `c₀` of the reference (`MoritaLines.exists_readingBlock`).
At the first matrix unit `e` of a block the corner `e R e` is the line of `e`, so a central element acts on the block
by its coordinate there, which at `c₀` is its reading. Hence the trace identity of Lemma 12.7 holds
for the Gram operators
of a state read at the column of `e_(c₀,0,0)` with no assertion on the root:

* `MoritaLines.corner`, `corner_sandwich`, `prod_corner_of_central`, `prod_unit_of_central`,
  `prod_blockUnit_of_central`, `readOf_of_central`: the corner of a block is one-dimensional, a central element is a
  scalar on every block, and at the reading block that scalar is its reading;
* `adj_twColMat`, `twColMat_mul_twColMat`, `twColMat_ne_zero`, `emb_trace_twColMat_pos`,
  `trace_leftMul_mul_twColMat`: the column of `e_(c,0,0)` is a nonzero self-adjoint idempotent with positive trace,
  on which a central element acts by its coordinate;
* `twKernAt`, `kernValue_eq_gramValue`, `twKernAt_one`: the kernel of a state at a column, the coordinate of the
  central value of the square of `X_λ† X_μ` at the first matrix unit of the block; at the reading block and the lift
  `1` it is the root reading `twKern`;
* `twKernAt_mul_trace`, `twTrace_gram_at`: **the trace identity at every column**: between readings of one top list,
  the trace of the product of the Gram operators of a state at the column of `e_(c,0,0)` is its kernel at that column
  times the trace of the column;
* `twGramKernelAt`: the Gram kernel of a state at a column;
* `Expr.maskComp`, `Expr.twInvAt_congr`, `Expr.twInvAt_comp_maskComp`, `Expr.twInvAt_unmasked`: masks of composites;
* `LiftedLetters.closedValue_leftMul`, `isCentral_closedValue`, `twRecord_eq_readOf_of_top`: a right linear closed
  map is the left multiplication by its value at the unit, central when it is twisted by `1`, and the record of a
  closed expression with the top list `1` is the reading of that value;
* `LiftMirrors.kernelE`, `kernelMask`, `kernelLabels`, `LiftedLetters.unitL_kernelE`, `top_kernelLabels`,
  `twRecord_kernelE`, `kernelE_coord`: **the kernel test** `P ; P† ; P ; P†` with its mirrors masked: at the readings
  `μ, λ` its value at the unit is `X_μ† X_λ X_λ† X_μ`, its top list is `1`, its record is the kernel and its block
  reading at a column is the kernel at that column.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped ComplexOrder Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Overlap (IsGram)

/-! ## Central elements on the blocks -/

namespace MoritaLines

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (M : MoritaLines R laws)

/-- **The first matrix unit of a block.** -/
abbrev corner (c : Fin M.blocks) : R.Reg → L.K := M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩

/-- The product of two matrix units of the same block is the matrix unit `(j, k')` when the inner indices agree, and
zero otherwise. -/
theorem prod_unit_same (c : Fin M.blocks) (j k j' k' : Fin (M.size c)) :
    R.prod (M.unit c j k) (M.unit c j' k') = if k = j' then M.unit c j k' else 0 := by
  rw [M.unit_mul]
  simp

/-- Matrix units of different blocks multiply to zero. -/
theorem prod_unit_ne {c b : Fin M.blocks} (h : c ≠ b) (j k : Fin (M.size c)) (j' k' : Fin (M.size b)) :
    R.prod (M.unit c j k) (M.unit b j' k') = 0 := by
  rw [M.unit_mul]
  simp [h]

omit laws in
/-- The product with zero on the left is zero. -/
alias prod_zero_left' := SymPlGH.Evaluation.Odd.Record.MoritaLines.prod_zero_left

/-- **The corner of a block is one-dimensional**: `e x e = x_(c,0,0) e` at the first matrix unit `e` of the
block. -/
theorem corner_sandwich (c : Fin M.blocks) (x : R.Reg → L.K) :
    R.prod (R.prod (M.corner c) x) (M.corner c) = M.coord x c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ • M.corner c := by
  conv_lhs => rw [M.expand x]
  simp only [R.prod_sum_right, R.prod_sum_left, R.prod_smul_right, R.prod_smul_left]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single ⟨0, M.size_pos c⟩]
    · rw [Finset.sum_eq_single ⟨0, M.size_pos c⟩]
      · simp only [M.prod_unit_same, ↓reduceIte]
      · intro k _ hk
        simp only [M.prod_unit_same, ↓reduceIte, hk, smul_zero]
      · simp
    · intro j _ hj
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [M.prod_unit_same, Ne.symm hj, ↓reduceIte, prod_zero_left', smul_zero]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    rw [M.prod_unit_ne (Ne.symm hb), prod_zero_left', smul_zero]
  · simp

/-- **A central element acts on the first matrix unit of a block by its coordinate there.** -/
theorem prod_corner_of_central {z : R.Reg → L.K} (hz : R.IsCentral z) (c : Fin M.blocks) :
    R.prod z (M.corner c) = M.coord z c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ • M.corner c := by
  have he : R.prod (M.corner c) (M.corner c) = M.corner c := by
    rw [M.prod_unit_same, ite_eq_left rfl]
  rw [← M.corner_sandwich c z, ← RecordDatum.IsCentral.prod_comm R hz, R.prod_assoc laws, he]

/-- **A central element is a scalar on every block**: it acts on every matrix unit of the block by its coordinate at
the first one. -/
theorem prod_unit_of_central {z : R.Reg → L.K} (hz : R.IsCentral z) (c : Fin M.blocks) (j k : Fin (M.size c)) :
    R.prod z (M.unit c j k) = M.coord z c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ • M.unit c j k := by
  have h1 : M.unit c j k = R.prod (R.prod (M.unit c j ⟨0, M.size_pos c⟩) (M.corner c))
      (M.unit c ⟨0, M.size_pos c⟩ k) := by
    rw [M.prod_unit_same, ite_eq_left rfl, M.prod_unit_same, ite_eq_left rfl]
  rw [h1, ← R.prod_assoc laws, ← R.prod_assoc laws,
    RecordDatum.IsCentral.prod_comm R hz (M.unit c j ⟨0, M.size_pos c⟩),
    R.prod_assoc laws (M.unit c j ⟨0, M.size_pos c⟩) z, M.prod_corner_of_central hz, R.prod_smul_right,
    R.prod_smul_left]

/-- **A central element is a scalar on the block projection.** -/
theorem prod_blockUnit_of_central {z : R.Reg → L.K} (hz : R.IsCentral z) (c : Fin M.blocks) :
    R.prod z (M.blockUnit c) = M.coord z c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ • M.blockUnit c := by
  unfold blockUnit
  rw [R.prod_sum_right, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => M.prod_unit_of_central hz c j j

omit laws in
/-- The reading is homogeneous under scalar multiplication. -/
theorem readOf_smul (k : L.K) (x : R.Reg → L.K) : R.readOf (k • x) = k * R.readOf x := by
  unfold RecordDatum.readOf
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **At the reading block a central element is read by its coordinate**: the reading is the character of the
block `c₀`. -/
theorem readOf_of_central {c₀ : Fin M.blocks} (h₀ : R.readOf (M.blockUnit c₀) = 1) {z : R.Reg → L.K}
    (hz : R.IsCentral z) : R.readOf z = M.coord z c₀ ⟨0, M.size_pos c₀⟩ ⟨0, M.size_pos c₀⟩ := by
  have e := laws.reading_mul z (M.blockUnit c₀) hz (M.blockUnit_central c₀)
  change R.readOf (R.prod z (M.blockUnit c₀)) = R.readOf z * R.readOf (M.blockUnit c₀) at e
  rw [h₀, mul_one, M.prod_blockUnit_of_central hz, readOf_smul, h₀, mul_one] at e
  exact e.symm

end MoritaLines

/-! ## The column of the first matrix unit of a block -/

section Column

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} (M : MoritaLines R laws)

include laws in
/-- The column of the first matrix unit of a block is self-adjoint. -/
theorem adj_twColMat (c : Fin M.blocks) : R.adj (twColMat (T := T) M c) = twColMat M c := by
  have h := RecordDatum.adj_leftMul' laws (M.corner c)
  rw [M.unit_star] at h
  ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  have := congrFun (congrFun h i) b
  simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply] at this ⊢
  exact this

/-- The column of the first matrix unit of a block is idempotent. -/
theorem twColMat_mul_twColMat (c : Fin M.blocks) : twColMat (T := T) M c * twColMat M c = twColMat M c := by
  have h : R.leftMul (M.corner c) * R.leftMul (M.corner c) = R.leftMul (M.corner c) := by
    rw [RecordDatum.leftMul_mul_leftMul laws, M.prod_unit_same, ite_eq_left rfl]
  ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  have := congrFun (congrFun h i) b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, twColMat, Matrix.of_apply] at this ⊢
  exact this

/-- The column of the first matrix unit of a block is not zero. -/
theorem twColMat_ne_zero (c : Fin M.blocks) : twColMat (T := T) M c ≠ 0 := by
  intro h0
  have hl : R.leftMul (M.corner c) = 0 := by
    ext i b
    have := congrFun (congrFun h0 (i, ())) (b, ())
    simpa [twColMat] using this
  apply M.unit_ne c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩
  have e := RecordDatum.leftMul_mulVec_unit laws (M.corner c)
  rw [hl, Matrix.zero_mulVec] at e
  exact e.symm

/-- **The trace of the column of a first matrix unit is positive.** -/
theorem emb_trace_twColMat_pos (c : Fin M.blocks) : 0 < L.complexEmbedding (twColMat (T := T) M c).trace := by
  have hr : (twColMat (T := T) M c).trace = (R.adj (twColMat (T := T) M c) * twColMat M c).trace := by
    rw [adj_twColMat M c, twColMat_mul_twColMat M c]
  rw [hr]
  exact lt_of_le_of_ne (R.emb_trace_adj_mul_self_nonneg laws _)
    (R.emb_trace_adj_mul_self_ne_zero laws (twColMat_ne_zero M c)).symm

/-- **A central element read on the column of a first matrix unit**: the left multiplication by a central `z` times
the column of `e_(c,0,0)` has the trace of the column times the coordinate of `z` there. -/
theorem trace_leftMul_mul_twColMat {z : R.Reg → L.K} (hz : R.IsCentral z) (c : Fin M.blocks) :
    ((Matrix.of fun (p q : R.Reg × WordIdx T.dim []) => R.leftMul z p.1 q.1) * twColMat (T := T) M c).trace =
      M.coord z c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ * (twColMat (T := T) M c).trace := by
  have h : R.leftMul z * R.leftMul (M.corner c) =
      M.coord z c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ • R.leftMul (M.corner c) := by
    rw [RecordDatum.leftMul_mul_leftMul laws, M.prod_corner_of_central hz, RecordDatum.leftMul_smul]
  have hm : (Matrix.of fun (p q : R.Reg × WordIdx T.dim []) => R.leftMul z p.1 q.1) * twColMat (T := T) M c =
      M.coord z c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ • twColMat (T := T) M c := by
    ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
    have := congrFun (congrFun h i) b
    simp only [Matrix.mul_apply, Matrix.smul_apply] at this
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.of_apply, twColMat,
      Matrix.smul_apply]
    exact this
  rw [hm, Matrix.trace_smul, smul_eq_mul]

end Column

/-! ## The trace identity at the reading block -/

section Trace

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws) {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K)
  (M : MoritaLines R laws)

/-- The Gram operators of a state at a column are Gram matrices. -/
theorem twGramAt_isGram (ρ : H) (c : Fin M.blocks) {w : List (Fin n)} (P : Expr S [] w)
    (ℓ : Expr.Labels R.Perms readers P) : IsGram (twGramAt R laws T mat A readers Θ M ρ c P ℓ) := by
  set Z := (twX R laws T mat A readers Θ ρ P ℓ * twColMat (T := T) M c).map L.complexEmbedding
  let e := Fintype.equivFin (R.Reg × WordIdx T.dim [])
  refine ⟨Fintype.card (R.Reg × WordIdx T.dim []), Zᴴ.submatrix e.symm id, ?_⟩
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose, Matrix.submatrix_mul_equiv _ _ id e.symm id,
    Matrix.submatrix_id_id]
  rfl

variable {R laws T mat A readers Θ M}

variable (R laws T mat A readers Θ M) in
/-- **The kernel of a state at a column** (Lemma 12.7): the coordinate at the first matrix unit of the block `c` of the
value at the unit of `X_μ† X_λ X_λ† X_μ`, `X` the values at the unit of the terms with lifts at the right lift `ρ`. -/
def twKernAt (ρ : H) (c : Fin M.blocks) {w : List (Fin n)} (P : Expr S [] w) (μ lam : Expr.Labels R.Perms readers P) :
    L.K :=
  M.coord (fun s => ((R.adj (twX R laws T mat A readers Θ ρ P μ) * (twX R laws T mat A readers Θ ρ P lam *
    (R.adj (twX R laws T mat A readers Θ ρ P lam) * twX R laws T mat A readers Θ ρ P μ))) *ᵥ twUnitVec) (s, ()))
    c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩

/-- The value of `X_μ† X_λ X_λ† X_μ` at the unit is the value of the square of `X_λ† X_μ`, which is central. -/
theorem kernValue_eq_gramValue {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act)
    (hΘ : ∀ l a i, RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) [a] l)
      (wordPassageAt T.σ (T.passage laws) [a] l) (Θ l a i))
    (ρ : H) {w : List (Fin n)} (P : Expr S [] w) (μ lam : Expr.Labels R.Perms readers P) :
    (fun s => ((R.adj (twX R laws T mat A readers Θ ρ P μ) * (twX R laws T mat A readers Θ ρ P lam *
      (R.adj (twX R laws T mat A readers Θ ρ P lam) * twX R laws T mat A readers Θ ρ P μ))) *ᵥ
        twUnitVec (R := R) (T := T)) (s, ())) =
      twGramValue T (R.adj (twX R laws T mat A readers Θ ρ P lam) * twX R laws T mat A readers Θ ρ P μ) ∧
    R.IsCentral
      (twGramValue T (R.adj (twX R laws T mat A readers Θ ρ P lam) * twX R laws T mat A readers Θ ρ P μ)) := by
  have hW : TwRootTerm R laws T mat A readers Θ ρ
      (R.adj (twX R laws T mat A readers Θ ρ P lam) * twX R laws T mat A readers Θ ρ P μ) :=
    .mul (.adj (.term P lam)) (.term P μ)
  refine ⟨?_, hW.isCentral_gramValue hA hΘ⟩
  set Y := R.adj (twX R laws T mat A readers Θ ρ P lam) * twX R laws T mat A readers Θ ρ P μ with hYdef
  have hKv : R.adj (twX R laws T mat A readers Θ ρ P μ) * (twX R laws T mat A readers Θ ρ P lam *
      (R.adj (twX R laws T mat A readers Θ ρ P lam) * twX R laws T mat A readers Θ ρ P μ)) = R.adj Y * Y := by
    rw [hYdef, R.adj_mul, R.adj_adj laws]
    simp only [Matrix.mul_assoc]
  rw [hKv]
  funext s
  simp only [twGramValue, Matrix.mulVec, dotProduct, twUnitVec, Fintype.sum_prod_type, Fintype.sum_unique]

/-- **The kernel at a column times the trace of the column is the trace of a Gram operator at the column** (Lemma 12.7):
`X_λ^* X_μ` from the unit word has a central square, which acts on the block by its coordinate there. -/
theorem twKernAt_mul_trace {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act)
    (hΘ : ∀ l a i, RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) [a] l)
      (wordPassageAt T.σ (T.passage laws) [a] l) (Θ l a i))
    (ρ : H) (c : Fin M.blocks) {w : List (Fin n)} (P : Expr S [] w) (μ lam : Expr.Labels R.Perms readers P) :
    twKernAt R laws T mat A readers Θ M ρ c P μ lam * (twColMat (T := T) M c).trace =
      (R.adj (R.adj (twX R laws T mat A readers Θ ρ P lam) * twX R laws T mat A readers Θ ρ P μ) *
        (R.adj (twX R laws T mat A readers Θ ρ P lam) * twX R laws T mat A readers Θ ρ P μ) *
          twColMat (T := T) M c).trace := by
  have hW : TwRootTerm R laws T mat A readers Θ ρ
      (R.adj (twX R laws T mat A readers Θ ρ P lam) * twX R laws T mat A readers Θ ρ P μ) :=
    .mul (.adj (.term P lam)) (.term P μ)
  obtain ⟨hv, hz⟩ := kernValue_eq_gramValue (mat := mat) hA hΘ ρ P μ lam
  set Y := R.adj (twX R laws T mat A readers Θ ρ P lam) * twX R laws T mat A readers Θ ρ P μ with hYdef
  have hL : R.adj Y * Y = Matrix.of fun p q => R.leftMul (twGramValue T Y) p.1 q.1 := by
    ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
    exact twAdj_mul_eq_leftMul_gramValue laws (hW.rightLin hA hΘ) i b
  rw [hL, trace_leftMul_mul_twColMat M hz c]
  unfold twKernAt
  rw [hv]

/-- **The trace identity of Lemma 12.7 at a column** (Section 12): between readings of one top list, the trace of the
product of the Gram operators of a state at the right lift `ρ` and the column of `e_(c,0,0)` is the kernel at that
column times the trace of the column, with right linear readers. -/
theorem twTrace_gram_at {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act)
    (hΘ : ∀ l a i, RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) [a] l)
      (wordPassageAt T.σ (T.passage laws) [a] l) (Θ l a i))
    (ρ : H) (c : Fin M.blocks) {w : List (Fin n)} (P : Expr S [] w) (μ lam : Expr.Labels R.Perms readers P)
    (htop : twTopLabel readers P lam = twTopLabel readers P μ) :
    (twGramAt R laws T mat A readers Θ M ρ c P lam * twGramAt R laws T mat A readers Θ M ρ c P μ).trace =
      L.complexEmbedding (twKernAt R laws T mat A readers Θ M ρ c P μ lam) *
        L.complexEmbedding (twColMat (T := T) M c).trace := by
  have htop' : Expr.top P lam = Expr.top P μ := by
    rw [← twTopLabel_eq_top readers P lam, ← twTopLabel_eq_top readers P μ]
    exact htop
  have hl := twX_twistedBy R laws T mat A readers Θ hA ρ P lam
  have hm := twX_twistedBy R laws T mat A readers Θ hA ρ P μ
  rw [htop'] at hl
  have hY : R.TwistedBy laws 1
      (R.adj (twX R laws T mat A readers Θ ρ P lam) * twX R laws T mat A readers Θ ρ P μ) := by
    have := (hl.adj laws (storedList_mulHom laws hA _ _) (storedList_adj_mul laws hA _ _)).mul hm
    rwa [storedList_adj_mul laws hA] at this
  have hc : (R.adj (twX R laws T mat A readers Θ ρ P lam) * twX R laws T mat A readers Θ ρ P μ) *
      twColMat (T := T) M c =
        twColMat M c * (R.adj (twX R laws T mat A readers Θ ρ P lam) * twX R laws T mat A readers Θ ρ P μ) := by
    have h := hY (M.corner c)
    rw [Matrix.one_mulVec] at h
    have hr : (leftMulR (R.regAlgebra laws) (M.corner c) ⊗ₖ
        (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K)) = twColMat (T := T) M c := by
      ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
      simp [twColMat, leftMulR, RecordDatum.leftMul, RecordDatum.regAlgebra, Matrix.kroneckerMap_apply]
    rw [hr] at h
    exact h
  have h1 := twKernAt_mul_trace (mat := mat) hA hΘ ρ c P μ lam
  rw [← RecordDatum.trace_gram_of_proj (adj_twColMat M c) (twColMat_mul_twColMat M c),
    ← RecordDatum.trace_gram_pair_of_proj laws (adj_twColMat M c) (twColMat_mul_twColMat M c) _ _ hc] at h1
  rw [← map_mul, h1, RecordDatum.embedding_trace]
  unfold twGramAt
  simp only [Matrix.map_mul, R.map_adj_embedding laws]

variable (R laws T mat A readers Θ M) in
/-- **The Gram kernel of a state at a column** (Section 12): its Gram operators at the right lift `ρ` and
the column of `e_(c,0,0)`, its top lists, its kernel at that column and the trace of the column. -/
def twGramKernelAt {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act)
    (hΘ : ∀ l a i, RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) [a] l)
      (wordPassageAt T.σ (T.passage laws) [a] l) (Θ l a i))
    (ρ : H) (c : Fin M.blocks) {w : List (Fin n)} (P : Expr S [] w) :
    GramKernel L.K L.complexEmbedding (Expr.Labels R.Perms readers P) (R.Reg × WordIdx T.dim w) R.Perms where
  gram := twGramAt R laws T mat A readers Θ M ρ c P
  isGram := twGramAt_isGram R laws T mat A readers Θ M ρ c P
  top := twTopLabel readers P
  kern := twKernAt R laws T mat A readers Θ M ρ c P
  scale := L.complexEmbedding (twColMat (T := T) M c).trace
  scale_ne := (emb_trace_twColMat_pos M c).ne'
  trace := fun μ lam htop => twTrace_gram_at hA hΘ ρ c P μ lam htop

end Trace

/-! ## Masks of composites -/

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {G : Type} [Group G] {readers : Fin n → ℕ}

/-- **The mask of a composite**: `b` at its node, `mf` on the positions of the first map and `mg` on those of the
second, the first map having `af` positions. -/
def maskComp (b : Bool) (mf mg : ℕ → Bool) (af : ℕ) : ℕ → Bool :=
  fun i => if i = 0 then b else if i < 1 + af then mf (i - 1) else mg (i - 1 - af)

/-- **The labels with the masked edges reversed depend only on the mask at the positions of the expression.** -/
alias twInvAt_congr := SymPlGH.Evaluation.Odd.Record.Expr.twInvAt_congr_mask

/-- The labels of a composite with the edges of a composite mask reversed. -/
theorem twInvAt_comp_maskComp (σ : Fin n → H) (act : H → G → G) (ρ : H) {u v w : List (Fin n)} (f : Expr S u v)
    (g : Expr S v w) (b : Bool) (mf mg : ℕ → Bool) (ℓ : Labels G readers (comp f g)) :
    twInvAt σ act ρ (comp f g) (maskComp b mf mg (arity f)) ℓ =
      (twInvIf (act (nodeTwist σ u w ρ)) b ℓ.1, twInvAt σ act ρ f mf ℓ.2.1, twInvAt σ act ρ g mg ℓ.2.2) := by
  have h1 : twInvAt σ act ρ f (fun j => maskComp b mf mg (arity f) (1 + j)) ℓ.2.1 = twInvAt σ act ρ f mf ℓ.2.1 := by
    refine twInvAt_congr σ act ρ f _ _ (fun j hj => ?_) ℓ.2.1
    simp only [maskComp]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1
    omega
  have h2 : twInvAt σ act ρ g (fun j => maskComp b mf mg (arity f) (1 + arity f + j)) ℓ.2.2 =
      twInvAt σ act ρ g mg ℓ.2.2 := by
    refine twInvAt_congr σ act ρ g _ _ (fun j _ => ?_) ℓ.2.2
    simp only [maskComp]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1
    omega
  have h0 : maskComp b mf mg (arity f) 0 = b := rfl
  change (twInvIf (act (nodeTwist σ u w ρ)) (maskComp b mf mg (arity f) 0) ℓ.1,
    twInvAt σ act ρ f (fun j => maskComp b mf mg (arity f) (1 + j)) ℓ.2.1,
    twInvAt σ act ρ g (fun j => maskComp b mf mg (arity f) (1 + arity f + j)) ℓ.2.2) = _
  rw [h0, h1, h2]

/-- **With no node masked no label is reversed.** -/
theorem twInvAt_unmasked (σ : Fin n → H) (act : H → G → G) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Labels G readers e),
      twInvAt σ act ρ e (fun _ => false) ℓ = ℓ
  | _, _, _, .coupon _, _ => rfl
  | _, _, _, .id _, _ => rfl
  | _, _, _, .read _, _ => rfl
  | ρ, _, _, .comp f g, ℓ => by
      change (twInvIf _ false ℓ.1, twInvAt σ act ρ f (fun _ => false) ℓ.2.1,
        twInvAt σ act ρ g (fun _ => false) ℓ.2.2) = ℓ
      rw [twInvAt_unmasked σ act ρ f, twInvAt_unmasked σ act ρ g]
      rfl
  | ρ, _, _, .tensor (v' := v') f g, ℓ => by
      change (twInvIf _ false ℓ.1, twInvAt σ act (leftLift σ v' ρ) f (fun _ => false) ℓ.2.1,
        twInvAt σ act ρ g (fun _ => false) ℓ.2.2) = ℓ
      rw [twInvAt_unmasked σ act (leftLift σ v' ρ) f, twInvAt_unmasked σ act ρ g]
      rfl

end Expr

/-! ## The kernel test of a state -/

namespace LiftMirrors

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {dim : Fin n → ℕ} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K} (Mr : LiftMirrors R dim S mat)

/-- **The kernel test of a state** (Lemma 12.7; four occurrences of the node and its mirror): `P ; P† ; P ; P†`. -/
abbrev kernelE {w : List (Fin n)} (P : Expr S [] w) (h : Mr.Good P) : Expr S [] [] :=
  .comp (.comp (.comp P (Mr.adjE P h)) P) (Mr.adjE P h)

/-- **The mask of the kernel test**: the nodes of the two mirrors. -/
abbrev kernelMask {w : List (Fin n)} (P : Expr S [] w) (h : Mr.Good P) : ℕ → Bool :=
  Expr.maskComp false
    (Expr.maskComp false (Expr.maskComp false (fun _ => false) (fun _ => true) (Expr.arity P)) (fun _ => false)
      (Expr.arity (Expr.comp P (Mr.adjE P h))))
    (fun _ => true) (Expr.arity (Expr.comp (Expr.comp P (Mr.adjE P h)) P))

/-- **The labels of the kernel test** at the readings `μ` of the outer copies and `λ` of the middle ones, before the
edges of the mirrors are reversed: the composites carry their consistent lists, the mirrors the copied labels. -/
def kernelLabels {H : Type} [Group H] (σ : Fin n → H) (act : H → R.Perms → R.Perms) (ρ : H) {readers : Fin n → ℕ}
    {w : List (Fin n)} (P : Expr S [] w) (h : Mr.Good P) (μ lam : Expr.Labels R.Perms readers P) :
    Expr.Labels R.Perms readers (Mr.kernelE P h) :=
  (act (nodeTwist σ w [] ρ) (Expr.top P μ)⁻¹ * act (nodeTwist σ w [] ρ)
      (Expr.top P lam * act (nodeTwist σ [] w ρ)
        (act (nodeTwist σ w [] ρ) (Expr.top P lam)⁻¹ * act (nodeTwist σ w [] ρ) (Expr.top P μ))),
    (Expr.top P lam * act (nodeTwist σ [] w ρ)
        (act (nodeTwist σ w [] ρ) (Expr.top P lam)⁻¹ * act (nodeTwist σ w [] ρ) (Expr.top P μ)),
      (act (nodeTwist σ w [] ρ) (Expr.top P lam)⁻¹ * act (nodeTwist σ w [] ρ) (Expr.top P μ), μ, Mr.adjLM P h lam),
      lam),
    Mr.adjLM P h μ)

end LiftMirrors

namespace LiftedLetters

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} (Mr : LiftMirrors R T.dim S mat)

/-- The value at the unit of the term with lifts is the value of the lifted record terms at the readers of the typed
letters. -/
theorem twX_liftedReader (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) :
    twX R laws T mat A readers (T.liftedReader readers hreaders) ρ e ℓ = T.unitL laws mat A readers hreaders ρ e ℓ :=
  rfl

/-- The labels of the kernel test with the edges of its mirrors reversed. -/
theorem twInvAt_kernelLabels (ρ : H) {w : List (Fin n)} (P : Expr S [] w) (h : Mr.Good P)
    (μ lam : Expr.Labels R.Perms readers P) :
    Expr.twInvAt T.σ act ρ (Mr.kernelE P h) (Mr.kernelMask P h) (Mr.kernelLabels T.σ act ρ P h μ lam) =
      ((Mr.kernelLabels T.σ act ρ P h μ lam).1,
        ((Mr.kernelLabels T.σ act ρ P h μ lam).2.1.1,
          ((Mr.kernelLabels T.σ act ρ P h μ lam).2.1.2.1.1, μ,
            Expr.twInvAt T.σ act ρ (Mr.adjE P h) (fun _ => true) (Mr.adjLM P h lam)),
          lam),
        Expr.twInvAt T.σ act ρ (Mr.adjE P h) (fun _ => true) (Mr.adjLM P h μ)) := by
  show Expr.twInvAt T.σ act ρ (Expr.comp (Expr.comp (Expr.comp P (Mr.adjE P h)) P) (Mr.adjE P h))
      (Expr.maskComp false
        (Expr.maskComp false (Expr.maskComp false (fun _ => false) (fun _ => true) (Expr.arity P)) (fun _ => false)
          (Expr.arity (Expr.comp P (Mr.adjE P h))))
        (fun _ => true) (Expr.arity (Expr.comp (Expr.comp P (Mr.adjE P h)) P)))
      (Mr.kernelLabels T.σ act ρ P h μ lam) = _
  rw [Expr.twInvAt_comp_maskComp, Expr.twInvAt_comp_maskComp, Expr.twInvAt_comp_maskComp, Expr.twInvAt_unmasked,
    Expr.twInvAt_unmasked]
  rfl

/-- **The value of the kernel test** (Lemma 12.7): at the right lift `ρ` and the reversed labels,
`X_μ† X_λ X_λ† X_μ`. -/
theorem unitL_kernelE (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {w : List (Fin n)}
    (P : Expr S [] w) (h : Mr.Good P) (μ lam : Expr.Labels R.Perms readers P) :
    T.unitL laws mat A readers hreaders ρ (Mr.kernelE P h)
        (Expr.twInvAt T.σ act ρ (Mr.kernelE P h) (Mr.kernelMask P h) (Mr.kernelLabels T.σ act ρ P h μ lam)) =
      R.adj (T.unitL laws mat A readers hreaders ρ P μ) * (T.unitL laws mat A readers hreaders ρ P lam *
        (R.adj (T.unitL laws mat A readers hreaders ρ P lam) * T.unitL laws mat A readers hreaders ρ P μ)) := by
  rw [twInvAt_kernelLabels]
  rw [T.unitL_comp_ite hA, T.unitL_comp_ite hA, T.unitL_comp_ite hA]
  simp only [T.top_adjE Mr ρ P h lam, T.top_adjE Mr ρ P h μ]
  simp only [Expr.top, LiftMirrors.kernelLabels, ↓reduceIte]
  rw [T.unitL_adjE Mr hA hT ρ P h lam, T.unitL_adjE Mr hA hT ρ P h μ]

include laws in
/-- **The kernel test has the top list `1`**: the consistent lists of its composites multiply to `1`. -/
theorem top_kernelLabels (hA : TwistLaws R A act) (ρ : H) {w : List (Fin n)} (P : Expr S [] w) (h : Mr.Good P)
    (μ lam : Expr.Labels R.Perms readers P) : (Mr.kernelLabels T.σ act ρ P h μ lam).1 = 1 := by
  have ht' : nodeTwist T.σ [] w ρ = (nodeTwist T.σ w [] ρ)⁻¹ := nodeTwist_swap T.σ w [] ρ
  change act (nodeTwist T.σ w [] ρ) (Expr.top P μ)⁻¹ * act (nodeTwist T.σ w [] ρ)
      (Expr.top P lam * act (nodeTwist T.σ [] w ρ)
        (act (nodeTwist T.σ w [] ρ) (Expr.top P lam)⁻¹ * act (nodeTwist T.σ w [] ρ) (Expr.top P μ))) = 1
  rw [← act_mul laws hA (nodeTwist T.σ w [] ρ) (Expr.top P lam)⁻¹ (Expr.top P μ), act_act laws hA, ht',
    inv_mul_cancel, one_act laws hA, mul_inv_cancel_left, ← act_mul laws hA, inv_mul_cancel, act_one_right laws hA]

include laws in
/-- **A right linear closed map is the left multiplication by its value at the unit.** -/
theorem closedValue_leftMul {X : Matrix (R.Reg × WordIdx T.dim []) (R.Reg × WordIdx T.dim []) L.K}
    (hR : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K) X) :
    X = Matrix.of fun p q => R.leftMul (fun s => (X *ᵥ twUnitVec (R := R) (T := T)) (s, ())) p.1 q.1 := by
  ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  rw [R.closed_eq_leftMul laws hR i b, Matrix.of_apply, RecordDatum.leftMul_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  simp only [Matrix.mulVec, dotProduct, twUnitVec, Fintype.sum_prod_type, Fintype.sum_unique]
  exact Finset.sum_congr rfl fun u _ => mul_comm _ _

include laws in
/-- **A right linear closed map twisted by `1` has a central value at the unit.** -/
theorem isCentral_closedValue {X : Matrix (R.Reg × WordIdx T.dim []) (R.Reg × WordIdx T.dim []) L.K}
    (hR : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K) X)
    (hT : R.TwistedBy laws 1 X) : R.IsCentral (fun s => (X *ᵥ twUnitVec (R := R) (T := T)) (s, ())) := by
  set x : R.Reg → L.K := fun s => (X *ᵥ twUnitVec (R := R) (T := T)) (s, ()) with hx
  have hM : X = Matrix.of fun p q => R.leftMul x p.1 q.1 := T.closedValue_leftMul hR
  apply R.isCentral_of_ev
  intro y
  have hX := hT (R.ev y)
  rw [Matrix.one_mulVec, hM] at hX
  have key : R.leftMul (R.prod x (R.ev y)) = R.leftMul (R.prod (R.ev y) x) := by
    rw [← RecordDatum.leftMul_mul_leftMul laws, ← RecordDatum.leftMul_mul_leftMul laws]
    ext i b
    have h := congrFun (congrFun hX (i, ())) (b, ())
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.kroneckerMap_apply,
      Matrix.one_apply_eq, mul_one] at h
    simp only [Matrix.mul_apply, Matrix.of_apply] at h ⊢
    exact h
  have h2 := congrArg (· *ᵥ R.unit) key
  simp only [RecordDatum.leftMul_mulVec_unit laws] at h2
  exact h2.symm

/-- **The record of a closed expression with the top list `1` is the reading of its value at the unit** (Lemma 14.34):
that value is central (`isCentral_closedValue`), so the root weights read it by the reading. -/
theorem twRecord_eq_readOf_of_top (hA : TwistLaws R A act) (e : Expr S [] []) (ℓ : Expr.Labels R.Perms readers e)
    (htop : Expr.top e ℓ = 1) :
    twRecord R laws T mat A readers (T.liftedReader readers hreaders) e ℓ =
      R.readOf (fun s => (T.unitL laws mat A readers hreaders 1 e ℓ *ᵥ twUnitVec (R := R) (T := T)) (s, ())) := by
  have hTw : R.TwistedBy laws 1 (T.unitL laws mat A readers hreaders 1 e ℓ) := by
    have := T.unitL_twistedBy (laws := laws) (mat := mat) (hreaders := hreaders) hA 1 e ℓ
    rwa [htop, laws.slotAction_one, nodeTwist_self, hA.one, Matrix.one_mul] at this
  have hRL : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K)
      (T.unitL laws mat A readers hreaders 1 e ℓ) :=
    T.unitL_rightLin hA 1 e ℓ
  have hc' : R.IsCentral (fun s => (T.unitL laws mat A readers hreaders 1 e ℓ *ᵥ RecordDatum.unitVec R) (s, ())) :=
    isCentral_closedValue T hRL hTw
  unfold twRecord twTerm
  rw [T.liftTerm_eq_leftExtend readers hreaders 1 e ℓ]
  refine (RecordDatum.readRoot_leftExtend laws (T.unitL laws mat A readers hreaders 1 e ℓ) hRL).trans ?_
  rw [RecordDatum.rootWeight_sum laws, R.centralExpect_of_isCentral laws _ hc']
  have hread := laws.reading_mul _ R.root hc' laws.root_central
  rw [laws.reading_root, mul_one] at hread
  change R.readOf _ = _ at hread
  rw [hread]
  rfl

/-- **The block reading of the kernel test is the kernel at the column** (Lemma 12.7): at every right lift `ρ` and block
`c`, the coordinate at `e_(c,0,0)` of the closed value of the kernel test at the reversed labels is the kernel of the
state at that column. -/
theorem kernelE_coord (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (M : MoritaLines R laws) (ρ : H)
    (c : Fin M.blocks) {w : List (Fin n)} (P : Expr S [] w) (h : Mr.Good P) (μ lam : Expr.Labels R.Perms readers P) :
    M.coord (fun s => (T.unitL laws mat A readers hreaders ρ (Mr.kernelE P h)
        (Expr.twInvAt T.σ act ρ (Mr.kernelE P h) (Mr.kernelMask P h) (Mr.kernelLabels T.σ act ρ P h μ lam)) *ᵥ
          twUnitVec (R := R) (T := T)) (s, ())) c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ =
      twKernAt R laws T mat A readers (T.liftedReader readers hreaders) M ρ c P μ lam := by
  rw [unitL_kernelE T Mr hA hT ρ P h μ lam]
  rfl

end LiftedLetters
