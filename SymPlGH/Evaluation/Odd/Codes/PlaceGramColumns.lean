module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramOneColumn

/-!
# Isolated passed columns in the projection case (Lemma 15.17)

Lemma 15.17 (in the split description each live place gives one independent column of
the cut span, since its products with the action slices are multiples of that place and its unit recovers it; the
trace counts exactly the rank of the live cut, and comparison with the scalar of the Gram forces `c = b`;
the unit of a pair is `√n` times its grade-zero unit vector, so the first-position
columns have squared norm `n r`).

For a family `R_h` and columns `f_i` write `A_i = Σ_h f_(h i) R_h` (`colAct`). `PassedColumns R F` collects columns
whose actions are orthogonal idempotents under the head `F` (`A_i A_l = [i = l] A_i`, `A_i F = A_i`) and which close
the head traces with eigenvalue `k ≠ 0`, `Σ_i f_(h i) tr A_i = k tr(R_hᴴ F)`.

* `PassedColumns.witness`: one column `j` with `tr A_j = k b ≠ 0` is a `OneColumnWitness` with the test `U = A_j`;
* `PassedColumns.trace_of_ne_zero`: with the Gram `c P`, every nonzero column has `tr A_j = k c` (the synthesis
  `Σ_i tr(A_i) A_i = k c F`, multiplied by `A_j`);
* `PassedColumns.gram_of_count`: if the columns sum to `F` and the number `N` of nonzero columns has `N k b = tr F ≠ 0`,
  the Gram is `b P` (the count of the live passed columns);
* `PassedColumns.exists_witness_of_count`, `CountedColumns.exists_witness`: the same count gives a witness column;
* `closure_of_range`: the closure from `F`'s traces in the range of the columns and `f fᴴ f = k f`;
* `closure_of_rowMoment`: the closure from the row identity `Σ_g (f fᴴ)_(g h) tr(F R_g) = k tr(F R_h)`, the form
  produced through a passage (`close_through_passage`), for a self-adjoint head and self-adjoint columns.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- **The action of a column**: `A_i = Σ_h f_(h i) R_h`. -/
def colAct (R : H → Matrix Y Y ℂ) {I : Type} (f : Matrix H I ℂ) (i : I) : Matrix Y Y ℂ :=
  ∑ h, f h i • R h

/-- The trace of `U` times the column action of `f` at `i` expands over the coefficients of `f`. -/
theorem trace_mul_colAct (R : H → Matrix Y Y ℂ) {I : Type} (f : Matrix H I ℂ) (U : Matrix Y Y ℂ) (i : I) :
    (U * colAct R f i).trace = ∑ h, f h i * (U * R h).trace := by
  simp only [colAct, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

omit [DecidableEq H] [DecidableEq Y] in
/-- The adjoint of a column action is the conjugate combination of the adjoints. -/
theorem conjTranspose_colAct (R : H → Matrix Y Y ℂ) {I : Type} (f : Matrix H I ℂ) (i : I) :
    (colAct R f i)ᴴ = ∑ h, star (f h i) • (R h)ᴴ := by
  simp only [colAct, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]

/-- **Passed columns in the projection case** (Lemma 15.17): columns over a finite index set whose
actions are orthogonal
idempotents under the head `F`, closing the head traces with eigenvalue `k ≠ 0`. -/
structure PassedColumns (R : H → Matrix Y Y ℂ) (F : Matrix Y Y ℂ) : Type 1 where
  /-- The column index set. -/
  I : Type
  [fintypeI : Fintype I]
  [decEqI : DecidableEq I]
  /-- The columns. -/
  f : Matrix H I ℂ
  /-- The closure eigenvalue. -/
  k : ℂ
  hk : k ≠ 0
  orth : ∀ i l, colAct R f i * colAct R f l = if i = l then colAct R f i else 0
  under : ∀ i, colAct R f i * F = colAct R f i
  closure : ∀ h, ∑ i, f h i * (colAct R f i).trace = k * ((R h)ᴴ * F).trace

attribute [instance] PassedColumns.fintypeI PassedColumns.decEqI

variable {R : H → Matrix Y Y ℂ} {F : Matrix Y Y ℂ}

/-- **One isolated column of value `k b`** (Lemma 15.17): the test `U = A_j` isolates the column `j` of
orthogonal idempotent actions, and `v_i = tr A_i`. -/
def PassedColumns.witness (W : PassedColumns R F) (j : W.I) {b : ℂ} (hj : (colAct R W.f j).trace = W.k * b)
    (hkb : W.k * b ≠ 0) : OneColumnWitness R F b where
  I := W.I
  f := W.f
  v i := (colAct R W.f i).trace
  j := j
  k := W.k
  U := colAct R W.f j
  hk := W.hk
  hn := by rw [W.under j, hj]; exact hkb
  hspan := W.closure
  hiso i := by
    rw [← trace_mul_colAct, W.orth j i, W.under j]
    by_cases h : i = j
    · subst h; simp
    · simp only [Ne.symm h, h, ite_false, Matrix.trace_zero]
  hw := hj

/-- **The synthesis of the head by the passed columns** (Lemma 15.17): with the Gram `c P`,
`Σ_i tr(A_i) A_i = k c F`. -/
theorem PassedColumns.synthesis (W : PassedColumns R F) {c : ℂ}
    (hg : famGram R = c • kerProj (famGramCols R)) (e : H → ℂ) (hf : F = ∑ h, e h • R h) :
    ∑ i, (colAct R W.f i).trace • colAct R W.f i = (W.k * c) • F := by
  have hs := synthesize_head R e F hg hf
  calc ∑ i, (colAct R W.f i).trace • colAct R W.f i
      = ∑ h, (∑ i, W.f h i * (colAct R W.f i).trace) • R h := by
        simp only [colAct, Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    _ = W.k • ∑ h, ((R h)ᴴ * F).trace • R h := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun h _ => by rw [W.closure h, smul_smul]
    _ = (W.k * c) • F := by rw [hs, smul_smul]

/-- **Every nonzero passed column has trace `k c`** (Lemma 15.17): multiply the synthesis by `A_j`. -/
theorem PassedColumns.trace_of_ne_zero (W : PassedColumns R F) {c : ℂ}
    (hg : famGram R = c • kerProj (famGramCols R)) (e : H → ℂ) (hf : F = ∑ h, e h • R h) (j : W.I)
    (hA : colAct R W.f j ≠ 0) : (colAct R W.f j).trace = W.k * c := by
  have hs := congrArg (fun M => colAct R W.f j * M) (W.synthesis hg e hf)
  simp only [Matrix.mul_sum, Matrix.mul_smul, W.orth j, W.under j] at hs
  have hl : ∑ i, (colAct R W.f i).trace • (if j = i then colAct R W.f j else 0) =
      (colAct R W.f j).trace • colAct R W.f j := by
    rw [Finset.sum_eq_single j]
    · simp only [ite_true]
    · intro i _ hi; simp only [Ne.symm hi, ite_false, smul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hl] at hs
  by_contra hne
  apply hA
  have h0 : ((colAct R W.f j).trace - W.k * c) • colAct R W.f j = 0 := by rw [sub_smul, hs, sub_self]
  exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)

/-- **The trace of the head is the number of live passed columns times `k c`** when the columns sum to the head. -/
theorem PassedColumns.trace_head_of_sum (W : PassedColumns R F) {c : ℂ}
    (hg : famGram R = c • kerProj (famGramCols R)) (e : H → ℂ) (hf : F = ∑ h, e h • R h)
    (hsum : ∑ i, colAct R W.f i = F) :
    F.trace = ((Finset.univ.filter fun i => colAct R W.f i ≠ 0).card : ℂ) * (W.k * c) := by
  rw [(congrArg Matrix.trace hsum).symm, Matrix.trace_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i => colAct R W.f i ≠ 0)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ colAct R W.f i ≠ 0), (colAct R W.f i).trace = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Finset.mem_filter, not_not] at hi; rw [hi.2, Matrix.trace_zero]
  rw [h0, add_zero, Finset.sum_congr rfl fun i hi => W.trace_of_ne_zero hg e hf i (Finset.mem_filter.mp hi).2,
    Finset.sum_const, nsmul_eq_mul]

/-- **A witness column from the count of the live passed columns** (Lemma 15.17). -/
theorem PassedColumns.exists_witness_of_count (W : PassedColumns R F) {c b : ℂ}
    (hg : famGram R = c • kerProj (famGramCols R)) (e : H → ℂ) (hf : F = ∑ h, e h • R h)
    (hsum : ∑ i, colAct R W.f i = F)
    (hcount : ((Finset.univ.filter fun i => colAct R W.f i ≠ 0).card : ℂ) * (W.k * b) = F.trace)
    (hT : F.trace ≠ 0) :
    Nonempty (OneColumnWitness R F b) := by
  have ht := W.trace_head_of_sum hg e hf hsum
  have hcb : c = b := by
    rw [← hcount] at ht hT
    have hN : ((Finset.univ.filter fun i => colAct R W.f i ≠ 0).card : ℂ) * W.k ≠ 0 := by
      intro h0; apply hT; rw [← mul_assoc, h0, zero_mul]
    apply mul_left_cancel₀ hN
    calc _ = ((Finset.univ.filter fun i => colAct R W.f i ≠ 0).card : ℂ) * (W.k * c) := by ring
      _ = _ := ht.symm
      _ = _ := by ring
  have hex : ∃ j, colAct R W.f j ≠ 0 := by
    by_contra hno
    simp only [ne_eq, not_exists, not_not] at hno
    apply hT
    rw [(congrArg Matrix.trace hsum).symm, Matrix.trace_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [hno i, Matrix.trace_zero]
  obtain ⟨j, hj⟩ := hex
  have htj := W.trace_of_ne_zero hg e hf j hj
  rw [hcb] at htj
  have hkb : W.k * b ≠ 0 := by
    intro h0; apply hT; rw [← hcount, h0, mul_zero]
  exact ⟨W.witness j htj hkb⟩

/-- **Passed columns summing to the head, with the count of the live ones** (Lemma 15.17): the columns sum to
`F`, and the number `N` of nonzero columns satisfies `N k b = tr F`. -/
structure CountedColumns (R : H → Matrix Y Y ℂ) (F : Matrix Y Y ℂ) (b : ℂ) : Type 1 extends PassedColumns R F where
  sum : ∑ i, colAct R f i = F
  count : ((Finset.univ.filter fun i => colAct R f i ≠ 0).card : ℂ) * (k * b) = F.trace

/-- **A witness column from counted passed columns** (Lemma 15.17): with the Gram `c P`, a head `F = Σ_h e_h R_h` of
nonzero trace. -/
theorem CountedColumns.exists_witness {b c : ℂ} (W : CountedColumns R F b)
    (hg : famGram R = c • kerProj (famGramCols R)) (e : H → ℂ) (hf : F = ∑ h, e h • R h) (hT : F.trace ≠ 0) :
    Nonempty (OneColumnWitness R F b) :=
  W.toPassedColumns.exists_witness_of_count hg e hf W.sum W.count hT

/-- **The closure from the row identity of the head traces** (`close_through_passage`): for a self-adjoint
head and self-adjoint columns under it, `Σ_g (f fᴴ)_(g h) tr(F R_g) = k tr(F R_h)` with `k` real gives the closure. -/
theorem closure_of_rowMoment {I : Type} [Fintype I] (f : Matrix H I ℂ) {k : ℂ} (hkr : star k = k)
    (hF : Fᴴ = F) (hherm : ∀ i, (colAct R f i)ᴴ = colAct R f i)
    (hunder : ∀ i, colAct R f i * F = colAct R f i)
    (hx : ∀ h, ∑ g, (f * fᴴ) g h * (F * R g).trace = k * (F * R h).trace) :
    ∀ h, ∑ i, f h i * (colAct R f i).trace = k * ((R h)ᴴ * F).trace := by
  have hy : ∀ h, ((R h)ᴴ * F).trace = star ((F * R h).trace) := by
    intro h
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hF]
  have htr : ∀ i, (colAct R f i).trace = ∑ g, f g i * (F * R g).trace := by
    intro i
    rw [← hunder i, Matrix.trace_mul_comm, trace_mul_colAct]
  have hreal : ∀ i, (colAct R f i).trace = star (colAct R f i).trace := by
    intro i
    rw [← Matrix.trace_conjTranspose, hherm i]
  intro h
  have e1 := congrArg star (hx h)
  simp only [star_sum, star_mul', hkr, Matrix.mul_apply, Matrix.conjTranspose_apply, star_star] at e1
  rw [hy h, ← e1]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hreal i, htr i, star_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [star_mul']; ring

end SymPlGH.Evaluation.Odd.Codes
