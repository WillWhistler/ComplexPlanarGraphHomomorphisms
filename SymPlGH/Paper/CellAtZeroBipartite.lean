module

public import SymPlGH.Paper.CellAtZero
public import SymPlGH.Paper.NormalForm.CriterionRunBipartite

/-!
# The cell at zero of a bipartite block is a Hadamard part of its normal form

The bipartite case of `SymPlGH.Paper.CellAtZero`. For a passing two-shore run
of the structural reduction on a rectangular block (a purification, a lift and
a reduced presentation `G` of the lift), the sheet of `G` at the words zero on
both sides is a twinned expansion of the Hadamard factor of the bipartite
normal form `sortedRunForm`, whose power sums on each side are those of the
Hadamard part with the lift multiplicities. So the run is a run witness of
that form (`sortedRunWitness`), and the cell at zero is a Hadamard part of it
(`sortedZeroSheet_isBlockHadamardPart`). Read over the algebraic numbers, the
cell at zero is a twinned Hadamard block with the two transfers to the block,
so Theorem B (3) for bipartite blocks holds with a twinned Hadamard block that
is itself a Hadamard part of the normal form
(`blockForm_three_bipartite_cellAtZero`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Assembly SymPlGH.Paper.Formula SymPlGH.Paper.Choices
open scoped BigOperators

/-! ### Block Hadamard parts under relabelling and under a field embedding -/

section Transport

variable {K L R L' R' I J : Type} [Field K] [Fintype L'] [Fintype R'] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- A twinned block expansion carried along relabellings of the rows and the
columns. -/
def TwinnedBlockExpansion.relabel [Fintype L] [Fintype R] {H : Matrix I J K} {B : Matrix L R K}
    (T : TwinnedBlockExpansion H B) (e : L' ≃ L) (e' : R' ≃ R) :
    TwinnedBlockExpansion H (fun x y => B (e x) (e' y)) where
  rowIndex x := T.rowIndex (e x)
  colIndex y := T.colIndex (e' y)
  rowIndex_surjective i := by
    obtain ⟨x, hx⟩ := T.rowIndex_surjective i
    exact ⟨e.symm x, by simp [hx]⟩
  colIndex_surjective j := by
    obtain ⟨y, hy⟩ := T.colIndex_surjective j
    exact ⟨e'.symm y, by simp [hy]⟩
  scale := T.scale
  scale_ne_zero := T.scale_ne_zero
  rowPhase x := T.rowPhase (e x)
  colPhase y := T.colPhase (e' y)
  rowPhase_finOrder x := T.rowPhase_finOrder (e x)
  colPhase_finOrder y := T.colPhase_finOrder (e' y)
  entry x y := T.entry (e x) (e' y)

omit [Fintype R'] [Fintype I] [Fintype J] [DecidableEq J] in
theorem TwinnedBlockExpansion.rowPowerSum_relabel {_ : Fintype L} {_ : Fintype R}
    {H : Matrix I J K} {B : Matrix L R K} (T : TwinnedBlockExpansion H B) (e : L' ≃ L)
    (e' : R' ≃ R) (i : I) (d : ℕ) : (T.relabel e e').rowPowerSum i d = T.rowPowerSum i d := by
  unfold TwinnedBlockExpansion.rowPowerSum
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Fintype.sum_equiv e _ _ fun x => rfl

omit [Fintype L'] [Fintype I] [Fintype J] [DecidableEq I] in
theorem TwinnedBlockExpansion.colPowerSum_relabel {_ : Fintype L} {_ : Fintype R}
    {H : Matrix I J K} {B : Matrix L R K} (T : TwinnedBlockExpansion H B) (e : L' ≃ L)
    (e' : R' ≃ R) (j : J) (d : ℕ) : (T.relabel e e').colPowerSum j d = T.colPowerSum j d := by
  unfold TwinnedBlockExpansion.colPowerSum
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Fintype.sum_equiv e' _ _ fun y => rfl

omit [Fintype I] [Fintype J] in
/-- **A block Hadamard part stays one under relabellings of its rows and
columns.** -/
theorem IsBlockHadamardPart.relabel {_ : Fintype L} {_ : Fintype R} {H : Matrix I J K}
    {ε : I → ℕ → K} {ε' : J → ℕ → K} {Z Z' : Set ℕ} {B : Matrix L R K}
    (h : IsBlockHadamardPart H ε ε' Z Z' B) (e : L' ≃ L) (e' : R' ≃ R) :
    IsBlockHadamardPart H ε ε' Z Z' (fun x y => B (e x) (e' y)) := by
  obtain ⟨T, c, c', ⟨hc, hZ, hμ⟩, ⟨hd, hW, hν⟩⟩ := h
  refine ⟨T.relabel e e', c, c', ⟨hc, fun d hd i => ?_, fun i d => ?_⟩,
    ⟨hd, fun d hd' j => ?_, fun j d => ?_⟩⟩
  · rw [T.rowPowerSum_relabel]; exact hZ d hd i
  · rw [T.rowPowerSum_relabel]; exact hμ i d
  · rw [T.colPowerSum_relabel]; exact hW d hd' j
  · rw [T.colPowerSum_relabel]; exact hν j d

end Transport

section PullSide

variable {K M I : Type} [Field K] [Field M] [Fintype I] {f : K →+* M} (hf : Function.Injective f)

include hf in
/-- One side of a Hadamard part read back along an embedding: power sums whose
images are `c(d)` times the images of the multipliers are themselves constants
times the multipliers, the constants nonzero where the `c(d)` are. -/
theorem exists_side_constants_of_map {ε : I → ℕ → K} {Z : Set ℕ} {μ : I → ℕ → K}
    {c : ℕ → M} (hc : ∀ d, d ∉ Z → c d ≠ 0) (hZ : ∀ d ∈ Z, ∀ i, f (μ i d) = 0)
    (hμ : ∀ i d, f (μ i d) = c d * f (ε i d)) :
    ∃ c' : ℕ → K, (∀ d, d ∉ Z → c' d ≠ 0) ∧ (∀ d ∈ Z, ∀ i, μ i d = 0) ∧
      ∀ i d, μ i d = c' d * ε i d := by
  classical
  let c' : ℕ → K := fun d => if hb : ∃ i, ε i d ≠ 0 then μ hb.choose d / ε hb.choose d else 1
  have hc' : ∀ d, (∃ i, ε i d ≠ 0) → f (c' d) = c d := by
    intro d hb
    simp only [c', hb, ↓reduceDIte, map_div₀, hμ]
    exact mul_div_cancel_right₀ _ ((map_ne_zero f).2 hb.choose_spec)
  refine ⟨c', fun d hd => ?_, fun d hd i => hf (by rw [hZ d hd i, map_zero]), fun i d => hf ?_⟩
  · by_cases hb : ∃ i, ε i d ≠ 0
    · intro h0
      have := hc' d hb
      rw [h0, map_zero] at this
      exact hc d hd this.symm
    · simp only [c', hb, ↓reduceDIte]
      exact one_ne_zero
  · rw [hμ, map_mul]
    by_cases hb : ∃ i, ε i d ≠ 0
    · rw [hc' d hb]
    · have h0 : ε i d = 0 := by
        by_contra h
        exact hb ⟨i, h⟩
      rw [h0, map_zero, mul_zero, mul_zero]

end PullSide

section Pull

variable {K M L R I J : Type} [Field K] [Field M] [Fintype L] [Fintype R] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {f : K →+* M} (hf : Function.Injective f)
  (hroots : ∀ z : M, IsOfFinOrder z → ∃ w, f w = z)

include hf hroots in
/-- **A block Hadamard part read back along a field embedding.** If the image
of `B` under an embedding `f` that reaches every root of unity is a block
Hadamard part for the image of a Hadamard factor `H` without zero entry and the
images of the multipliers of the two sides, then `B` is a block Hadamard part
for `H` and those multipliers, with the same vanishing degrees. -/
theorem IsBlockHadamardPart.of_map {H : Matrix I J K} (hH : ∀ a b, H a b ≠ 0)
    {ε : I → ℕ → K} {ε' : J → ℕ → K} {Z Z' : Set ℕ} {B : Matrix L R K}
    (h : IsBlockHadamardPart (H.map f) (fun i d => f (ε i d)) (fun j d => f (ε' j d)) Z Z'
      (B.map f)) :
    IsBlockHadamardPart H ε ε' Z Z' B := by
  classical
  obtain ⟨T, c, c', ⟨hc, hZ, hμ⟩, ⟨hd, hW, hν⟩⟩ := h
  let φ : L → K := fun x => pre f (T.rowPhase x)
  let φ' : R → K := fun y => pre f (T.colPhase y)
  have hφ : ∀ x, f (φ x) = T.rowPhase x := fun x =>
    map_pre (NormalForm.mem_range_of_isOfFinOrder hroots (T.rowPhase_finOrder x))
  have hφ' : ∀ y, f (φ' y) = T.colPhase y := fun y =>
    map_pre (NormalForm.mem_range_of_isOfFinOrder hroots (T.colPhase_finOrder y))
  have hφ0 : ∀ x, φ x ≠ 0 := fun x h0 => by
    have := hφ x
    rw [h0, map_zero] at this
    exact (T.rowPhase_finOrder x).isUnit.ne_zero this.symm
  have hφ0' : ∀ y, φ' y ≠ 0 := fun y h0 => by
    have := hφ' y
    rw [h0, map_zero] at this
    exact (T.colPhase_finOrder y).isUnit.ne_zero this.symm
  let σ : K := if hC : Nonempty L ∧ Nonempty R then
      B hC.1.some hC.2.some /
        (φ hC.1.some * φ' hC.2.some * H (T.rowIndex hC.1.some) (T.colIndex hC.2.some))
    else 1
  have hσ : ∀ (x : L) (y : R), f σ = T.scale := by
    intro x y
    have hC : Nonempty L ∧ Nonempty R := ⟨⟨x⟩, ⟨y⟩⟩
    have e := T.entry hC.1.some hC.2.some
    simp only [Matrix.map_apply] at e
    have hq : f (φ hC.1.some * φ' hC.2.some * H (T.rowIndex hC.1.some) (T.colIndex hC.2.some)) ≠
        0 := (map_ne_zero f).2 (mul_ne_zero (mul_ne_zero (hφ0 _) (hφ0' _)) (hH _ _))
    simp only [σ, hC, and_self, ↓reduceDIte, map_div₀]
    rw [div_eq_iff hq, e]
    simp only [map_mul, hφ, hφ']
    ring
  have hσ0 : σ ≠ 0 := by
    by_cases hC : Nonempty L ∧ Nonempty R
    · intro h0
      have := hσ hC.1.some hC.2.some
      rw [h0, map_zero] at this
      exact T.scale_ne_zero this.symm
    · simp only [σ, hC, ↓reduceDIte]
      exact one_ne_zero
  let T' : TwinnedBlockExpansion H B :=
    { rowIndex := T.rowIndex
      colIndex := T.colIndex
      rowIndex_surjective := T.rowIndex_surjective
      colIndex_surjective := T.colIndex_surjective
      scale := σ
      scale_ne_zero := hσ0
      rowPhase := φ
      colPhase := φ'
      rowPhase_finOrder := fun x =>
        (isOfFinOrder_map_iff f hf _).1 ((hφ x).symm ▸ T.rowPhase_finOrder x)
      colPhase_finOrder := fun y =>
        (isOfFinOrder_map_iff f hf _).1 ((hφ' y).symm ▸ T.colPhase_finOrder y)
      entry := fun x y => hf (by
        have e := T.entry x y
        simp only [Matrix.map_apply] at e
        rw [e, map_mul, map_mul, map_mul, hσ x y, hφ, hφ']) }
  have hrow : ∀ i d, f (T'.rowPowerSum i d) = T.rowPowerSum i d := fun i d => by
    unfold TwinnedBlockExpansion.rowPowerSum
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_pow, hφ]
  have hcol : ∀ j d, f (T'.colPowerSum j d) = T.colPowerSum j d := fun j d => by
    unfold TwinnedBlockExpansion.colPowerSum
    rw [map_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [map_pow, hφ']
  obtain ⟨e, he, heZ, heμ⟩ := exists_side_constants_of_map hf (ε := ε) (μ := T'.rowPowerSum) hc
    (fun d hd i => by rw [hrow]; exact hZ d hd i) (fun i d => by rw [hrow]; exact hμ i d)
  obtain ⟨e', he', heZ', heμ'⟩ := exists_side_constants_of_map hf (ε := ε') (μ := T'.colPowerSum) hd
    (fun d hd j => by rw [hcol]; exact hW d hd j) (fun j d => by rw [hcol]; exact hν j d)
  exact ⟨T', e, e', ⟨he, heZ, heμ⟩, ⟨he', heZ', heμ'⟩⟩

end Pull

/-! ### The sheet of a bipartite run witness -/

namespace BipartiteNormalForm

variable {l r : ℕ} {A : Fin l → Fin r → Qbar}

/-- **The sheet of a bipartite run witness is a block Hadamard part of the image
of the form**: on each side its power sums are, degree by degree, one constant
times the images of the multipliers of the profile law of that side, nonzero
off the vanishing degrees of that side and zero on them. -/
theorem RunWitness.is_block_hadamard_part {ι : Qbar →+* ℂ} {F : BipartiteNormalForm A}
    (W : F.RunWitness ι) :
    IsBlockHadamardPart (F.hadamard.map ι) (fun a d => ι (F.rowProfileLaw.multiplier a d))
      (fun a d => ι (F.colProfileLaw.multiplier a d))
      (vanishingDegrees F.rowPhase F.rowMagnitude) (vanishingDegrees F.colPhase F.colMagnitude)
      (W.presentation.sheet W.rowWord W.colWord) := by
  obtain ⟨c, hc, hZ, hμ⟩ := cell_moments F.rowPhase F.rowMagnitude F.rowProfileLaw F.rowSignLaw
    W.rowMult W.rowAdmissible.2.1 W.rowAdmissible.2.2 0
  obtain ⟨c', hc', hZ', hμ'⟩ := cell_moments F.colPhase F.colMagnitude F.colProfileLaw
    F.colSignLaw W.colMult W.colAdmissible.2.1 W.colAdmissible.2.2 0
  choose κ hκ0 hκ using W.rowMoments
  choose κ' hκ0' hκ' using W.colMoments
  refine ⟨W.expansion, fun d => κ d * ι (c d), fun d => κ' d * ι (c' d),
    ⟨fun d hd => mul_ne_zero (hκ0 d) ((map_ne_zero ι).2 (hc d hd)),
      fun d hd a => by rw [hκ d a, hZ d hd a, map_zero, mul_zero],
      fun a d => by rw [hκ d a, hμ a d, map_mul, mul_assoc]⟩,
    ⟨fun d hd => mul_ne_zero (hκ0' d) ((map_ne_zero ι).2 (hc' d hd)),
      fun d hd a => by rw [hκ' d a, hZ' d hd a, map_zero, mul_zero],
      fun a d => by rw [hκ' d a, hμ' a d, map_mul, mul_assoc]⟩⟩

end BipartiteNormalForm

/-! ### The run witness of a passing two-shore run -/

section Witness

variable {l r : ℕ} {A : Fin l → Fin r → Qbar} {ι : Qbar →+* ℂ} (hA : ∀ x y, ι (A x y) ≠ 0)
  (R : Run fun x y => ι (A x y)) (pass : ProfileLaws R.B) (hl : 0 < l) (hr : 0 < r)
  (G : GridPresentation R.lift.table) (red : G.Reduced)

/-- The row side of the form of a passing two-shore run. -/
def sortedRowShore :
    ShoreForm (sortedRowRun hA R pass hl hr G).word (sortedRowRun hA R pass hl hr G).index
      (sortedRowRun hA R pass hl hr G).μ (sortedRowRun hA R pass hl hr G).θ :=
  Classical.choice (sortedRowRun hA R pass hl hr G).nonempty_shoreForm

/-- The column side of the form of a passing two-shore run. -/
def sortedColShore :
    ShoreForm (sortedColRun hA R pass hl hr G).word (sortedColRun hA R pass hl hr G).index
      (sortedColRun hA R pass hl hr G).μ (sortedColRun hA R pass hl hr G).θ :=
  Classical.choice (sortedColRun hA R pass hl hr G).nonempty_shoreForm

/-- The complex form of the run, with the chosen sides. -/
abbrev sortedForm : BipartiteNormalForm fun x y => ι (A x y) :=
  sortedComplexForm hA R pass hl hr G red (sortedRowShore hA R pass hl hr G)
    (sortedColShore hA R pass hl hr G)

/-- The number of copies in the lift of a row colour of twin number `k`. -/
def sortedRowMult (k : Fin (sortedRowShore hA R pass hl hr G).twins) : ℕ :=
  (sortedRowRun hA R pass hl hr G).shoreMult (sortedRowShore hA R pass hl hr G) k

/-- The number of copies in the lift of a column colour of twin number `k`. -/
def sortedColMult (k : Fin (sortedColShore hA R pass hl hr G).twins) : ℕ :=
  (sortedColRun hA R pass hl hr G).shoreMult (sortedColShore hA R pass hl hr G) k

theorem sortedRunForm_rowPhase (s a k) :
    ι ((sortedRunForm hA R pass hl hr G red).rowPhase s a k) =
      (sortedRowShore hA R pass hl hr G).phase s a k :=
  map_pre (NormalForm.mem_range_of_isOfFinOrder (exists_preimage_of_isOfFinOrder ι)
    ((sortedRowShore hA R pass hl hr G).phase_root s a k))

theorem sortedRunForm_colPhase (s a k) :
    ι ((sortedRunForm hA R pass hl hr G red).colPhase s a k) =
      (sortedColShore hA R pass hl hr G).phase s a k :=
  map_pre (NormalForm.mem_range_of_isOfFinOrder (exists_preimage_of_isOfFinOrder ι)
    ((sortedColShore hA R pass hl hr G).phase_root s a k))

theorem sortedRunForm_rowMagnitude (k) :
    ι ((sortedRunForm hA R pass hl hr G red).rowMagnitude k) =
      (sortedRowShore hA R pass hl hr G).magnitude k /
        (sortedRowShore hA R pass hl hr G).magnitude
          (sortedForm hA R pass hl hr G red).firstRowTwin :=
  map_pre ((sortedForm hA R pass hl hr G red).mem_range_rowMagnitude
    (exists_preimage_of_isOfFinOrder ι) k)

theorem sortedRunForm_colMagnitude (k) :
    ι ((sortedRunForm hA R pass hl hr G red).colMagnitude k) =
      (sortedColShore hA R pass hl hr G).magnitude k /
        (sortedColShore hA R pass hl hr G).magnitude
          (sortedForm hA R pass hl hr G red).firstColTwin :=
  map_pre ((sortedForm hA R pass hl hr G red).mem_range_colMagnitude
    (exists_preimage_of_isOfFinOrder ι) k)

theorem sortedRunForm_hadamard (a b) :
    ι ((sortedRunForm hA R pass hl hr G red).hadamard a b) =
      G.core ((sortedRowRun hA R pass hl hr G).eC.symm a)
        ((sortedRowRun hA R pass hl hr G).eC.symm b) :=
  map_pre (NormalForm.mem_range_of_isOfFinOrder (exists_preimage_of_isOfFinOrder ι)
    ((sortedForm hA R pass hl hr G red).hadamard_isRootHadamard.1 a b))

/-- The lift multiplicities of the rows are admissible for the form of the run. -/
theorem sortedRowMult_admissible :
    (sortedRunForm hA R pass hl hr G red).RowAdmissible (sortedRowMult hA R pass hl hr G) := by
  have hc := (sortedRowShore hA R pass hl hr G).magnitude_reduced.1
    (sortedForm hA R pass hl hr G red).firstRowTwin
  refine ⟨(sortedRowRun hA R pass hl hr G).shoreMult_pos (sortedRowShore hA R pass hl hr G),
    fun k k' h => ?_, fun a d hprof => ?_⟩
  · apply (sortedRowRun hA R pass hl hr G).shoreMult_eq (sortedRowShore hA R pass hl hr G)
    have h' := congrArg ι h
    rw [sortedRunForm_rowMagnitude, sortedRunForm_rowMagnitude] at h'
    exact (div_left_inj' hc).mp h'
  · intro hsum
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hprof
    have hv' := map_phaseProfile_pull ι.injective hc
      (sortedRunForm_rowPhase hA R pass hl hr G red)
      (sortedRunForm_rowMagnitude hA R pass hl hr G red) 0 a d v
    have hne : phaseProfile (sortedRowShore hA R pass hl hr G).phase
        (sortedRowShore hA R pass hl hr G).magnitude 0 a d ≠ 0 := by
      intro h0
      apply hv
      apply ι.injective
      refine hv'.trans ((congrFun h0 _).trans ?_)
      simp
    apply (sortedRowRun hA R pass hl hr G).sum_shoreMult_ne_zero
      (sortedRowShore hA R pass hl hr G) a d hne
    have hsum' := congrArg ι hsum
    rw [map_zero, map_sum] at hsum'
    rw [← hsum']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_natCast, map_pow]
    exact congrArg (fun z => (sortedRowMult hA R pass hl hr G k : ℂ) * z ^ d)
      (sortedRunForm_rowPhase hA R pass hl hr G red 0 a k).symm

/-- The lift multiplicities of the columns are admissible for the form of the
run. -/
theorem sortedColMult_admissible :
    (sortedRunForm hA R pass hl hr G red).ColAdmissible (sortedColMult hA R pass hl hr G) := by
  have hc := (sortedColShore hA R pass hl hr G).magnitude_reduced.1
    (sortedForm hA R pass hl hr G red).firstColTwin
  refine ⟨(sortedColRun hA R pass hl hr G).shoreMult_pos (sortedColShore hA R pass hl hr G),
    fun k k' h => ?_, fun a d hprof => ?_⟩
  · apply (sortedColRun hA R pass hl hr G).shoreMult_eq (sortedColShore hA R pass hl hr G)
    have h' := congrArg ι h
    rw [sortedRunForm_colMagnitude, sortedRunForm_colMagnitude] at h'
    exact (div_left_inj' hc).mp h'
  · intro hsum
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hprof
    have hv' := map_phaseProfile_pull ι.injective hc
      (sortedRunForm_colPhase hA R pass hl hr G red)
      (sortedRunForm_colMagnitude hA R pass hl hr G red) 0 a d v
    have hne : phaseProfile (sortedColShore hA R pass hl hr G).phase
        (sortedColShore hA R pass hl hr G).magnitude 0 a d ≠ 0 := by
      intro h0
      apply hv
      apply ι.injective
      refine hv'.trans ((congrFun h0 _).trans ?_)
      simp
    apply (sortedColRun hA R pass hl hr G).sum_shoreMult_ne_zero
      (sortedColShore hA R pass hl hr G) a d hne
    have hsum' := congrArg ι hsum
    rw [map_zero, map_sum] at hsum'
    rw [← hsum']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_natCast, map_pow]
    exact congrArg (fun z => (sortedColMult hA R pass hl hr G k : ℂ) * z ^ d)
      (sortedRunForm_colPhase hA R pass hl hr G red 0 a k).symm

/-- The sheet of the presentation at the words zero as a twinned block
expansion of the Hadamard factor of the form of the run. -/
def sortedZeroExpansion :
    TwinnedBlockExpansion ((sortedRunForm hA R pass hl hr G red).hadamard.map ι)
      (G.sheet (fun _ => false) fun _ => false) where
  rowIndex i := (sortedRowRun hA R pass hl hr G).eC (G.leftCore i.1)
  colIndex j := (sortedRowRun hA R pass hl hr G).eC (G.rightCore j.1)
  rowIndex_surjective a := by
    obtain ⟨i, hc, hw⟩ := G.left_onto ((sortedRowRun hA R pass hl hr G).eC.symm a) fun _ => false
    refine ⟨⟨i, hw⟩, ?_⟩
    show (sortedRowRun hA R pass hl hr G).eC (G.leftCore i) = a
    rw [hc]
    exact Equiv.apply_symm_apply _ _
  colIndex_surjective b := by
    obtain ⟨j, hc, hw⟩ := G.right_onto ((sortedRowRun hA R pass hl hr G).eC.symm b) fun _ => false
    refine ⟨⟨j, hw⟩, ?_⟩
    show (sortedRowRun hA R pass hl hr G).eC (G.rightCore j) = b
    rw [hc]
    exact Equiv.apply_symm_apply _ _
  scale := G.scale
  scale_ne_zero := G.scale_ne_zero
  rowPhase i := G.leftPhase i.1
  colPhase j := G.rightPhase j.1
  rowPhase_finOrder i := G.leftPhase_torsion i.1
  colPhase_finOrder j := G.rightPhase_torsion j.1
  entry i j := by
    change R.lift.table i.1 j.1 = _
    rw [G.entry, i.2, j.2, wordFactor_self, mul_one]
    have e : (sortedRunForm hA R pass hl hr G red).hadamard.map ι
        ((sortedRowRun hA R pass hl hr G).eC (G.leftCore i.1))
        ((sortedRowRun hA R pass hl hr G).eC (G.rightCore j.1)) =
          G.core (G.leftCore i.1) (G.rightCore j.1) :=
      (sortedRunForm_hadamard hA R pass hl hr G red _ _).trans (congrArg₂ G.core
        ((sortedRowRun hA R pass hl hr G).eC.symm_apply_apply (G.leftCore i.1))
        ((sortedRowRun hA R pass hl hr G).eC.symm_apply_apply (G.rightCore j.1)))
    rw [e]

theorem sortedZeroExpansion_rowPowerSum (a) (d : ℕ) :
    (sortedZeroExpansion hA R pass hl hr G red).rowPowerSum a d =
      1 * ι (∑ k, (sortedRowMult hA R pass hl hr G k : Qbar) *
        (sortedRunForm hA R pass hl hr G red).rowPhase 0 a k ^ d) := by
  classical
  rw [one_mul, map_sum]
  have e : ∑ k, ι ((sortedRowMult hA R pass hl hr G k : Qbar) *
      (sortedRunForm hA R pass hl hr G red).rowPhase 0 a k ^ d) =
      ∑ k, (sortedRowMult hA R pass hl hr G k : ℂ) *
        (sortedRowShore hA R pass hl hr G).phase 0 a k ^ d := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_natCast, map_pow]
    exact congrArg (fun z => (sortedRowMult hA R pass hl hr G k : ℂ) * z ^ d)
      (sortedRunForm_rowPhase hA R pass hl hr G red 0 a k)
  rw [e]
  have hs := (sortedRowRun hA R pass hl hr G).sum_shoreMult (sortedRowShore hA R pass hl hr G) a d
  change _ = ∑ k, ((sortedRowRun hA R pass hl hr G).shoreMult
    (sortedRowShore hA R pass hl hr G) k : ℂ) *
    (sortedRowShore hA R pass hl hr G).phase 0 a k ^ d
  rw [hs]
  change _ = labelMoment G.leftCore G.leftWord G.leftPhase
    ((sortedRowRun hA R pass hl hr G).eC.symm a) (fun _ => false) d
  unfold TwinnedBlockExpansion.rowPowerSum labelMoment
  rw [Finset.sum_filter]
  have key := sum_subtype_ite (fun i => G.leftWord i = fun _ => false)
    (fun i => (sortedRowRun hA R pass hl hr G).eC (G.leftCore i) = a) (fun i => G.leftPhase i ^ d)
  refine Eq.trans ?_ (key.trans ?_)
  · convert rfl <;> rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  have this : ((sortedRowRun hA R pass hl hr G).eC (G.leftCore i) = a) ↔
      G.leftCore i = (sortedRowRun hA R pass hl hr G).eC.symm a := (Equiv.eq_symm_apply _).symm
  by_cases hQ : (sortedRowRun hA R pass hl hr G).eC (G.leftCore i) = a <;>
    by_cases hP : G.leftWord i = fun _ => false
  · rw [ite_eq_left ⟨hQ, hP⟩, ite_eq_left ⟨this.mp hQ, hP⟩]
  · rw [ite_eq_right (fun h => hP h.2), ite_eq_right (fun h => hP h.2)]
  · rw [ite_eq_right (fun h => hQ h.1), ite_eq_right (fun h => hQ (this.mpr h.1))]
  · rw [ite_eq_right (fun h => hQ h.1), ite_eq_right (fun h => hQ (this.mpr h.1))]

theorem sortedZeroExpansion_colPowerSum (b) (d : ℕ) :
    (sortedZeroExpansion hA R pass hl hr G red).colPowerSum b d =
      1 * ι (∑ k, (sortedColMult hA R pass hl hr G k : Qbar) *
        (sortedRunForm hA R pass hl hr G red).colPhase 0 b k ^ d) := by
  classical
  rw [one_mul, map_sum]
  have e : ∑ k, ι ((sortedColMult hA R pass hl hr G k : Qbar) *
      (sortedRunForm hA R pass hl hr G red).colPhase 0 b k ^ d) =
      ∑ k, (sortedColMult hA R pass hl hr G k : ℂ) *
        (sortedColShore hA R pass hl hr G).phase 0 b k ^ d := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_natCast, map_pow]
    exact congrArg (fun z => (sortedColMult hA R pass hl hr G k : ℂ) * z ^ d)
      (sortedRunForm_colPhase hA R pass hl hr G red 0 b k)
  rw [e]
  have hs := (sortedColRun hA R pass hl hr G).sum_shoreMult (sortedColShore hA R pass hl hr G) b d
  change _ = ∑ k, ((sortedColRun hA R pass hl hr G).shoreMult
    (sortedColShore hA R pass hl hr G) k : ℂ) *
    (sortedColShore hA R pass hl hr G).phase 0 b k ^ d
  rw [hs]
  change _ = labelMoment G.rightCore G.rightWord G.rightPhase
    ((sortedRowRun hA R pass hl hr G).eC.symm b) (fun _ => false) d
  unfold TwinnedBlockExpansion.colPowerSum labelMoment
  rw [Finset.sum_filter]
  have key := sum_subtype_ite (fun j => G.rightWord j = fun _ => false)
    (fun j => (sortedRowRun hA R pass hl hr G).eC (G.rightCore j) = b) (fun j => G.rightPhase j ^ d)
  refine Eq.trans ?_ (key.trans ?_)
  · convert rfl <;> rfl
  refine Finset.sum_congr rfl fun j _ => ?_
  have this : ((sortedRowRun hA R pass hl hr G).eC (G.rightCore j) = b) ↔
      G.rightCore j = (sortedRowRun hA R pass hl hr G).eC.symm b := (Equiv.eq_symm_apply _).symm
  by_cases hQ : (sortedRowRun hA R pass hl hr G).eC (G.rightCore j) = b <;>
    by_cases hP : G.rightWord j = fun _ => false
  · rw [ite_eq_left ⟨hQ, hP⟩, ite_eq_left ⟨this.mp hQ, hP⟩]
  · rw [ite_eq_right (fun h => hP h.2), ite_eq_right (fun h => hP h.2)]
  · rw [ite_eq_right (fun h => hQ h.1), ite_eq_right (fun h => hQ (this.mpr h.1))]
  · rw [ite_eq_right (fun h => hQ h.1), ite_eq_right (fun h => hQ (this.mpr h.1))]

end Witness

section WitnessPass

variable {l r : ℕ} {A : Fin l → Fin r → Qbar} {ι : Qbar →+* ℂ} (hA : ∀ x y, ι (A x y) ≠ 0)
  (R : Run fun x y => ι (A x y)) (pass : M1Pass R.B) (hl : 0 < l) (hr : 0 < r)
  (G : GridPresentation R.lift.table) (red : G.Reduced)

/-- **A passing two-shore run is a run witness of its bipartite normal form.** -/
def sortedRunWitness : (sortedRunForm hA R pass.2 hl hr G red).RunWitness ι where
  run := R
  pass := pass
  presentation := G
  reduced := red
  rowWord := fun _ => false
  colWord := fun _ => false
  rowMult := sortedRowMult hA R pass.2 hl hr G
  colMult := sortedColMult hA R pass.2 hl hr G
  rowAdmissible := sortedRowMult_admissible hA R pass.2 hl hr G red
  colAdmissible := sortedColMult_admissible hA R pass.2 hl hr G red
  expansion := sortedZeroExpansion hA R pass.2 hl hr G red
  rowMoments d := ⟨1, one_ne_zero, fun a => sortedZeroExpansion_rowPowerSum hA R pass.2 hl hr G red a d⟩
  colMoments d := ⟨1, one_ne_zero, fun b => sortedZeroExpansion_colPowerSum hA R pass.2 hl hr G red b d⟩

/-- **The cell at zero of a passing two-shore run is a Hadamard part of the
bipartite normal form of the run.** -/
theorem sortedZeroSheet_isBlockHadamardPart :
    IsBlockHadamardPart ((sortedRunForm hA R pass.2 hl hr G red).hadamard.map ι)
      (fun a d => ι ((sortedRunForm hA R pass.2 hl hr G red).rowProfileLaw.multiplier a d))
      (fun a d => ι ((sortedRunForm hA R pass.2 hl hr G red).colProfileLaw.multiplier a d))
      (vanishingDegrees (sortedRunForm hA R pass.2 hl hr G red).rowPhase
        (sortedRunForm hA R pass.2 hl hr G red).rowMagnitude)
      (vanishingDegrees (sortedRunForm hA R pass.2 hl hr G red).colPhase
        (sortedRunForm hA R pass.2 hl hr G red).colMagnitude)
      (G.sheet (fun _ => false) fun _ => false) :=
  (sortedRunWitness hA R pass hl hr G red).is_block_hadamard_part

end WitnessPass

/-! ### Theorem B (3) for bipartite blocks with the cell at zero -/

/-- A presentation of a table carries over to an equal table, with its
reduction and the block Hadamard parts among its sheets at the words zero. -/
theorem exists_reduced_blockHadamardPart_of_eq {m n : ℕ} {D D' : Fin m → Fin n → ℂ}
    (h : D = D') (G : GridPresentation D) (red : G.Reduced) {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {H : Matrix I J ℂ} {ε : I → ℕ → ℂ} {ε' : J → ℕ → ℂ}
    {Z Z' : Set ℕ}
    (hG : IsBlockHadamardPart H ε ε' Z Z' (G.sheet (fun _ => false) fun _ => false)) :
    ∃ G' : GridPresentation D', G'.Reduced ∧
      IsBlockHadamardPart H ε ε' Z Z' (G'.sheet (fun _ => false) fun _ => false) := by
  subst h
  exact ⟨G, red, hG⟩

/-- **Theorem B (3), bipartite blocks, with the cell at zero.** If the problem
of the bipartite double of a zero-free rectangular block on two nonempty sides
is not `#P`-hard, the block has a bipartite normal form `Fb`, and the cell at
zero of the structural reduction is a twinned Hadamard block `B₀` that is a
Hadamard part of `Fb`, such that the problem of the bipartite double of the
block is in FP if that of `B₀` is and `#P`-hard if that of `B₀` is. -/
theorem blockForm_three_bipartite_cellAtZero {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (hl : 0 < l) (hr : 0 < r) (zeroFree : ∀ i j, B i j ≠ 0)
    (notHard : ¬ IsTuringHard (SymPlGH.Paper.bipartiteDouble F B)) :
    ∃ Fb : BipartiteNormalForm (fun x y => F.intoQbar (B x y)),
      ∃ (l₀ r₀ : ℕ) (B₀ : Fin l₀ → Fin r₀ → F.K), SymPlGH.Paper.IsTwinnedHadamardBlock F B₀ ∧
      Fb.IsHadamardPartOf (Matrix.of fun i j => F.intoQbar (B₀ i j)) ∧
      (HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B₀) →
        HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B)) ∧
      (IsTuringHard (SymPlGH.Paper.bipartiteDouble F B₀) →
        IsTuringHard (SymPlGH.Paper.bipartiteDouble F B)) := by
  have notHard0 : ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 := fun h =>
    notHard ((SymPlGH.Paper.isTuringHard_member_sorted F B).1 h)
  -- the passing run, as in `exists_passing_sortedRun_of_not_hard`
  obtain ⟨B', zf, sp, toSpecial, hpur⟩ := exists_sortedPurification F B zeroFree
  have notHard' := toSpecial.not_hard notHard0
  have pass := m1Pass_of_notHard rectangularRank SymPlGH.Structure.Rectangular.profileNecessity
    (.sorted F B') ⟨hl, hr⟩ zf sp notHard'
  obtain ⟨k, power⟩ := exists_liftPower (EdgeProblem.sorted F B').entry hl hr zf sp
  let I : SortedLift.Input l r := ⟨F, B', hl, hr, zf, sp, pass.2⟩
  obtain ⟨lifted, toLift, -⟩ := sortedLift_atPower I k power pass.1
  obtain ⟨G0, -⟩ := EdgeProblem.hasPresentation_of_hasGrid
    (gridStructure _ lifted (toLift.not_hard notHard'))
  let R : Run (EdgeProblem.sorted F B).entry :=
    ⟨(EdgeProblem.sorted F B').entry, hpur, Choices.SortedLift.liftData I k power⟩
  obtain ⟨G, red⟩ := exists_reduced_of_eq (Choices.SortedLift.liftData_table I k power).symm
    G0.absorb G0.absorb_reduced
  have hA : ∀ x y, SymPlGH.Bridge.qbarComplexEmbedding (F.intoQbar (B x y)) ≠ 0 := fun x y =>
    (map_ne_zero _).mpr ((map_ne_zero _).mpr (zeroFree x y))
  -- the normal form of the run, and its cell at zero
  let Fb := sortedRunForm (A := fun x y => F.intoQbar (B x y)) hA R pass.2 hl hr G red
  have hHP := sortedZeroSheet_isBlockHadamardPart (A := fun x y => F.intoQbar (B x y)) hA R pass
    hl hr G red
  obtain ⟨G', red', hHP'⟩ :=
    exists_reduced_blockHadamardPart_of_eq (Choices.SortedLift.liftData_table I k power) G red hHP
  -- the cell at zero as a block, with its transfers
  have sheet := EdgeProblem.zeroSheet_isSheet (I.lift k) G' lifted trivial
  have toSheet : Transfers (I.lift k) (EdgeProblem.zeroSheet (I.lift k) G') :=
    ⟨zeroSheetForward _ G' lifted trivial red', zeroSheetReverse _ G' lifted trivial red'⟩
  have tr := (toSpecial.trans toLift).trans toSheet
  let B₀ := fun i j => (I.liftPres k 0).block (EdgeProblem.zeroRow (S := I.lift k) G' i)
    (EdgeProblem.zeroCol (S := I.lift k) G' j)
  refine ⟨Fb, _, _, B₀, (SymPlGH.Paper.isTwinnedHadamardBlock_iff_isSheet F B₀).2 sheet, ?_,
    fun h => (SymPlGH.Paper.hasPolynomialTimeAlgorithm_member_sorted F B).1
      (tr.1 ((SymPlGH.Paper.hasPolynomialTimeAlgorithm_member_sorted F B₀).2 h)),
    fun h => (SymPlGH.Paper.isTuringHard_member_sorted F B).1
      (tr.2 ((SymPlGH.Paper.isTuringHard_member_sorted F B₀).2 h))⟩
  -- the cell at zero over the algebraic numbers
  let e : Fin (EdgeProblem.zeroRowCount (S := I.lift k) G') ≃
      {x : Fin (I.lift k).rows // G'.leftWord x = fun _ => false} :=
    Equiv.ofBijective (fun i => ⟨EdgeProblem.zeroRow (S := I.lift k) G' i,
      EdgeProblem.zeroRow_word (S := I.lift k) G' i⟩)
      ⟨fun i j h => EdgeProblem.zeroRow_injective (S := I.lift k) G' (congrArg Subtype.val h),
        fun x => by
          obtain ⟨i, hi⟩ := EdgeProblem.zeroRow_onto (S := I.lift k) G' x.1 x.2
          exact ⟨i, Subtype.ext hi⟩⟩
  let e' : Fin (EdgeProblem.zeroColCount (S := I.lift k) G') ≃
      {y : Fin (I.lift k).cols // G'.rightWord y = fun _ => false} :=
    Equiv.ofBijective (fun j => ⟨EdgeProblem.zeroCol (S := I.lift k) G' j,
      EdgeProblem.zeroCol_word (S := I.lift k) G' j⟩)
      ⟨fun i j h => EdgeProblem.zeroCol_injective (S := I.lift k) G' (congrArg Subtype.val h),
        fun y => by
          obtain ⟨j, hj⟩ := EdgeProblem.zeroCol_onto (S := I.lift k) G' y.1 y.2
          exact ⟨j, Subtype.ext hj⟩⟩
  have hrel := hHP'.relabel e e'
  exact IsBlockHadamardPart.of_map SymPlGH.Bridge.qbarComplexEmbedding.injective
    (exists_preimage_of_isOfFinOrder _) (BipartiteNormalForm.hadamard_ne_zero Fb) hrel

end SymPlGH.Paper
