module

public import SymPlGH.Paper.NormalForm.TypesForm
public import SymPlGH.Paper.Choices.Theorem
public import SymPlGH.Assembly.FiniteType

/-!
# The type of a sheet and the type of the Hadamard parts

Finite type is unchanged under a field embedding (`finiteType_map_iff`), and
finite raw type of an edge problem, read over the algebraic numbers, is the
finite type of the paper (`EdgeProblem.frt_ordinary_iff`,
`EdgeProblem.frt_sorted_iff`).

A *run witness* of a normal form is a passing run of the structural reduction
on the complex image of the block, with a reduced presentation whose sheet at
some words is a twinned expansion of the Hadamard factor of the form with the
power sums of a Hadamard part. The sheets of two passing runs have finite raw
type together (Section 47). Hence the Hadamard parts of two normal
forms of one block that have run witnesses have finite type together
(`NormalForm.finiteType_hadamardPart_iff_of_runWitness`): all Hadamard parts
of one block have the same type, across normal forms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Paper SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Structure SymPlGH.Paper.Choices
open scoped BigOperators Classical

/-! ### Field embeddings -/

theorem finiteType_map_iff {K K' C : Type} [Field K] [Field K'] [Fintype C] (M : Matrix C C K)
    (φ : K →+* K') : FiniteType (M.map φ) ↔ FiniteType M := by
  rw [finiteType_iff_ordinaryFRT, finiteType_iff_ordinaryFRT]
  exact ordinaryFRT_map_iff M φ

theorem finiteTypeBlock_map_iff {K K' L R : Type} [Field K] [Field K'] [Fintype L] [Fintype R]
    (B : Matrix L R K) (φ : K →+* K') : FiniteTypeBlock (B.map φ) ↔ FiniteTypeBlock B := by
  rw [finiteTypeBlock_iff_sortedFRT, finiteTypeBlock_iff_sortedFRT]
  exact sortedFRT_map_iff B φ

/-- Finite raw type of an ordinary edge is finite type of its matrix over the
algebraic numbers. -/
theorem EdgeProblem.frt_ordinary_iff {q : ℕ} (P : Presentation q) :
    (EdgeProblem.ordinary P).FRT ↔ FiniteType (Matrix.of P.denotation.table) := by
  rw [finiteType_iff_ordinaryFRT]
  exact (ordinaryFRT_map_iff (Matrix.of P.interaction.table) P.field.intoQbar).symm

/-- Finite raw type of a sorted edge is finite type of its block over the
algebraic numbers. -/
theorem EdgeProblem.frt_sorted_iff {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) :
    (EdgeProblem.sorted F B).FRT ↔ FiniteTypeBlock (Matrix.of fun x y => F.intoQbar (B x y)) := by
  rw [finiteTypeBlock_iff_sortedFRT]
  exact (sortedFRT_map_iff (Matrix.of B) F.intoQbar).symm

/-! ### Twinned expansions under a field embedding -/

theorem isOfFinOrder_map {K K' : Type} [Field K] [Field K'] (φ : K →+* K') {x : K}
    (h : IsOfFinOrder x) : IsOfFinOrder (φ x) := by
  obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← map_pow, hx, map_one]⟩

section Map

variable {K K' C I : Type} [Field K] [Field K'] [Fintype C] [Fintype I] [DecidableEq I]

/-- The image of a twinned expansion under a field embedding. -/
def TwinnedExpansion.map {H : Matrix I I K} {D : Matrix C C K} (T : TwinnedExpansion H D)
    (φ : K →+* K') : TwinnedExpansion (H.map φ) (D.map φ) where
  index := T.index
  index_surjective := T.index_surjective
  scale := φ T.scale
  scale_ne_zero := (map_ne_zero φ).2 T.scale_ne_zero
  phase := fun x => φ (T.phase x)
  phase_finOrder := fun x => isOfFinOrder_map φ (T.phase_finOrder x)
  entry := fun x y => by simp [Matrix.map_apply, T.entry x y]

omit [Fintype I] in
theorem TwinnedExpansion.powerSum_map {H : Matrix I I K} {D : Matrix C C K}
    (T : TwinnedExpansion H D) (φ : K →+* K') (b : I) (d : ℕ) :
    (T.map φ).powerSum b d = φ (T.powerSum b d) := by
  unfold TwinnedExpansion.powerSum
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => (map_pow φ _ _).symm

end Map

/-! ### Run witnesses, nonbipartite blocks -/

namespace NormalForm

variable {q : ℕ} {A : Fin q → Fin q → Qbar}

/-- **A run witness** of a normal form `F` of `A`, for a complex embedding `ι`:
a run of the reduction on the complex image of `A` whose purification passes
the class tests, a reduced ordinary presentation of its lift and a word, such
that the sheet at that word is a twinned expansion of the image of the
Hadamard factor of `F`, with power sums proportional degree by degree to those
of the Hadamard part of `F` with admissible multiplicities. -/
structure RunWitness (ι : Qbar →+* ℂ) (F : NormalForm A) where
  run : OrdinaryRun fun x y => ι (A x y)
  pass : M1Pass run.B
  presentation : GridPresentation run.lift.table
  ordinary : presentation.IsOrdinary
  reduced : presentation.Reduced
  word : presentation.Axis → Bool
  mult : Fin F.twins → ℕ
  admissible : F.Admissible mult
  expansion : TwinnedExpansion (F.hadamard.map ι) (presentation.ordinarySheet word)
  moments : ∀ d, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ a, expansion.powerSum a d = κ * ι (∑ k, (mult k : Qbar) * F.phase 0 a k ^ d)

/-- The Hadamard part of a normal form has the type of the sheet of a run
witness. -/
theorem RunWitness.finiteType_iff {ι : Qbar →+* ℂ} {F : NormalForm A} (W : F.RunWitness ι)
    {n : Fin F.twins → ℕ} (hn : F.Admissible n) :
    FiniteType (F.hadamardPart n) ↔ OrdinaryFRT (W.presentation.ordinarySheet W.word) := by
  rw [F.finiteType_hadamardPart_iff hn W.admissible, ← finiteType_map_iff _ ι,
    ← finiteType_iff_ordinaryFRT]
  refine finiteType_iff_of_powerSum ((F.cellExpansion 0 W.mult W.admissible.1).map ι)
    W.expansion fun d => ?_
  obtain ⟨κ, h0, hκ⟩ := W.moments d
  refine ⟨κ, h0, fun a => ?_⟩
  rw [hκ a]
  exact congrArg (κ * ·) ((TwinnedExpansion.powerSum_map _ ι a d).trans
    (congrArg ι (F.cellExpansion_powerSum 0 W.mult W.admissible.1 a d))).symm

/-- **All Hadamard parts of one block have the same type, across normal
forms.** For a zero-free symmetric block `A` and two normal forms of `A` with
run witnesses, the Hadamard parts with any admissible multiplicities have
finite type together. -/
theorem finiteType_hadamardPart_iff_of_runWitness (hq : 0 < q) (hA : ∀ x y, A x y ≠ 0)
    (symm : ∀ x y, A x y = A y x) {ι : Qbar →+* ℂ} {F F' : NormalForm A}
    (W : F.RunWitness ι) (W' : F'.RunWitness ι) {n : Fin F.twins → ℕ} {n' : Fin F'.twins → ℕ}
    (hn : F.Admissible n) (hn' : F'.Admissible n') :
    FiniteType (F.hadamardPart n) ↔ FiniteType (F'.hadamardPart n') := by
  rw [W.finiteType_iff hn, W'.finiteType_iff hn']
  exact OrdinaryRun.ordinaryFRT_sheet_iff (fun x y => (map_ne_zero ι).2 (hA x y))
    (fun x y => by rw [symm x y]) hq W.run W'.run W.pass W.presentation W'.presentation
    W.ordinary W'.ordinary W.reduced W'.reduced W.word W'.word

end NormalForm

/-! ### Run witnesses, bipartite blocks -/

namespace BipartiteNormalForm

variable {l r : ℕ} {A : Fin l → Fin r → Qbar}

/-- **A run witness** of a bipartite normal form `F` of `A`, for a complex
embedding `ι`: a run of the reduction on the complex image of `A` whose
purification passes the class tests, a reduced presentation of its lift and
words on the two shores, such that the sheet at those words is a twinned
expansion of the image of the Hadamard factor of `F`, with power sums on each
shore proportional degree by degree to those of the Hadamard part of `F` with
admissible multiplicities. -/
structure RunWitness (ι : Qbar →+* ℂ) (F : BipartiteNormalForm A) where
  run : Run fun x y => ι (A x y)
  pass : M1Pass run.B
  presentation : GridPresentation run.lift.table
  reduced : presentation.Reduced
  rowWord : presentation.Axis → Bool
  colWord : presentation.Axis → Bool
  rowMult : Fin F.rowTwins → ℕ
  colMult : Fin F.colTwins → ℕ
  rowAdmissible : F.RowAdmissible rowMult
  colAdmissible : F.ColAdmissible colMult
  expansion : TwinnedBlockExpansion (F.hadamard.map ι) (presentation.sheet rowWord colWord)
  rowMoments : ∀ d, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ a, expansion.rowPowerSum a d = κ * ι (∑ k, (rowMult k : Qbar) * F.rowPhase 0 a k ^ d)
  colMoments : ∀ d, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ a, expansion.colPowerSum a d = κ * ι (∑ k, (colMult k : Qbar) * F.colPhase 0 a k ^ d)

/-- The image of a twinned block expansion under a field embedding. -/
def _root_.SymPlGH.Paper.TwinnedBlockExpansion.map {K K' L R I J : Type} [Field K] [Field K']
    [Fintype L] [Fintype R] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {H : Matrix I J K} {B : Matrix L R K} (T : TwinnedBlockExpansion H B) (φ : K →+* K') :
    TwinnedBlockExpansion (H.map φ) (B.map φ) where
  rowIndex := T.rowIndex
  colIndex := T.colIndex
  rowIndex_surjective := T.rowIndex_surjective
  colIndex_surjective := T.colIndex_surjective
  scale := φ T.scale
  scale_ne_zero := (map_ne_zero φ).2 T.scale_ne_zero
  rowPhase := fun x => φ (T.rowPhase x)
  colPhase := fun y => φ (T.colPhase y)
  rowPhase_finOrder := fun x => isOfFinOrder_map φ (T.rowPhase_finOrder x)
  colPhase_finOrder := fun y => isOfFinOrder_map φ (T.colPhase_finOrder y)
  entry := fun x y => by simp [Matrix.map_apply, T.entry x y]

theorem _root_.SymPlGH.Paper.TwinnedBlockExpansion.rowPowerSum_map {K K' L R I J : Type} [Field K]
    [Field K'] [Fintype L] [Fintype R] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {H : Matrix I J K} {B : Matrix L R K} (T : TwinnedBlockExpansion H B) (φ : K →+* K') (i : I)
    (d : ℕ) : (T.map φ).rowPowerSum i d = φ (T.rowPowerSum i d) := by
  unfold TwinnedBlockExpansion.rowPowerSum
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => (map_pow φ _ _).symm

theorem _root_.SymPlGH.Paper.TwinnedBlockExpansion.colPowerSum_map {K K' L R I J : Type} [Field K]
    [Field K'] [Fintype L] [Fintype R] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {H : Matrix I J K} {B : Matrix L R K} (T : TwinnedBlockExpansion H B) (φ : K →+* K') (j : J)
    (d : ℕ) : (T.map φ).colPowerSum j d = φ (T.colPowerSum j d) := by
  unfold TwinnedBlockExpansion.colPowerSum
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => (map_pow φ _ _).symm

/-- The Hadamard part of a bipartite normal form has the type of the sheet of
a run witness. -/
theorem RunWitness.finiteTypeBlock_iff {ι : Qbar →+* ℂ} {F : BipartiteNormalForm A}
    (W : F.RunWitness ι) {n : Fin F.rowTwins → ℕ} {n' : Fin F.colTwins → ℕ}
    (hn : F.RowAdmissible n) (hn' : F.ColAdmissible n') :
    FiniteTypeBlock (F.hadamardPart n n') ↔
      SortedFRT (W.presentation.sheet W.rowWord W.colWord) := by
  rw [F.finiteTypeBlock_hadamardPart_iff hn hn' W.rowAdmissible W.colAdmissible,
    ← finiteTypeBlock_map_iff _ ι, ← finiteTypeBlock_iff_sortedFRT]
  refine finiteTypeBlock_iff_of_powerSum
    ((F.cellExpansion 0 0 W.rowMult W.colMult W.rowAdmissible.1 W.colAdmissible.1).map ι)
    W.expansion (fun d => ?_) (fun d => ?_)
  · obtain ⟨κ, h0, hκ⟩ := W.rowMoments d
    refine ⟨κ, h0, fun a => ?_⟩
    rw [hκ a]
    exact congrArg (κ * ·) ((TwinnedBlockExpansion.rowPowerSum_map _ ι a d).trans
      (congrArg ι (F.cellExpansion_rowPowerSum 0 0 W.rowMult W.colMult
        W.rowAdmissible.1 W.colAdmissible.1 a d))).symm
  · obtain ⟨κ, h0, hκ⟩ := W.colMoments d
    refine ⟨κ, h0, fun a => ?_⟩
    rw [hκ a]
    exact congrArg (κ * ·) ((TwinnedBlockExpansion.colPowerSum_map _ ι a d).trans
      (congrArg ι (F.cellExpansion_colPowerSum 0 0 W.rowMult W.colMult
        W.rowAdmissible.1 W.colAdmissible.1 a d))).symm

/-- **All Hadamard parts of one bipartite block have the same type, across
normal forms.** -/
theorem finiteTypeBlock_hadamardPart_iff_of_runWitness (hl : 0 < l) (hr : 0 < r)
    {ι : Qbar →+* ℂ} {F F' : BipartiteNormalForm A} (W : F.RunWitness ι) (W' : F'.RunWitness ι)
    {n : Fin F.rowTwins → ℕ} {n' : Fin F.colTwins → ℕ} {m : Fin F'.rowTwins → ℕ}
    {m' : Fin F'.colTwins → ℕ} (hn : F.RowAdmissible n) (hn' : F.ColAdmissible n')
    (hm : F'.RowAdmissible m) (hm' : F'.ColAdmissible m') :
    FiniteTypeBlock (F.hadamardPart n n') ↔ FiniteTypeBlock (F'.hadamardPart m m') := by
  rw [W.finiteTypeBlock_iff hn hn', W'.finiteTypeBlock_iff hm hm']
  exact Run.sortedFRT_sheet_iff hl hr W.run W'.run W.pass W.presentation W'.presentation
    W.reduced W'.reduced W.rowWord W.colWord W'.rowWord W'.colWord

end BipartiteNormalForm

end SymPlGH.Paper
