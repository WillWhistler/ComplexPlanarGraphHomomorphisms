module

public import SymPlGH.Decision.Even.Exist.CertBlocks
public import SymPlGH.Decision.Spaces.Pair.RangeIsometry

/-!
# Columns of remainders read on index lists

Section 42 (the letters of a certificate: names, then whole letters) and Theorem 42.2 (names, read in fixed
orthonormal charts). A remainder is given by a host word and columns read on index lists. The properties a remainder
needs (isometric columns, a native range projection, minimality and equivalences of range projections) are stated for
a word, a size and a column function as plain arguments (`IsoP`, `ProjP`, `MinP`), so that they can be moved along
equalities of words. Two kinds of columns have them:

* the coordinate columns of a whole letter (`letterCol`): a permutation of the assignments of its word, a unitary;
* the columns of an isometry onto the range of a native projection of an old word (`rangeCol`, from `isoMat`), whose
  range projection is the given projection read back (`rangeCol_proj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Even.Cert SymPlGH.Decision.Spaces.Pair
open scoped Matrix Kronecker BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable (E : EvenTableLetters D DL DR C)

/-- The matrix of columns read on index lists, on the assignments of an old word. -/
def colMat (V : Word) (d : ℕ) (v : List ℕ → ℕ → ℂ) : Matrix (OldTable.flatObj E V).X (Fin d) ℂ :=
  Matrix.of fun t j => v (WordAssign.toList V t) j.val

/-- The columns are orthonormal. -/
def IsoP (V : Word) (d : ℕ) (v : List ℕ → ℕ → ℂ) : Prop :=
  ((colMat E V d v)ᴴ * colMat E V d v : Matrix (Fin d) (Fin d) ℂ) = 1

/-- The range projection of the columns is native. -/
def ProjP (V : Word) (d : ℕ) (v : List ℕ → ℕ → ℂ) : Prop :=
  colMat E V d v * (colMat E V d v)ᴴ ∈ (OldTable.flatObj E V).Hom (OldTable.flatObj E V)

/-- The range projection of the columns is a minimal native projection. -/
def MinP (V : Word) (d : ℕ) (v : List ℕ → ℕ → ℂ) : Prop :=
  (OldTable.flatObj E V).IsMinimal (colMat E V d v * (colMat E V d v)ᴴ)

/-- The range projections of two families of columns are equivalent. -/
def EquivP (V : Word) (d : ℕ) (v : List ℕ → ℕ → ℂ) (V' : Word) (d' : ℕ) (v' : List ℕ → ℕ → ℂ) : Prop :=
  Equivalent (OldTable.flatObj E V) (OldTable.flatObj E V') (colMat E V d v * (colMat E V d v)ᴴ)
    (colMat E V' d' v' * (colMat E V' d' v')ᴴ)

/-- The range projection of the columns is equivalent to the unit. -/
def UnitP (V : Word) (d : ℕ) (v : List ℕ → ℕ → ℂ) : Prop :=
  Equivalent (OldTable.flatObj E []) (OldTable.flatObj E V) 1 (colMat E V d v * (colMat E V d v)ᴴ)

/-! ### The columns of a whole letter -/

variable (wl : ℕ → Word)

/-- **The coordinate columns of an oriented whole letter**: the column `j` is the assignment `wholeIdx a j`. -/
def letterCol (a : Letter) (l : List ℕ) (j : ℕ) : ℂ := if l = wholeIdx E.dim wl a j then 1 else 0

variable {E wl}

/-- Every valid index of the whole word of a letter is a whole index. -/
theorem exists_wholeIdx (a : Letter) {l : List ℕ} (hl : Valid E.dim (wholeWord wl a) l) :
    ∃ j < wholeDim E.dim wl a.1, wholeIdx E.dim wl a j = l := by
  obtain ⟨x, b⟩ := a
  cases b
  · have hl' : Valid E.dim (wl x) l := hl
    have hf : List.Forall₂ (fun d a => a < d) (dimsOf E.dim (wl x)) l := by
      simpa [Valid, dimsOf, List.forall₂_map_left_iff] using hl'
    refine ⟨flatOf (dimsOf E.dim (wl x)) l, flatOf_lt hf, ?_⟩
    simp only [wholeIdx, Bool.false_eq_true, ite_false]
    exact unflat_flatOf hf
  · have hl' : Valid E.dim (wl x) l.reverse := valid_reverse_of_dualWord hl
    have hf : List.Forall₂ (fun d a => a < d) (dimsOf E.dim (wl x)) l.reverse := by
      simpa [Valid, dimsOf, List.forall₂_map_left_iff] using hl'
    refine ⟨flatOf (dimsOf E.dim (wl x)) l.reverse, flatOf_lt hf, ?_⟩
    simp only [wholeIdx, ite_true]
    rw [unflat_flatOf hf, List.reverse_reverse]

/-- **The coordinate columns of a whole letter are orthonormal.** -/
theorem letterCol_iso (a : Letter) :
    IsoP E (wholeWord wl a) (wholeDim E.dim wl a.1) (letterCol E wl a) := by
  unfold IsoP
  ext j j'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, colMat, Matrix.of_apply, letterCol, Matrix.one_apply]
  obtain ⟨t₀, ht₀⟩ := exists_wordAssign_of_valid (valid_wholeIdx (dimE := E.dim) (wl := wl) a j.isLt)
  rw [Fintype.sum_eq_single (α := (OldTable.flatObj E (wholeWord wl a)).X) t₀ (fun t ht => by
    rw [ite_eq_right (fun e => ht (WordAssign.toList_injective _ (e.trans ht₀.symm))), star_zero, zero_mul])]
  rw [ht₀, ite_eq_left rfl, star_one, one_mul]
  by_cases h : j = j'
  · rw [ite_eq_left (by rw [h]), ite_eq_left h]
  · rw [ite_eq_right (fun e => h (Fin.ext (wholeIdx_inj a j.isLt j'.isLt e))), ite_eq_right h]

/-- **The coordinate columns of a whole letter span all assignments.** -/
theorem letterCol_proj_eq (a : Letter) :
    colMat E (wholeWord wl a) (wholeDim E.dim wl a.1) (letterCol E wl a) *
      (colMat E (wholeWord wl a) (wholeDim E.dim wl a.1) (letterCol E wl a))ᴴ = 1 := by
  ext t t'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, colMat, Matrix.of_apply, letterCol, Matrix.one_apply]
  obtain ⟨j₀, hj₀, hj⟩ := exists_wholeIdx a (WordAssign.valid_toList (wholeWord wl a) t)
  rw [Fintype.sum_eq_single ⟨j₀, hj₀⟩ (fun j hj' => by
    rw [ite_eq_right (fun e => hj' (Fin.ext (wholeIdx_inj a j.isLt hj₀ (e.symm.trans hj.symm)))), zero_mul])]
  rw [ite_eq_left hj.symm, one_mul]
  by_cases h : t = t'
  · rw [ite_eq_left (by rw [← h]; exact hj.symm), star_one, ite_eq_left h]
  · rw [ite_eq_right (fun e => h (WordAssign.toList_injective _ (e.trans hj)).symm), star_zero,
      ite_eq_right h]

/-- The letter column of `a` is a projection onto its image in the whole word. -/
theorem letterCol_projP (a : Letter) :
    ProjP E (wholeWord wl a) (wholeDim E.dim wl a.1) (letterCol E wl a) := by
  unfold ProjP
  rw [letterCol_proj_eq]
  exact one_mem _

/-! ### The empty remainder -/

/-- The empty column is an isometry. -/
theorem zeroCol_iso (V : Word) : IsoP E V 0 (fun _ _ => 0) := by
  unfold IsoP
  ext j
  exact j.elim0

/-- The empty column is a projection onto its image. -/
theorem zeroCol_projP (V : Word) : ProjP E V 0 (fun _ _ => 0) := by
  unfold ProjP
  have h : colMat E V 0 (fun _ _ => 0) * (colMat E V 0 (fun _ _ => 0))ᴴ = 0 := by
    ext t t'
    simp [Matrix.mul_apply]
  rw [h]
  exact Submodule.zero_mem _

/-! ### The columns onto the range of a native projection -/

open Classical in
/-- **The columns of an isometry onto the range of a projection of an old word**, read on index lists. -/
def rangeCol (V : Word) (p : Matrix (WordAssign E.dim V) (WordAssign E.dim V) ℂ) (l : List ℕ) (j : ℕ) : ℂ :=
  if h : Valid E.dim V l ∧ j < isoRank p then isoMat p ((WordAssign.equivValid V).symm ⟨l, h.1⟩) ⟨j, h.2⟩ else 0

/-- The column matrix of the range column of a projection is its isometry. -/
theorem colMat_rangeCol (V : Word) (p : Matrix (WordAssign E.dim V) (WordAssign E.dim V) ℂ) :
    colMat E V (isoRank p) (rangeCol V p) = isoMat p := by
  ext t j
  simp only [colMat, Matrix.of_apply, rangeCol]
  rw [dite_eq_left ⟨WordAssign.valid_toList V t, j.isLt⟩]
  congr 1
  apply (WordAssign.equivValid V).injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- The range columns of a self-adjoint idempotent are an isometry of its rank. -/
theorem rangeCol_iso {V : Word} {p : Matrix (WordAssign E.dim V) (WordAssign E.dim V) ℂ} (hp : pᴴ = p)
    (hp2 : p * p = p) : IsoP E V (isoRank p) (rangeCol V p) := by
  unfold IsoP
  rw [colMat_rangeCol]
  exact (isoMat_spec hp hp2).1

/-- The range columns of a self-adjoint idempotent `p` satisfy `J Jᴴ = p`. -/
theorem rangeCol_proj {V : Word} {p : Matrix (WordAssign E.dim V) (WordAssign E.dim V) ℂ} (hp : pᴴ = p)
    (hp2 : p * p = p) : colMat E V (isoRank p) (rangeCol V p) * (colMat E V (isoRank p) (rangeCol V p))ᴴ = p := by
  rw [colMat_rangeCol]
  exact (isoMat_spec hp hp2).2

end SymPlGH.Decision.Even.Exist
