module

public import SymPlGH.Evaluation.Odd.Record.MirrorDatum
public import SymPlGH.Evaluation.Odd.Record.Cap.CapDoubled
public import SymPlGH.Evaluation.Odd.Record.RootScalarAt
public import SymPlGH.Evaluation.Odd.Record.RootTermTwisted

@[expose] public section

attribute [local simp] Function.swap

/-!
# The doubled tests of a node gadget

Section 14 (the trace kernel `G` is the value of one closed record built from occurrences
of the node and its mirror, so every pair of readings in the formula gives a value of the same closed record),
Lemma 13.28 (reflection takes the adjoint).

For a state `e` of the datum (an expression from the empty word), its loop `e ; e†` is a closed expression of the
datum with mirrors (`doubledLoop`), the mirror being the adjoint expression of `mirrorAdjoints`; three loops in a
row give the doubled test `doubledExpr`, whose record is read at the root `σ(h) = m^* h` and the character `ζ`. Its
block record is zero or a member of the scaled family of `R` (`doubled_mem`): the family of the datum with mirrors
lies in that of `R`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open scoped BigOperators Kronecker ComplexOrder

variable {L : ExactFieldPresentation} (R : RecordDatum L)

namespace RecordDatum

/-- **The loop of a state with its mirror**: `e ; e†` in the datum with mirrors. -/
def doubledLoop (laws : R.Laws) {w : List (Fin R.letters)} (e : Expr R.signature [] w) : Expr R.withMirrors.signature [] [] :=
  Expr.comp (R.toMirrors e) (RecordDatum.adjExpr (R.mirrorAdjoints laws) (R.toMirrors e) (R.mirrorAdjoints_good laws _))

/-- **The doubled test of a state** (Lemma 12.7): three loops of the state with its mirror. -/
def doubledExpr (laws : R.Laws) {w : List (Fin R.letters)} (e : Expr R.signature [] w) : Expr R.withMirrors.signature [] [] :=
  Expr.comp (Expr.comp (R.doubledLoop laws e) (R.doubledLoop laws e)) (R.doubledLoop laws e)

end RecordDatum

section Family

variable (laws : R.Laws) {q d : ℕ} (CL : RecordCodeLegs R laws q) (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

end Family

namespace RecordDatum

section Value

variable (laws : R.Laws) {w : List (Fin R.letters)} (e : Expr R.signature [] w)

/-- The values at the unit of an expression of `R` and of its expression in the datum with mirrors agree. -/
theorem termX_toMirrors {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    R.withMirrors.termX (R.withMirrors_laws laws) (R.toMirrors e) (R.labelsToMirrors e ℓ) = R.termX laws e ℓ :=
  congrArg (atUnit (R.regAlgebra laws)) (Expr.term_mapSig (R.regAlgebra laws) R.letterDim (R.refPassage laws)
    R.resolution R.wordReader R.embedIdx R.input_embedIdx R.output_embedIdx R.signatureMat R.withMirrors.signatureMat
    R.signatureMat_embedIdx e ℓ)

/-- The inner labels of a loop: those of the mirror of the state. -/
abbrev loopInner : Type :=
  RecordDatum.adjInner (R.mirrorAdjoints laws) (R.toMirrors e) (R.mirrorAdjoints_good laws _)

/-- The inner loop indices are finite. -/
instance loopInner_fintype : Fintype (R.loopInner laws e) :=
  RecordDatum.adjInnerFintype (R.mirrorAdjoints laws) (R.toMirrors e) (R.mirrorAdjoints_good laws _)

/-- The labels of a loop at labels of the state and inner labels of its mirror, of top label `1`. -/
def loopLabels (ℓ : Expr.Labels R.Perms R.readerCount e) (x : R.loopInner laws e) :
    Expr.Labels R.withMirrors.Perms R.withMirrors.readerCount (R.doubledLoop laws e) :=
  ((1 : R.withMirrors.Perms), R.labelsToMirrors e ℓ,
    RecordDatum.adjLabels (R.mirrorAdjoints laws) (R.toMirrors e) (R.mirrorAdjoints_good laws _)
      (R.labelsToMirrors e ℓ) x)

/-- **The labels of the doubled test** at the labels `μ` of the outer copies, `λ` of the middle copy, and the inner
labels of the three mirrors. -/
def doubledLabels (μ lam : Expr.Labels R.Perms R.readerCount e)
    (x : R.loopInner laws e × R.loopInner laws e × R.loopInner laws e) :
    Expr.Labels R.withMirrors.Perms R.withMirrors.readerCount (R.doubledExpr laws e) :=
  ((1 : R.withMirrors.Perms), ((1 : R.withMirrors.Perms), R.loopLabels laws e μ x.1, R.loopLabels laws e lam x.2.1),
    R.loopLabels laws e μ x.2.2)

/-- The positive operator `M_ℓ = X_ℓ† X_ℓ` of a state at labels `ℓ` (Lemma 12.7). -/
abbrev gramOf (ℓ : Expr.Labels R.Perms R.readerCount e) :
    Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K :=
  R.adj (R.termX laws e ℓ) * R.termX laws e ℓ

/-! ## The kernel of two readings of a state -/

/-- The inner labels of the mirror of a state of the datum with mirrors. -/
abbrev innerM {w' : List (Fin R.withMirrors.letters)} (Q : Expr R.withMirrors.signature [] w') : Type :=
  RecordDatum.adjInner (R.mirrorAdjoints laws) Q (R.mirrorAdjoints_good laws _)

/-- The inner indices with mirrors are finite. -/
instance innerM_fintype {w' : List (Fin R.withMirrors.letters)} (Q : Expr R.withMirrors.signature [] w') :
    Fintype (R.innerM laws Q) :=
  RecordDatum.adjInnerFintype (R.mirrorAdjoints laws) Q (R.mirrorAdjoints_good laws _)

/-! ## Positivity of the kernel -/

include laws in
/-- The trace of `Z† Z` is nonnegative under the complex embedding. -/
theorem emb_trace_adj_mul_self_nonneg {m n : Type} [Fintype m] [Fintype n] (Z : Matrix m n L.K) :
    0 ≤ L.complexEmbedding (R.adj Z * Z).trace := by
  have h : L.complexEmbedding (R.adj Z * Z).trace = ((Z.map L.complexEmbedding)ᴴ * Z.map L.complexEmbedding).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, map_mul, RecordDatum.adj, Matrix.map_apply,
      Matrix.transpose_apply, laws.conj_embedding, Matrix.conjTranspose_apply, RCLike.star_def]
  rw [h]
  exact SymPlGH.Evaluation.Odd.Overlap.trace_conjTranspose_mul_self_nonneg' _

include laws in
/-- The trace of `Z† Z` vanishes under the complex embedding only at `Z = 0`. -/
theorem emb_trace_adj_mul_self_ne_zero {m n : Type} [Fintype m] [Fintype n] {Z : Matrix m n L.K} (hZ : Z ≠ 0) :
    L.complexEmbedding (R.adj Z * Z).trace ≠ 0 := by
  have h : L.complexEmbedding (R.adj Z * Z).trace = ((Z.map L.complexEmbedding)ᴴ * Z.map L.complexEmbedding).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, map_mul, RecordDatum.adj, Matrix.map_apply,
      Matrix.transpose_apply, laws.conj_embedding, Matrix.conjTranspose_apply, RCLike.star_def]
  rw [h]
  intro h0
  apply hZ
  have hz := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0
  ext i j
  have := congrFun (congrFun hz i) j
  simp only [Matrix.map_apply, Matrix.zero_apply] at this
  exact (map_eq_zero _).mp this

/-! ## The kernel detects equal Gram operators -/

include laws in
/-- The complex embedding commutes with adjoints. -/
theorem map_adj_embedding {m n : Type} (Z : Matrix m n L.K) :
    (R.adj Z).map L.complexEmbedding = (Z.map L.complexEmbedding)ᴴ := by
  ext i j
  simp [RecordDatum.adj, Matrix.conjTranspose_apply, laws.conj_embedding, RCLike.star_def]

/-- The complex embedding of a trace is the trace of the embedding. -/
theorem embedding_trace {m : Type} [Fintype m] (M : Matrix m m L.K) :
    L.complexEmbedding M.trace = (M.map L.complexEmbedding).trace := by
  simp [Matrix.trace, map_sum]

/-- **The Gram operator of a row at the root**, `(X_ℓ L_h)(X_ℓ L_h)†` read in `ℂ` (Lemmas 12.8 and 12.9). -/
def gramC (P : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount P) :
    Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) ℂ :=
  ((R.termX laws P ℓ * R.rootMat).map L.complexEmbedding) * ((R.termX laws P ℓ * R.rootMat).map L.complexEmbedding)ᴴ

end Value

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
