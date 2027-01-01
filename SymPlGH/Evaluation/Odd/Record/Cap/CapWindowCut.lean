module

public import SymPlGH.Evaluation.Odd.Record.LetterCentralAtoms
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestSameBridge
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowPhysical
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowReached
public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjointTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The window test at a central atom below the root

Lemmas 15.16 and 15.17 (central cuts; at a minimal available projection `h` the squared norms of actual
maps are one scalar at every simple block of `R` under `h`), Lemma 15.23 (the window operator
`M_z = s_z s_z^*` of the columns of `L_z`; the kernel of two passed states is the trace of the product of their window
operators), Lemmas 15.23 and 15.24.

Before a cap layer `(1_l ⊗ κ) ⊗ 1_r` with prefixes `A`, `A'` from the unit, put, at a cut `x`,
`Y_x = Ccap · sandwich_{l^v r^v}(A L_x)` (`kernYAt`) and `W_x = (1_l ⊗ Y_x^*) ⊗ 1_r · A'` (`kernWAt`; `kernW` at the
root `h`). The three steps are:

* (the trace at a cut) for a self-adjoint idempotent `x`, `Tr(Y_x Y_x^* Y'_x Y'^*_x) = Σ_s |W_x L_x e_s|^2`
  (`trace_kernYAt_eq_sum_normSqL`): the reduced operators of the passed states of the first prefix summed over the
  columns of `L_x` are `Y_x Y_x^*`, and its trace against the second is the squared norm of `W_x` there;
* (the slide) for a central idempotent `c` passing the letters of a set closed under duals that contains the letters
  of the layer, and the cut `e = h c` below the root, `W_e L_c = W_h L_c` (`kernWAt_mul_cutMat`): `L_c` slides through
  the prefixes (twisted by `1`), through the outer words and their duals (the passages commute with `L_c`) and through
  the caps (which act as the identity on the reference), so `L_c Y_x = Ccap · sandwich(A L_{cx})` for `x = e, h`, and
  `c e = c h`;
* (the root Gram) `W_h^* W_h = L_z` with `z` central and `z h = ζ(z) h` (the scalar assertion at the root), so
  `z e = ζ(z) e` and `Σ_s |W_h L_e e_s|^2 = ζ(z) Tr L_e` while `Σ_s |W_h L_h e_s|^2 = ζ(z) Tr L_h`.

Together: `Tr L_h · Tr(Win_e(A) Win_e(A')) = Tr L_e · Tr(Win_h(A) Win_h(A'))` (`trace_kernYAt_cut_eq`, at the nodes of a
spine `trace_spineWin_cut_eq`), so the kernel of the local cap order at the root does not vanish exactly when the trace
of the window operators at `e` does not (`sum_spineK0_ne_zero_iff_cut`). The same Gram calculation for a prefix gives
`Tr L_h · Σ_s |W L_c e_s|^2 = Tr L_c · Σ_s |W L_h e_s|^2` (`sum_normSqL_cutStart_rootTerm`), so a column of `L_h`
survives exactly when a column of `L_c` does (`exists_spineNZ_cutStart_iff`); over atoms summing to a cut `z` the
columns of `L_z` decompose (`exists_cutStart_spineNZ_iff_atoms`).

Let `c` be an atom of an algebra of central elements passing every letter of a set `ls` (`RecordDatum.LetterAlgebra`,
`LetterAlgebra.IsAtom`; for all of them `RecordDatum.IsLetterAtomOn`). A term from the unit of top label `g` in the
slot group of the algebra, whose output word has letters in `ls` and whose slot automorphism moves `c`, vanishes at
`c` (`twisted_mul_cutMat_eq_zero`, `termX_mul_cutMat_eq_zero`): the twist gives
`T L_c = (L_{α_g c} ⊗ 1) T`, right linearity and the passing of `c` through the output word give `T L_c = (L_c ⊗ 1) T`,
and `c α_g(c) = 0` for distinct atoms. Hence its window operators at `c` vanish (`spineWin_eq_zero_of_slot`), no column
of `L_c` survives (`not_exists_spineNZ_cutStart_of_slot`), and the reading of `v^* u` for two such terms of the same top
label is zero (`reading_crossValue_eq_zero`, `reading_crossValue_eq_zero_of_gateOn`; at the set of all the letters
`reading_crossValue_eq_zero_of_gate`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {ls : Set (Fin R.letters)}

/-! ### The cut on the unit word -/

omit laws in
/-- `L_z` on the unit word as the left multiplication on the reference. -/
theorem cutMat_eq_kron (z : R.Reg → L.K) :
    R.cutMat z = R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K) := by
  ext ⟨p, ⟨⟩⟩ ⟨q, ⟨⟩⟩
  simp [cutMat, Matrix.kroneckerMap_apply]

include laws in
/-- The cut matrices are multiplicative: `cutMat x · cutMat y = cutMat (x y)`. -/
theorem cutMat_mul (x y : R.Reg → L.K) : R.cutMat x * R.cutMat y = R.cutMat (R.prod x y) := by
  rw [cutMat_eq_kron, cutMat_eq_kron, cutMat_eq_kron, ← Matrix.mul_kronecker_mul, leftMul_mul_leftMul laws,
    Matrix.one_mul]

omit laws in
/-- The cut matrix is homogeneous. -/
theorem cutMat_smul (a : L.K) (z : R.Reg → L.K) : R.cutMat (a • z) = a • R.cutMat z := by
  rw [cutMat_eq_kron, cutMat_eq_kron, leftMul_smul, Matrix.smul_kronecker]

omit laws in
/-- The cut start vector at `s` is the column of the cut matrix at `s`. -/
theorem cutStart_eq_col (z : R.Reg → L.K) (s : R.Reg) : R.cutStart z s = fun p => R.cutMat z p (s, ()) := rfl

omit laws in
/-- The cut start vector at `s` is the cut matrix applied to the basis vector at `s`. -/
theorem cutStart_eq_mulVec (z : R.Reg → L.K) (s : R.Reg) :
    R.cutStart z s = R.cutMat z *ᵥ Pi.single (s, ()) 1 := by
  funext q
  simp [cutStart, cutMat, Matrix.mulVec, dotProduct, Pi.single_apply]

omit laws in
/-- A map from the unit vanishes after `L_z` exactly when it vanishes on every column of `L_z`. -/
theorem mul_cutMat_eq_zero_iff {V : Type} (T : Matrix V (R.Reg × WordIdx R.letterDim []) L.K) (z : R.Reg → L.K) :
    T * R.cutMat z = 0 ↔ ∀ s, T *ᵥ R.cutStart z s = 0 := by
  constructor
  · intro h s
    rw [cutStart_eq_mulVec, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  · intro h
    ext p ⟨s, ⟨⟩⟩
    have := congrFun (h s) p
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, cutStart_eq_col] using this

omit laws in
/-- **The sum over the columns of `L_z` of the squared norms is the trace of a Gram operator.** -/
theorem sum_normSqL_cutStart {V : Type} [Fintype V] (T : Matrix V (R.Reg × WordIdx R.letterDim []) L.K)
    (z : R.Reg → L.K) :
    ∑ s, R.normSqL (T *ᵥ R.cutStart z s) = (R.adj (T * R.cutMat z) * (T * R.cutMat z)).trace := by
  simp only [normSqL, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, RecordDatum.adj, Matrix.map_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.mulVec, dotProduct, cutStart, cutMat, Matrix.of_apply, Fintype.sum_prod_type,
    Fintype.sum_unique]
  ring

include laws in
/-- `Tr((X L_z)^* (X L_z)) = Tr(X^* X L_z)` for a self-adjoint idempotent `z`. -/
theorem trace_gram_cutMat {z : R.Reg → L.K} (hzs : R.star z = z) (hzz : R.prod z z = z) {V : Type} [Fintype V]
    (X : Matrix V (R.Reg × WordIdx R.letterDim []) L.K) :
    (R.adj (X * R.cutMat z) * (X * R.cutMat z)).trace = (R.adj X * X * R.cutMat z).trace := by
  rw [R.adj_mul, adj_cutMat laws hzs, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc, cutMat_mul_cutMat laws hzz, ← Matrix.mul_assoc]

include laws in
/-- **The trace of `L_z` does not vanish** for a nonzero self-adjoint idempotent `z`: it is `Tr(L_z^* L_z)`. -/
theorem trace_cutMat_ne_zero {z : R.Reg → L.K} (hzs : R.star z = z) (hzz : R.prod z z = z) (hz0 : z ≠ 0) :
    (R.cutMat z).trace ≠ 0 := by
  intro h
  apply hz0
  have h1 : Matrix.trace (R.adj (R.cutMat z) * R.cutMat z) = 0 := by
    rw [adj_cutMat laws hzs, cutMat_mul_cutMat laws hzz, h]
  have h2 := eq_zero_of_trace_adj_mul_self laws _ h1
  apply leftMul_injective laws
  rw [leftMul_zero]
  ext i b
  have := congrFun (congrFun h2 (i, ())) (b, ())
  simpa [cutMat] using this

include laws in
/-- The root is nonzero. -/
theorem root_ne_zero : R.root ≠ 0 := by
  intro h
  have := laws.reading_root
  rw [h] at this
  simp at this

include laws in
/-- The root matrix has nonzero trace when the root is self-adjoint. -/
theorem trace_rootMat_ne_zero (hself : R.star R.root = R.root) : R.rootMat.trace ≠ 0 := by
  rw [rootMat_eq_cutMat]
  exact trace_cutMat_ne_zero laws hself laws.root_idem (root_ne_zero laws)

include laws in
/-- **A map from the unit survives on some column of `L_z` exactly when its squared norms there do not sum to zero.** -/
theorem exists_mulVec_cutStart_ne_zero_iff {z : R.Reg → L.K} {V : Type} [Fintype V]
    (T : Matrix V (R.Reg × WordIdx R.letterDim []) L.K) :
    (∃ s, T *ᵥ R.cutStart z s ≠ 0) ↔ ∑ s, R.normSqL (T *ᵥ R.cutStart z s) ≠ 0 := by
  rw [sum_normSqL_cutStart]
  constructor
  · rintro ⟨s, hs⟩ h0
    apply hs
    exact (mul_cutMat_eq_zero_iff T z).1 (eq_zero_of_trace_adj_mul_self laws _ h0) s
  · intro h
    by_contra hall
    push Not at hall
    apply h
    rw [(mul_cutMat_eq_zero_iff T z).2 hall, Matrix.mul_zero, Matrix.trace_zero]

/-! ### Passing a central element through the outer words and the caps -/

/-- **A left multiplication intertwined by the passage of `l`, placed between the identities of `l` and `r`**, is the
left multiplication on the whole word. -/
theorem between_leftMul_kron {z : R.Reg → L.K} {l : List (Fin R.letters)}
    (hP : R.SlotComm (wordPassage (R.refPassage laws) l) (R.leftMul z)) (r u : List (Fin R.letters)) :
    R.between laws l r (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) =
      R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim ((l ++ u) ++ r)) (WordIdx R.letterDim ((l ++ u) ++ r)) L.K) := by
  unfold between
  rw [loopMap_kronOne _ _ hP, kronOne_submatrix, extendRight_kronOne, kronOne_submatrix]

/-- **A left multiplication intertwined by the passage of `l`, placed between the identities of `l` and `r`** in the
sandwich, is the left multiplication on the whole word. -/
theorem sandwich_leftMul_kron {z : R.Reg → L.K} (l r u : List (Fin R.letters))
    (hP : R.SlotComm (wordPassage (R.refPassage laws) l) (R.leftMul z)) :
    R.sandwich laws l r (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) =
      R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim (l ++ (u ++ r))) (WordIdx R.letterDim (l ++ (u ++ r))) L.K) := by
  unfold sandwich
  rw [extendRight_kronOne, kronOne_submatrix, loopMap_kronOne _ _ hP, kronOne_submatrix]

omit laws in
/-- **The caps around a cap layer act as the identity on the reference**, so they commute with the left
multiplications. -/
theorem capsAround_mul_kron (l u r : List (Fin R.letters)) (M : Matrix R.Reg R.Reg L.K) :
    R.capsAround l u r * (M ⊗ₖ (1 : Matrix (WordIdx R.letterDim (R.revDual l ++ (((l ++ u) ++ r) ++ R.revDual r)))
      (WordIdx R.letterDim (R.revDual l ++ (((l ++ u) ++ r) ++ R.revDual r))) L.K)) =
      (M ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) * R.capsAround l u r := by
  set C : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim (R.revDual l ++ (((l ++ u) ++ r) ++ R.revDual r)))
      L.K := Matrix.of fun y q =>
    R.capMat l (R.bentEquiv l u r q).1 (R.bentEquiv l u r q).2.1.1.1 *
      (if (R.bentEquiv l u r q).2.1.1.2 = y then 1 else 0) *
      R.conj (R.cupMat r (R.bentEquiv l u r q).2.1.2 (R.bentEquiv l u r q).2.2) with hC
  have hk : R.capsAround l u r = (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ C := by
    ext ⟨p, y⟩ ⟨q, y'⟩
    simp only [capsAround, hC, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [hk, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
    Matrix.one_mul]

include laws in
/-- **A map twisted by `1` commutes with the cuts** on the unit word. -/
theorem twisted_one_mul_cutMat {w : List (Fin R.letters)}
    {A : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K} (hA : R.Twisted laws 1 A)
    (z : R.Reg → L.K) :
    A * R.cutMat z = (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) * A := by
  have h := hA z
  rw [laws.slotAction_one, Matrix.one_mulVec, leftMulR_eq] at h
  rw [cutMat_eq_kron]
  exact h

/-! ### The trace at a cut -/

/-- **The root term of the kernel at a cap layer, at a cut**: `W_x = (1_l ⊗ Y_x^*) ⊗ 1_r · A'`, `Y_x = kernYAt x`. -/
def kernWAt (x : R.Reg → L.K) (l u r : List (Fin R.letters))
    (A A' : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim ((l ++ (R.revDual l ++ ([] ++ R.revDual r))) ++ r))
      (R.Reg × WordIdx R.letterDim []) L.K :=
  R.between laws l r (R.adj (R.kernYAt laws x l u r A)) * A'

/-- The kernel map `W` at the root is the kernel map `W`. -/
theorem kernWAt_root (l u r : List (Fin R.letters))
    (A A' : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K) :
    R.kernWAt laws R.root l u r A A' = R.kernW laws l u r A A' := rfl

include laws in
/-- **`X L_x X^*` is the sum over the columns of `L_x` of the squares of `X` applied to them**, for a self-adjoint
idempotent `x`. -/
theorem mul_cutMat_mul_adj_apply {x : R.Reg → L.K} (hxs : R.star x = x) (hxx : R.prod x x = x) {V : Type}
    [Fintype V] (X : Matrix V (R.Reg × WordIdx R.letterDim []) L.K) (p p' : V) :
    (X * R.cutMat x * R.adj X) p p' = ∑ s, (X *ᵥ R.cutStart x s) p * R.conj ((X *ᵥ R.cutStart x s) p') := by
  have h : X * R.cutMat x * R.adj X = (X * R.cutMat x) * R.adj (X * R.cutMat x) := by
    rw [R.adj_mul, adj_cutMat laws hxs, ← Matrix.mul_assoc, Matrix.mul_assoc X (R.cutMat x) (R.cutMat x),
      cutMat_mul_cutMat laws hxx]
  rw [h, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_unique]
  simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    cutStart_eq_col]

/-- **The reduced operators of a cap layer summed over the columns of `L_x`** (Lemma 15.23): for a map `X` from
the unit into the words of the layer and a self-adjoint idempotent `x`,
`Σ_s M(X L_x e_s) = Ccap · sandwich_{l^v r^v}(X L_x X^*) · Ccap^*`, read in `ℂ`. -/
theorem sum_reducedOperator_passedState_cut (hs : R.Snake) (hb : R.StandardBends) {x : R.Reg → L.K}
    (hxs : R.star x = x) (hxx : R.prod x x = x) (l u r : List (Fin R.letters))
    (X : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K)
    (b b' : R.Reg × WordIdx R.letterDim u) :
    ∑ s, reducedOperator (R.passedState laws l u r (X *ᵥ R.cutStart x s)) b b' =
      L.complexEmbedding ((R.capsAround l u r * R.sandwich laws (R.revDual l) (R.revDual r)
        (X * R.cutMat x * R.adj X) * R.adj (R.capsAround l u r)) b b') := by
  obtain ⟨g, y⟩ := b
  obtain ⟨g', y'⟩ := b'
  rw [capsAround_sandwich_apply laws hs hb l u r]
  simp only [mul_cutMat_mul_adj_apply laws hxs hxx]
  rw [← sum_passed_mul_conj R.conj (wordPassage (R.refPassage laws) l).c
    (fun s h t y₀ c => (X *ᵥ R.cutStart x s) (h, (R.layerWordEquiv l u r).symm ((t, y₀), c))) g g' y y']
  simp only [reducedOperator, Matrix.of_apply, passedState_apply laws, map_sum, map_mul, laws.conj_embedding,
    starRingEnd_apply, star_sum, star_mul']

/-- **The trace of the two window operators at a cut** (Lemma 15.23): for a self-adjoint idempotent `x`,
`Tr(Y_x Y_x^* Y'_x Y'^*_x) = Σ_s |W_x L_x e_s|^2`. The reduced operators of the passed states of `A'` summed over the
columns of `L_x` are `Y'_x Y'^*_x`, and the expectation of `(1_l ⊗ Y_x Y_x^*) ⊗ 1_r` in a passed state is its trace
against the reduced operator (`inner_between`). -/
theorem trace_kernYAt_eq_sum_normSqL (hs : R.Snake) (hb : R.StandardBends) {x : R.Reg → L.K}
    (hxs : R.star x = x) (hxx : R.prod x x = x) (l u r : List (Fin R.letters))
    (A A' : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K) :
    Matrix.trace (R.kernYAt laws x l u r A * R.adj (R.kernYAt laws x l u r A) *
        (R.kernYAt laws x l u r A' * R.adj (R.kernYAt laws x l u r A'))) =
      ∑ s, R.normSqL (R.kernWAt laws x l u r A A' *ᵥ R.cutStart x s) := by
  classical
  apply L.complexEmbedding.injective
  have h1 : ∀ s, L.complexEmbedding (R.normSqL (R.kernWAt laws x l u r A A' *ᵥ R.cutStart x s)) =
      ∑ b, ∑ b', L.complexEmbedding ((R.kernYAt laws x l u r A * R.adj (R.kernYAt laws x l u r A)) b b') *
        reducedOperator (R.passedState laws l u r (A' *ᵥ R.cutStart x s)) b' b := by
    intro s
    rw [← inner_between l u r _ (A' *ᵥ R.cutStart x s)]
    congr 1
    rw [kernWAt, ← Matrix.mulVec_mulVec, ← adj_between, ← sum_conj_mul_adj_mulVec laws, adj_between, between_mul]
  have h2 : ∀ b b', ∑ s, reducedOperator (R.passedState laws l u r (A' *ᵥ R.cutStart x s)) b' b =
      L.complexEmbedding ((R.kernYAt laws x l u r A' * R.adj (R.kernYAt laws x l u r A')) b' b) := by
    intro b b'
    rw [sum_reducedOperator_passedState_cut laws hs hb hxs hxx, kernYAt_mul_adj laws hxs hxx]
  calc L.complexEmbedding (Matrix.trace (R.kernYAt laws x l u r A * R.adj (R.kernYAt laws x l u r A) *
          (R.kernYAt laws x l u r A' * R.adj (R.kernYAt laws x l u r A'))))
        = ∑ b, ∑ b', L.complexEmbedding ((R.kernYAt laws x l u r A * R.adj (R.kernYAt laws x l u r A)) b b') *
            L.complexEmbedding ((R.kernYAt laws x l u r A' * R.adj (R.kernYAt laws x l u r A')) b' b) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := R.kernYAt laws x l u r A *
            R.adj (R.kernYAt laws x l u r A)), map_sum, map_mul]
      _ = ∑ b, ∑ b', ∑ s, L.complexEmbedding ((R.kernYAt laws x l u r A * R.adj (R.kernYAt laws x l u r A)) b b') *
            reducedOperator (R.passedState laws l u r (A' *ᵥ R.cutStart x s)) b' b := by
          simp only [← h2, Finset.mul_sum]
      _ = ∑ s, ∑ b, ∑ b', L.complexEmbedding ((R.kernYAt laws x l u r A * R.adj (R.kernYAt laws x l u r A)) b b') *
            reducedOperator (R.passedState laws l u r (A' *ᵥ R.cutStart x s)) b' b := by
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = L.complexEmbedding (∑ s, R.normSqL (R.kernWAt laws x l u r A A' *ᵥ R.cutStart x s)) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun s _ => (h1 s).symm

/-! ### The slide of a central element passing the letters of a layer -/

/-- **`W_e L_c = W_h L_c` at `e = h c`** (Lemma 15.16, central cuts): for a central idempotent `c`
passing the letters of
a set closed under duals that contains the letters of the layer, and prefixes twisted by `1`. The cut `L_c` slides
through `A'` and through the outer words onto the window, `W_x L_c = (1_l ⊗ (L_c Y_x)^*) ⊗ 1_r · A'`, and from the
window through the caps, the duals of the outer words and `A` onto the cut of the bent prefix,
`L_c Y_x = Ccap · sandwich(A L_{c x})`; and `c (h c) = c h`. -/
theorem kernWAt_mul_cutMat {c : R.Reg → L.K} (hc : R.LetterCentralOn laws ls c) (hcc : R.prod c c = c)
    (l u r : List (Fin R.letters)) (hw : ∀ b ∈ (l ++ u) ++ r, b ∈ ls) (hls : ∀ b ∈ ls, R.dual b ∈ ls)
    {A A' : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K}
    (hA : R.Twisted laws 1 A) (hA' : R.Twisted laws 1 A') :
    R.kernWAt laws (R.prod R.root c) l u r A A' * R.cutMat c = R.kernW laws l u r A A' * R.cutMat c := by
  have hcs : R.star c = c := star_eq_of_centralIdem laws hc.1 hcc
  have hwl : ∀ b ∈ l, b ∈ ls := fun b hb => hw b (List.mem_append_left _ (List.mem_append_left _ hb))
  have hwd : ∀ b ∈ R.revDual l, b ∈ ls := by
    intro b hb
    simp only [revDual, List.mem_reverse, List.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact hls a (hwl a ha)
  have hY : ∀ x, (R.leftMul c ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
      R.kernYAt laws x l u r A =
        R.capsAround l u r * R.sandwich laws (R.revDual l) (R.revDual r) (A * R.cutMat (R.prod c x)) := by
    intro x
    unfold kernYAt
    calc (R.leftMul c ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
          (R.capsAround l u r * R.sandwich laws (R.revDual l) (R.revDual r) (A * R.cutMat x))
          = R.capsAround l u r * ((R.leftMul c ⊗ₖ (1 : Matrix
              (WordIdx R.letterDim (R.revDual l ++ (((l ++ u) ++ r) ++ R.revDual r)))
              (WordIdx R.letterDim (R.revDual l ++ (((l ++ u) ++ r) ++ R.revDual r))) L.K)) *
              R.sandwich laws (R.revDual l) (R.revDual r) (A * R.cutMat x)) := by
            rw [← Matrix.mul_assoc, ← capsAround_mul_kron, Matrix.mul_assoc]
        _ = R.capsAround l u r * (R.sandwich laws (R.revDual l) (R.revDual r)
              (R.leftMul c ⊗ₖ (1 : Matrix (WordIdx R.letterDim ((l ++ u) ++ r))
                (WordIdx R.letterDim ((l ++ u) ++ r)) L.K)) *
              R.sandwich laws (R.revDual l) (R.revDual r) (A * R.cutMat x)) := by
            rw [sandwich_leftMul_kron laws (R.revDual l) (R.revDual r) ((l ++ u) ++ r)
              (slotComm_word_of_letterCentral hc _ hwd)]
        _ = R.capsAround l u r * R.sandwich laws (R.revDual l) (R.revDual r) (A * R.cutMat (R.prod c x)) := by
            rw [sandwich_mul, ← Matrix.mul_assoc, ← twisted_one_mul_cutMat laws hA c, Matrix.mul_assoc,
              cutMat_mul laws]
  have hW : ∀ x, R.kernWAt laws x l u r A A' * R.cutMat c =
      R.between laws l r (R.adj ((R.leftMul c ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
        R.kernYAt laws x l u r A)) * A' := by
    intro x
    unfold kernWAt
    rw [Matrix.mul_assoc, twisted_one_mul_cutMat laws hA' c,
      ← between_leftMul_kron laws
        (slotComm_word_of_letterCentral hc l hwl) r u, ← Matrix.mul_assoc, between_mul,
      R.adj_mul, adj_leftMul_kron laws hcs]
  have he : R.prod c (R.prod R.root c) = R.prod c R.root := by
    rw [prod_comm_of_central hc.1, R.prod_assoc laws, hcc, ← prod_comm_of_central hc.1]
  rw [← kernWAt_root, hW (R.prod R.root c), hW R.root, hY (R.prod R.root c), hY R.root, he]

/-! ### The root Gram at a cut below the root -/

include laws in
/-- **The squared norms of a root term at the columns of `L_c` and of `L_h`** (Lemma 15.17: one scalar at every simple
block under `h`): for a central idempotent `c` below the root,
`Tr L_h · Σ_s |W L_c e_s|^2 = Tr L_c · Σ_s |W L_h e_s|^2`. `W^* W = L_z` with `z` central, `z h = ζ(z) h` by the
scalar assertion at the root, so `z c = z h c = ζ(z) c`. -/
theorem sum_normSqL_cutStart_rootTerm (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root)
    {c : R.Reg → L.K} (hcC : R.IsCentral c) (hcc : R.prod c c = c) (hch : R.prod R.root c = c)
    {w : List (Fin R.letters)} {W : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K}
    (hW : R.RootTermR laws W) :
    R.rootMat.trace * ∑ s, R.normSqL (W *ᵥ R.cutStart c s) =
      (R.cutMat c).trace * ∑ s, R.normSqL (W *ᵥ R.rootStart s) := by
  have hcs : R.star c = c := star_eq_of_centralIdem laws hcC hcc
  have hXX : R.adj W * W = R.cutMat (R.gramValue W) := by
    ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
    exact R.adj_mul_eq_leftMul_gramValue laws hW.rightLin i b
  have hzc : R.prod (R.gramValue W) c = (∑ i, R.reading i * R.gramValue W i) • c := by
    have hroot := hRS W hW (isCentral_gramValue laws hW)
    rw [← hch, ← R.prod_assoc laws, hroot, R.prod_smul_left]
  have hcut : ∑ s, R.normSqL (W *ᵥ R.cutStart c s) = (∑ i, R.reading i * R.gramValue W i) * (R.cutMat c).trace := by
    rw [sum_normSqL_cutStart, trace_gram_cutMat laws hcs hcc, hXX, cutMat_mul laws, hzc, cutMat_smul,
      Matrix.trace_smul, smul_eq_mul]
  rw [hcut, sum_normSqL_rootTerm R hRS hself hW]
  ring

include laws in
/-- **A root term survives on a column of `L_c` exactly when it survives on a column of `L_h`**, for a nonzero central
idempotent `c` below the root. -/
theorem exists_mulVec_cutStart_ne_zero_iff_root (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root)
    {c : R.Reg → L.K} (hcC : R.IsCentral c) (hcc : R.prod c c = c) (hch : R.prod R.root c = c) (hc0 : c ≠ 0)
    {w : List (Fin R.letters)} {W : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K}
    (hW : R.RootTermR laws W) :
    (∃ s, W *ᵥ R.cutStart c s ≠ 0) ↔ ∃ s, W *ᵥ R.rootStart s ≠ 0 := by
  have hcs : R.star c = c := star_eq_of_centralIdem laws hcC hcc
  have key := sum_normSqL_cutStart_rootTerm laws hRS hself hcC hcc hch hW
  have hh := trace_rootMat_ne_zero laws hself
  have hcne := trace_cutMat_ne_zero laws hcs hcc hc0
  simp only [rootStart_eq_cutStart]
  rw [exists_mulVec_cutStart_ne_zero_iff laws, exists_mulVec_cutStart_ne_zero_iff laws]
  simp only [← rootStart_eq_cutStart]
  constructor
  · intro h h0
    rw [h0, mul_zero] at key
    exact h ((mul_eq_zero.mp key).resolve_left hh)
  · intro h h0
    rw [h0, mul_zero] at key
    exact h ((mul_eq_zero.mp key.symm).resolve_left hcne)

/-! ### The kernel at a central atom below the root -/

include laws in
/-- **The cut `h c` of the root by a central idempotent `c`** is a central idempotent below the root. -/
theorem prod_root_cut {c : R.Reg → L.K} (hcC : R.IsCentral c) (hcc : R.prod c c = c) :
    R.IsCentral (R.prod R.root c) ∧ R.prod (R.prod R.root c) (R.prod R.root c) = R.prod R.root c ∧
      R.prod R.root (R.prod R.root c) = R.prod R.root c := by
  refine ⟨R.isCentral_prod laws laws.root_central hcC, ?_, by rw [← R.prod_assoc laws, laws.root_idem]⟩
  rw [R.prod_assoc laws, ← R.prod_assoc laws c, prod_comm_of_central hcC R.root, R.prod_assoc laws R.root c c, hcc,
    ← R.prod_assoc laws, laws.root_idem]

/-- **The trace of the window operators at `e = h c` and at the root** (Section 15): for a central
idempotent `c` passing the letters of a set closed under duals that contains the letters of the layer, and prefixes
that are record terms twisted by `1`, `Tr L_h · Tr(Win_e(A) Win_e(A')) = Tr L_e · Tr(Win_h(A) Win_h(A'))`. -/
theorem trace_kernYAt_cut_eq (hs : R.Snake) (hb : R.StandardBends) (hRS : R.RootScalarAt laws)
    (hself : R.star R.root = R.root) {c : R.Reg → L.K} (hc : R.LetterCentralOn laws ls c) (hcc : R.prod c c = c)
    (l u r : List (Fin R.letters)) (hw : ∀ b ∈ (l ++ u) ++ r, b ∈ ls) (hls : ∀ b ∈ ls, R.dual b ∈ ls)
    {A A' : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K}
    (hA : TermR laws A) (hA' : TermR laws A') (hA1 : R.Twisted laws 1 A) (hA1' : R.Twisted laws 1 A') :
    R.rootMat.trace * Matrix.trace (R.kernYAt laws (R.prod R.root c) l u r A *
        R.adj (R.kernYAt laws (R.prod R.root c) l u r A) * (R.kernYAt laws (R.prod R.root c) l u r A' *
          R.adj (R.kernYAt laws (R.prod R.root c) l u r A'))) =
      (R.cutMat (R.prod R.root c)).trace * Matrix.trace (R.kernYAt laws R.root l u r A *
        R.adj (R.kernYAt laws R.root l u r A) *
          (R.kernYAt laws R.root l u r A' * R.adj (R.kernYAt laws R.root l u r A'))) := by
  obtain ⟨heC, hee, heh⟩ := prod_root_cut laws hc.1 hcc
  have hes : R.star (R.prod R.root c) = R.prod R.root c := star_eq_of_centralIdem laws heC hee
  rw [trace_kernYAt_eq_sum_normSqL laws hs hb hes hee, trace_kernYAt_eq_sum_normSqL laws hs hb hself laws.root_idem]
  have hm : R.cutMat (R.prod R.root c) = R.cutMat c * R.cutMat R.root := by
    rw [cutMat_mul laws, ← prod_comm_of_central hc.1]
  have hcol : ∀ s, R.kernWAt laws (R.prod R.root c) l u r A A' *ᵥ R.cutStart (R.prod R.root c) s =
      R.kernW laws l u r A A' *ᵥ R.cutStart (R.prod R.root c) s := by
    intro s
    rw [cutStart_eq_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      kernWAt_mul_cutMat laws hc hcc l u r hw hls hA1 hA1']
  simp only [hcol]
  exact sum_normSqL_cutStart_rootTerm laws hRS hself heC hee heh (rootTermR_kernW laws l u r hA hA'.root_term_r)

/-- **The trace of the window operators at `e = h c` and at the root, at a node of the spine** (zero away from cap
layers). -/
theorem trace_layerWin_cut_eq (hs : R.Snake) (hb : R.StandardBends) (hRS : R.RootScalarAt laws)
    (hself : R.star R.root = R.root) {c : R.Reg → L.K} (hc : R.LetterCentralOn laws ls c) (hcc : R.prod c c = c)
    (hls : ∀ b ∈ ls, R.dual b ∈ ls) {u v : List (Fin R.letters)} (m : Expr R.signature u v) (hw : ∀ b ∈ u, b ∈ ls) :
    ∀ {A A' : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim []) L.K},
      TermR laws A → TermR laws A' → R.Twisted laws 1 A → R.Twisted laws 1 A' →
        R.rootMat.trace *
            Matrix.trace (R.layerWin laws (R.prod R.root c) m A * R.layerWin laws (R.prod R.root c) m A') =
          (R.cutMat (R.prod R.root c)).trace *
            Matrix.trace (R.layerWin laws R.root m A * R.layerWin laws R.root m A') := by
  cases m
  case tensor f g =>
    cases f
    case tensor f₁ X =>
      cases f₁
      case id l =>
        cases g
        case id r =>
          intro A A' hA hA' hA1 hA1'
          simp only [layerWin]
          exact trace_kernYAt_cut_eq laws hs hb hRS hself hc hcc _ _ _ hw hls hA hA' hA1 hA1'
        all_goals intro A A' _ _ _ _; simp [layerWin]
      all_goals intro A A' _ _ _ _; simp [layerWin]
    all_goals intro A A' _ _ _ _; simp [layerWin]
  all_goals intro A A' _ _ _ _; simp [layerWin]

include laws in
/-- The prefix of a record expression at a depth is twisted by `1` when the expression has top label `1`. -/
theorem twisted_one_spinePrefix (e : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount e) (n : ℕ)
    (htop : R.topLabel e ℓ = 1) :
    R.Twisted laws 1 (R.termX laws (R.spinePrefix e n).2 (R.spinePrefixLabels e ℓ n)) := by
  have h := R.twisted_termX laws (R.spinePrefix e n).2 (R.spinePrefixLabels e ℓ n)
  rwa [R.topLabel_spinePrefix, htop] at h

/-- **The trace of the window operators at `h c` and at the root before a node of the spine** (Lemma 15.23), at two
labellings of top label `1`: `Tr L_h · Tr(Win_{hc} Win'_{hc}) = Tr L_{hc} · Tr(Win_h Win'_h)`. -/
theorem trace_spineWin_cut_eq (hs : R.Snake) (hb : R.StandardBends) (hRS : R.RootScalarAt laws)
    (hself : R.star R.root = R.root) {c : R.Reg → L.K} (hc : R.LetterCentralOn laws ls c) (hcc : R.prod c c = c)
    (e : Expr R.signature [] []) (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e) (n : ℕ)
    (hw : ∀ b ∈ (R.spinePrefix e n).1, b ∈ ls) (hls : ∀ b ∈ ls, R.dual b ∈ ls) (htop : R.topLabel e ℓ = 1)
    (htop' : R.topLabel e ℓ' = 1) :
    R.rootMat.trace *
        Matrix.trace (R.spineWin laws (R.prod R.root c) e ℓ n * R.spineWin laws (R.prod R.root c) e ℓ' n) =
      (R.cutMat (R.prod R.root c)).trace *
        Matrix.trace (R.spineWin laws R.root e ℓ n * R.spineWin laws R.root e ℓ' n) :=
  trace_layerWin_cut_eq laws hs hb hRS hself hc hcc hls _ hw (TermR.term _ _) (TermR.term _ _)
    (twisted_one_spinePrefix laws e ℓ n htop) (twisted_one_spinePrefix laws e ℓ' n htop')

/-! ### The columns at a central atom below the root -/

/-- **A column of `L_c` survives exactly when a column of `L_h` survives** (for Lemma 15.23), at a
depth whose node label is
`1`, for a nonzero central idempotent `c` below the root. -/
theorem exists_spineNZ_cutStart_iff (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root)
    {c : R.Reg → L.K} (hcC : R.IsCentral c) (hcc : R.prod c c = c) (hch : R.prod R.root c = c) (hc0 : c ≠ 0)
    {v : List (Fin R.letters)} (e : Expr R.signature [] v) (ℓ : Expr.Labels R.Perms R.readerCount e) (k : ℕ)
    (hk : k ≤ R.capCount e) (hℓ : R.depthLab e ℓ k = 1) :
    (∃ s, R.spineNZ laws e ℓ (R.cutStart c s) k) ↔ ∃ s, R.spineNZ laws e ℓ (R.rootStart s) k := by
  simp only [R.spineNZ_iff_termX laws e ℓ _ k hk hℓ]
  exact exists_mulVec_cutStart_ne_zero_iff_root laws hRS hself hcC hcc hch hc0 (TermR.term _ _).root_term_r

/-- **The columns of `L_c` and of `L_h` at every depth up to the last cap after the tree**: as
`exists_spineNZ_cutStart_iff`, the node label `1` coming from the comp label `1` before the last cap, and both sides
failing after the last cap when its node label is not `1`. -/
theorem exists_spineNZ_cutStart_iff_comp (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root)
    {c : R.Reg → L.K} (hcC : R.IsCentral c) (hcc : R.prod c c = c) (hch : R.prod R.root c = c) (hc0 : c ≠ 0)
    {w : List (Fin R.letters)} (m : Expr R.signature [] w) {cs : Expr R.signature w []} (hcs : IsCapSystem cs)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m cs)) (n : ℕ) (hn : n ≤ R.capCount cs)
    (hlast : R.lastLab (Expr.comp m cs) ℓ (n + 1) = 1) :
    (∃ s, R.spineNZ laws (Expr.comp m cs) ℓ (R.cutStart c s) (n + 1)) ↔
      ∃ s, R.spineNZ laws (Expr.comp m cs) ℓ (R.rootStart s) (n + 1) := by
  have hk : n + 1 ≤ R.capCount (Expr.comp m cs) := by simp only [capCount]; omega
  rcases Nat.lt_or_ge n (R.capCount cs) with h1 | h1
  · have hd : R.depthLab (Expr.comp m cs) ℓ (n + 1) = 1 := by
      rw [R.depthLab_eq_lastLab _ ℓ (n + 1) (by simp only [capCount]; omega)]
      exact hlast
    exact exists_spineNZ_cutStart_iff laws hRS hself hcC hcc hch hc0 _ ℓ (n + 1) hk hd
  · have hn' : n = R.capCount cs := by omega
    by_cases hd : R.depthLab (Expr.comp m cs) ℓ (n + 1) = 1
    · exact exists_spineNZ_cutStart_iff laws hRS hself hcC hcc hch hc0 _ ℓ (n + 1) hk hd
    · have hfalse : ∀ y, ¬ R.spineNZ laws (Expr.comp m cs) ℓ y (n + 1) := by
        intro y hy
        rw [hn'] at hy hd
        exact hd (R.depthLab_end_of_spineNZ laws hcs m ℓ y hy)
      constructor
      · rintro ⟨s, hs⟩
        exact absurd hs (hfalse _)
      · rintro ⟨s, hs⟩
        exact absurd hs (hfalse _)

/-- **A column of `L_z` survives exactly when a column of `L_{e_i}` survives for some atom `e_i` below `z`**: for
elements `e_i` summing to `z` with `z e_i = e_i`, at a depth whose node label is `1`. -/
theorem exists_cutStart_spineNZ_iff_atoms {v : List (Fin R.letters)} (e : Expr R.signature [] v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (k : ℕ) (hk : k ≤ R.capCount e) (hℓ : R.depthLab e ℓ k = 1)
    {z : R.Reg → L.K} {ι : Type} [Fintype ι] (atom : ι → R.Reg → L.K) (hsum : ∑ i, atom i = z)
    (hle : ∀ i, R.prod z (atom i) = atom i) :
    (∃ s, R.spineNZ laws e ℓ (R.cutStart z s) k) ↔ ∃ i s, R.spineNZ laws e ℓ (R.cutStart (atom i) s) k := by
  have hS : ∀ s, R.cutStart (∑ i, atom i) s = ∑ i, R.cutStart (atom i) s := by
    intro s
    funext q
    simp only [cutStart, R.leftMul_sum Finset.univ atom, Finset.sum_apply, Matrix.sum_apply]
  have hP : ∀ i s, R.cutStart (R.prod z (atom i)) s = ∑ t, R.leftMul (atom i) t s • R.cutStart z t := by
    intro i s
    funext q
    simp only [cutStart, ← leftMul_mul_leftMul laws z (atom i), Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  simp only [R.spineNZ_iff_termX laws e ℓ _ k hk hℓ]
  constructor
  · rintro ⟨s, hs⟩
    rw [← hsum, hS, Matrix.mulVec_sum] at hs
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    exact ⟨i, s, hi⟩
  · rintro ⟨i, s, hs⟩
    rw [← hle i, hP, Matrix.mulVec_sum] at hs
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨t, fun h0 => ht ?_⟩
    rw [Matrix.mulVec_smul, h0, smul_zero]

/-- **The columns of `L_z` over the atoms below `z`, at every depth up to the last cap after the tree**: as
`exists_cutStart_spineNZ_iff_atoms`, the node label `1` coming from the comp label `1` before the last cap, and both
sides failing after the last cap when its node label is not `1`. -/
theorem exists_cutStart_spineNZ_iff_atoms_comp {w : List (Fin R.letters)} (m : Expr R.signature [] w)
    {cs : Expr R.signature w []} (hcs : IsCapSystem cs) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m cs))
    (n : ℕ) (hn : n ≤ R.capCount cs) (hlast : R.lastLab (Expr.comp m cs) ℓ (n + 1) = 1)
    {z : R.Reg → L.K} {ι : Type} [Fintype ι] (atom : ι → R.Reg → L.K) (hsum : ∑ i, atom i = z)
    (hle : ∀ i, R.prod z (atom i) = atom i) :
    (∃ s, R.spineNZ laws (Expr.comp m cs) ℓ (R.cutStart z s) (n + 1)) ↔
      ∃ i s, R.spineNZ laws (Expr.comp m cs) ℓ (R.cutStart (atom i) s) (n + 1) := by
  have hk : n + 1 ≤ R.capCount (Expr.comp m cs) := by simp only [capCount]; omega
  rcases Nat.lt_or_ge n (R.capCount cs) with h1 | h1
  · have hd : R.depthLab (Expr.comp m cs) ℓ (n + 1) = 1 := by
      rw [R.depthLab_eq_lastLab _ ℓ (n + 1) (by simp only [capCount]; omega)]
      exact hlast
    exact exists_cutStart_spineNZ_iff_atoms laws _ ℓ (n + 1) hk hd atom hsum hle
  · have hn' : n = R.capCount cs := by omega
    by_cases hd : R.depthLab (Expr.comp m cs) ℓ (n + 1) = 1
    · exact exists_cutStart_spineNZ_iff_atoms laws _ ℓ (n + 1) hk hd atom hsum hle
    · have hfalse : ∀ y, ¬ R.spineNZ laws (Expr.comp m cs) ℓ y (n + 1) := by
        intro y hy
        rw [hn'] at hy hd
        exact hd (R.depthLab_end_of_spineNZ laws hcs m ℓ y hy)
      constructor
      · rintro ⟨s, hs⟩
        exact absurd hs (hfalse _)
      · rintro ⟨i, s, hs⟩
        exact absurd hs (hfalse _)

/-! ### Top labels moving the atom -/

/-- **The right action of a central element passing the letters of a word on it is its left multiplication**: the
passage of the word commutes with the left multiplication. -/
theorem passRightAct_eq_of_letterCentral {z : R.Reg → L.K} (hz : R.LetterCentralOn laws ls z) (w : List (Fin R.letters))
    (hw : ∀ b ∈ w, b ∈ ls) :
    passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) w) z =
      R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) := by
  have hP := slotComm_word_of_letterCentral hz w hw
  unfold SlotComm at hP
  unfold passRightAct
  rw [R.rightMulR_eq laws, ← hz.1, Matrix.mul_assoc, ← hP, ← Matrix.mul_assoc, RefPassage.cinv_c, Matrix.one_mul]

include laws in
/-- **A right-linear map from the unit twisted by `g` vanishes at an atom moved by `g`** (the twisted identity at the
end of the scalar comparison of the reading member; Lemmas 15.16 and 15.17):
`T L_c = (L_{α_g c} ⊗ 1) T` by the twist and
`T L_c = (L_c ⊗ 1) T` by right linearity and the passing of `c` through the output word, so
`T L_c = (L_c ⊗ 1) T L_c = (L_{c α_g c} ⊗ 1) T = 0` for the distinct atoms `c`, `α_g c`. -/
theorem twisted_mul_cutMat_eq_zero {P : R.LetterAlgebra laws ls} {c : R.Reg → L.K} (hc : P.IsAtom c) {g : R.Perms}
    (hgP : g ∈ P.slots) (hg : R.slotAction g *ᵥ c ≠ c) {w : List (Fin R.letters)} (hw : ∀ b ∈ w, b ∈ ls)
    {T : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K} (hT : R.Twisted laws g T)
    (hTr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) []) (wordPassage (R.refPassage laws) w) T) :
    T * R.cutMat c = 0 := by
  have horth : R.prod c (R.slotAction g *ᵥ c) = 0 :=
    (letterAtom_orth hc (isLetterAtom_slot hgP hc)).resolve_left (Ne.symm hg)
  have h1 : T * R.cutMat c =
      (R.leftMul (R.slotAction g *ᵥ c) ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) * T := by
    have h := hT c
    rw [leftMulR_eq, leftMulR_eq] at h
    rw [cutMat_eq_kron]
    exact h
  have h2 : T * R.cutMat c =
      (R.leftMul c ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) * T := by
    have h := hTr c
    rw [passRightAct_eq_of_letterCentral laws (P.letterCentral hc.1) [] (fun b hb => by simp at hb),
      passRightAct_eq_of_letterCentral laws (P.letterCentral hc.1) w hw] at h
    rw [cutMat_eq_kron]
    exact h
  calc T * R.cutMat c
        = (R.leftMul c ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) * (T * R.cutMat c) := by
          rw [h2, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, leftMul_mul_leftMul laws, hc.2.2.1, Matrix.one_mul]
    _ = 0 := by
          rw [h1, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, leftMul_mul_leftMul laws, horth, leftMul_zero,
            Matrix.zero_kronecker, Matrix.zero_mul]

include laws in
/-- **A record term from the unit whose top label moves the atom vanishes at the atom.** -/
theorem termX_mul_cutMat_eq_zero {P : R.LetterAlgebra laws ls} {c : R.Reg → L.K} (hc : P.IsAtom c)
    {w : List (Fin R.letters)} (e : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (hgP : R.topLabel e ℓ ∈ P.slots) (hg : R.slotAction (R.topLabel e ℓ) *ᵥ c ≠ c) (hw : ∀ b ∈ w, b ∈ ls) :
    R.termX laws e ℓ * R.cutMat c = 0 :=
  twisted_mul_cutMat_eq_zero laws hc hgP hg hw (R.twisted_termX laws e ℓ) (TermR.term e ℓ).root_term_r.rightLin

variable (R) in
/-- **The value at the unit of `v^* u`** for two maps from the unit into the same word (`gramValue` at `u = v`). -/
def crossValue {w : List (Fin R.letters)}
    (v u : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K) : R.Reg → L.K :=
  fun i => ∑ b, (R.adj v * u) (i, ()) (b, ()) * R.unit b

include laws in
/-- **The reading of `v^* u` vanishes when the common top label moves the atom read as `1`**: `v^* u` is twisted by
`1`, so it is the left multiplication by a central value `x`; `u L_c = 0` gives `x c = 0`, so
`ζ(x) = ζ(x) ζ(c) = ζ(x c) = 0`. -/
theorem reading_crossValue_eq_zero {P : R.LetterAlgebra laws ls} {c : R.Reg → L.K} (hc : P.IsAtom c)
    (hζ : ∑ i, R.reading i * c i = 1) {w : List (Fin R.letters)} {g : R.Perms} (hgP : g ∈ P.slots)
    (hw : ∀ b ∈ w, b ∈ ls)
    {u v : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K}
    (hu : R.RootTermR laws u) (hv : R.RootTermR laws v) (hgu : R.Twisted laws g u) (hgv : R.Twisted laws g v)
    (hg : R.slotAction g *ᵥ c ≠ c) :
    ∑ i, R.reading i * R.crossValue v u i = 0 := by
  have hX : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K)
      (R.adj v * u) := (R.rightLin_adj laws (u := []) (v := w) hv.rightLin).mul hu.rightLin
  have hXL : R.adj v * u = R.cutMat (R.crossValue v u) := by
    ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
    rw [R.closed_eq_leftMul laws hX i b]
    simp only [cutMat, Matrix.of_apply, leftMul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    unfold crossValue
    exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  have hT : R.Twisted laws 1 (R.adj v * u) := by
    have h := R.twisted_mul laws (R.twisted_adj laws hgv) hgu
    rwa [inv_mul_cancel] at h
  have hx : R.IsCentral (R.crossValue v u) := by
    apply R.isCentral_of_ev
    intro y
    have h := hT (R.ev y)
    rw [laws.slotAction_one, Matrix.one_mulVec, hXL] at h
    have key : R.leftMul (R.prod (R.crossValue v u) (R.ev y)) = R.leftMul (R.prod (R.ev y) (R.crossValue v u)) := by
      rw [← leftMul_mul_leftMul laws, ← leftMul_mul_leftMul laws]
      ext i b
      have h' := congrFun (congrFun h (i, ())) (b, ())
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.kroneckerMap_apply,
        Matrix.one_apply_eq, mul_one] at h'
      simp only [Matrix.mul_apply, cutMat, Matrix.of_apply] at h' ⊢
      exact h'
    have h2 := congrArg (· *ᵥ R.unit) key
    simp only [leftMul_mulVec_unit laws] at h2
    exact h2.symm
  have hu0 : u * R.cutMat c = 0 := twisted_mul_cutMat_eq_zero laws hc hgP hg hw hgu hu.rightLin
  have hxc : R.prod (R.crossValue v u) c = 0 := by
    have h : R.cutMat (R.prod (R.crossValue v u) c) = 0 := by
      rw [← cutMat_mul laws, ← hXL, Matrix.mul_assoc, hu0, Matrix.mul_zero]
    apply leftMul_injective laws
    rw [leftMul_zero]
    ext i b
    have := congrFun (congrFun h (i, ())) (b, ())
    simpa [cutMat] using this
  rw [← mul_one (∑ i, R.reading i * R.crossValue v u i), ← hζ, ← laws.reading_mul _ _ hx (P.letterCentral hc.1).1, hxc]
  simp

include laws in
/-- **The reading of the closed diagram of a tree term and a cap costate under the gate vanishes when the top label of
the tree moves the atom read as `1`**: with `topLabel(caps) · topLabel(tree) = 1` both the tree term and the adjoint of
the cap term are twisted by the top label of the tree. -/
theorem reading_crossValue_eq_zero_of_gateOn {c : R.Reg → L.K} (hc : R.IsLetterAtomOn laws ls c)
    (hζ : ∑ i, R.reading i * c i = 1) {w : List (Fin R.letters)} (hw : ∀ b ∈ w, b ∈ ls) (t : Expr R.signature [] w)
    (ℓt : Expr.Labels R.Perms R.readerCount t) (cs : Expr R.signature w [])
    (ℓc : Expr.Labels R.Perms R.readerCount cs) (hgate : R.topLabel cs ℓc * R.topLabel t ℓt = 1)
    (hg : R.slotAction (R.topLabel t ℓt) *ᵥ c ≠ c) :
    ∑ i, R.reading i * R.crossValue (R.adj (R.termX laws cs ℓc)) (R.termX laws t ℓt) i = 0 := by
  have hv : R.Twisted laws (R.topLabel t ℓt) (R.adj (R.termX laws cs ℓc)) := by
    have h := R.twisted_adj laws (R.twisted_termX laws cs ℓc)
    rwa [inv_eq_of_mul_eq_one_right hgate] at h
  exact reading_crossValue_eq_zero laws hc hζ (Subgroup.mem_top _) hw (TermR.term t ℓt).root_term_r
    (TermR.adj (TermR.term cs ℓc)).root_term_r
    (R.twisted_termX laws t ℓt) hv hg

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
