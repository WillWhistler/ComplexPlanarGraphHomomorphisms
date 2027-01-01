module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowOverlap
public import SymPlGH.Evaluation.Odd.Record.UnitComponents
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelFamily
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestSameBridge

@[expose] public section

attribute [local simp] Function.swap

/-!
# The window at the root as a sum over the atoms below it

Lemma 15.23 (the window operator `M_z = s_z s_z^*` of the columns of `L_z`; the kernel of
two passed states is the trace of the product of their window operators).

When the cut `z` is the sum of finitely many self-adjoint idempotents `z_e`, for instance the root as the sum of the
atoms below it, the window operator at `z` before a cap is the sum of the window operators at the `z_e`
(`layerWin_sum_cut`, `spineWin_sum_cut`): the window operator is the window form of `A L_z A^*`, linear in `L_z`
(`layerWin_spineNode`). Each window operator is of the form `Y Y^*`, so the trace of the product of two of them is a
nonnegative real under the embedding (`emb_trace_mul_adj_nonneg`), and the trace of the product of two sums of them
does not vanish exactly when the trace of the product of some pair of summands does not vanish
(`trace_sum_mul_sum_ne_zero_iff`, `trace_spineWin_sum_ne_zero_iff`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped ComplexOrder

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-! ### The window operator over a sum of cuts -/

omit laws in
/-- `L_z` of a sum of cuts is the sum of the `L_{z_e}`. -/
theorem cutMat_sum {ι : Type} (s : Finset ι) (f : ι → R.Reg → L.K) :
    R.cutMat (∑ e ∈ s, f e) = ∑ e ∈ s, R.cutMat (f e) := by
  ext p q
  simp only [cutMat, Matrix.of_apply, R.leftMul_sum s f, Matrix.sum_apply]

/-- **The window form at a node of a cap system is additive.** -/
theorem layerWinY_spineNode_sum {ι : Type} (s : Finset ι) :
    ∀ {w : List (Fin R.letters)} {c : Expr R.signature w []}, IsCapSystem c → ∀ (j : ℕ), j < R.capCount c →
      ∀ (Y : ι → Matrix (R.Reg × WordIdx R.letterDim (R.spinePrefix c j).1)
        (R.Reg × WordIdx R.letterDim (R.spinePrefix c j).1) L.K),
        R.layerWinY laws (R.spineNode c j).2 (∑ e ∈ s, Y e) =
          ∑ e ∈ s, R.layerWinY laws (R.spineNode c j).2 (Y e) := by
  have hcap : ∀ (l u₀ r : List (Fin R.letters))
      (Y : ι → Matrix (R.Reg × WordIdx R.letterDim ((l ++ u₀) ++ r))
        (R.Reg × WordIdx R.letterDim ((l ++ u₀) ++ r)) L.K),
      R.capsAround l u₀ r * R.sandwich laws (R.revDual l) (R.revDual r) (∑ e ∈ s, Y e) *
          R.adj (R.capsAround l u₀ r) =
        ∑ e ∈ s, R.capsAround l u₀ r * R.sandwich laws (R.revDual l) (R.revDual r) (Y e) *
          R.adj (R.capsAround l u₀ r) := by
    intro l u₀ r Y
    rw [R.sandwich_sum laws s, Matrix.mul_sum, Matrix.sum_mul]
  intro w c hc
  induction hc with
  | done =>
    intro j hj
    simp [RecordDatum.capCount] at hj
  | @cap l r k hk rest _ ih =>
    intro j hj Y
    rcases j with _ | j
    · exact hcap l (R.signature.input k) r Y
    · exact ih j (by simpa [RecordDatum.capCount] using hj) Y

/-- **The window operator at a sum of cuts is the sum of the window operators** (the fused reading): before the
`j`-th cap of a cap system, if the self-adjoint idempotent `z` is the sum of the self-adjoint idempotents `f e`, the
window operator of `A` at `z` is the sum of the window operators of `A` at the `f e`. -/
theorem layerWin_sum_cut {ι : Type} (s : Finset ι) (f : ι → R.Reg → L.K)
    (hfs : ∀ e ∈ s, R.star (f e) = f e) (hff : ∀ e ∈ s, R.prod (f e) (f e) = f e)
    {z : R.Reg → L.K} (hzs : R.star z = z) (hzz : R.prod z z = z) (hz : z = ∑ e ∈ s, f e)
    {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) (j : ℕ) (hj : j < R.capCount c)
    (A : Matrix (R.Reg × WordIdx R.letterDim (R.spinePrefix c j).1) (R.Reg × WordIdx R.letterDim []) L.K) :
    R.layerWin laws z (R.spineNode c j).2 A = ∑ e ∈ s, R.layerWin laws (f e) (R.spineNode c j).2 A := by
  rw [R.layerWin_spineNode laws hzs hzz hc j hj A, hz, cutMat_sum, Matrix.mul_sum, Matrix.sum_mul,
    R.layerWinY_spineNode_sum laws s hc j hj]
  exact Finset.sum_congr rfl fun e he => (R.layerWin_spineNode laws (hfs e he) (hff e he) hc j hj A).symm

/-- **The window operator before a cap at a sum of cuts** (the fused reading): for a record expression `m ; c`
with a cap system `c`, the window operator before the `j`-th cap at the sum `z` of the self-adjoint idempotents `f e`
is the sum of the window operators at the `f e`. -/
theorem spineWin_sum_cut {ι : Type} (s : Finset ι) (f : ι → R.Reg → L.K)
    (hfs : ∀ e ∈ s, R.star (f e) = f e) (hff : ∀ e ∈ s, R.prod (f e) (f e) = f e)
    {z : R.Reg → L.K} (hzs : R.star z = z) (hzz : R.prod z z = z) (hz : z = ∑ e ∈ s, f e)
    {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []} (hc : IsCapSystem c)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) (j : ℕ) (hj : j < R.capCount c) :
    R.spineWin laws z (Expr.comp m c) ℓ (j + 1) = ∑ e ∈ s, R.spineWin laws (f e) (Expr.comp m c) ℓ (j + 1) :=
  R.layerWin_sum_cut laws s f hfs hff hzs hzz hz hc j hj _

/-! ### Positivity of the pairing of window operators -/

include laws in
/-- **The trace of the product of two operators `Y Y^*` and `Z Z^*` is a nonnegative real** under the embedding: it
is the trace of `(Z^* Y)^* (Z^* Y)`. -/
theorem emb_trace_mul_adj_nonneg {m n o : Type} [Fintype m] [Fintype n] [Fintype o] (Y : Matrix m n L.K)
    (Z : Matrix m o L.K) : 0 ≤ L.complexEmbedding (Matrix.trace (Y * R.adj Y * (Z * R.adj Z))) := by
  have e : Matrix.trace (Y * R.adj Y * (Z * R.adj Z)) = Matrix.trace (R.adj (R.adj Z * Y) * (R.adj Z * Y)) := by
    rw [R.adj_mul, R.adj_adj laws, Matrix.mul_assoc, Matrix.trace_mul_comm Y]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact R.emb_trace_adj_mul_self_nonneg laws _

include laws in
/-- **The pairing of two sums of operators `Y Y^*`** (the fused reading: every summand is nonnegative): the
trace of the product of the two sums does not vanish exactly when the trace of the product of some pair of summands
does not vanish. -/
theorem trace_sum_mul_sum_ne_zero_iff {ι κ : Type} (s : Finset ι) (t : Finset κ) {m n o : Type} [Fintype m]
    [Fintype n] [Fintype o] (Y : ι → Matrix m n L.K) (Z : κ → Matrix m o L.K) :
    Matrix.trace ((∑ e ∈ s, Y e * R.adj (Y e)) * (∑ e' ∈ t, Z e' * R.adj (Z e'))) ≠ 0 ↔
      ∃ e ∈ s, ∃ e' ∈ t, Matrix.trace (Y e * R.adj (Y e) * (Z e' * R.adj (Z e'))) ≠ 0 := by
  have hsum : Matrix.trace ((∑ e ∈ s, Y e * R.adj (Y e)) * (∑ e' ∈ t, Z e' * R.adj (Z e'))) =
      ∑ e ∈ s, ∑ e' ∈ t, Matrix.trace (Y e * R.adj (Y e) * (Z e' * R.adj (Z e'))) := by
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum]
  have hemb : ∀ x : L.K, x ≠ 0 ↔ L.complexEmbedding x ≠ 0 := fun x =>
    not_congr (map_eq_zero_iff _ L.complexEmbedding.injective).symm
  have hnn : ∀ e ∈ s, ∀ e' ∈ t, 0 ≤ L.complexEmbedding (Matrix.trace (Y e * R.adj (Y e) * (Z e' * R.adj (Z e')))) :=
    fun e _ e' _ => R.emb_trace_mul_adj_nonneg laws (Y e) (Z e')
  have hnn' : ∀ e ∈ s, 0 ≤ ∑ e' ∈ t, L.complexEmbedding (Matrix.trace (Y e * R.adj (Y e) * (Z e' * R.adj (Z e')))) :=
    fun e he => Finset.sum_nonneg fun e' he' => hnn e he e' he'
  rw [hsum, hemb, map_sum]
  simp only [map_sum]
  constructor
  · intro h
    by_contra hall
    push Not at hall
    apply h
    refine Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun e' he' => ?_
    exact (map_eq_zero_iff _ L.complexEmbedding.injective).mpr (hall e he e' he')
  · rintro ⟨e, he, e', he', hne⟩ h0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn').mp h0 e he
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (hnn e he)).mp h1 e' he'
    exact hne ((map_eq_zero_iff _ L.complexEmbedding.injective).mp h2)

/-- **The pairing of two sums of window operators before a cap**: at a node of a cap system, the trace of the product
of a sum of window operators of `A` with a sum of window operators of `A'` does not vanish exactly when the trace of
the product of some pair of summands does not vanish. -/
theorem trace_sum_layerWin_ne_zero_iff {ι κ : Type} (s : Finset ι) (t : Finset κ) (g : ι → R.Reg → L.K)
    (g' : κ → R.Reg → L.K) :
    ∀ {w : List (Fin R.letters)} {c : Expr R.signature w []}, IsCapSystem c → ∀ (j : ℕ), j < R.capCount c →
      ∀ (A A' : Matrix (R.Reg × WordIdx R.letterDim (R.spinePrefix c j).1) (R.Reg × WordIdx R.letterDim []) L.K),
        Matrix.trace ((∑ e ∈ s, R.layerWin laws (g e) (R.spineNode c j).2 A) *
            (∑ e' ∈ t, R.layerWin laws (g' e') (R.spineNode c j).2 A')) ≠ 0 ↔
          ∃ e ∈ s, ∃ e' ∈ t, Matrix.trace (R.layerWin laws (g e) (R.spineNode c j).2 A *
            R.layerWin laws (g' e') (R.spineNode c j).2 A') ≠ 0 := by
  intro w c hc
  induction hc with
  | done =>
    intro j hj
    simp [RecordDatum.capCount] at hj
  | @cap l r k hk rest _ ih =>
    intro j hj A A'
    rcases j with _ | j
    · exact R.trace_sum_mul_sum_ne_zero_iff laws s t (fun e => R.kernYAt laws (g e) l (R.signature.input k) r A)
        (fun e' => R.kernYAt laws (g' e') l (R.signature.input k) r A')
    · exact ih j (by simpa [RecordDatum.capCount] using hj) A A'

/-- **The pairing of the window operators at the root decomposes over the atoms** (the fused reading):
before the `j`-th cap of `m ; c`, if the self-adjoint idempotent `z` is the sum of the self-adjoint idempotents
`f e`, the trace of the product of the window operators at `z` of two labellings does not vanish exactly when, for
some pair `e, e'`, the trace of the product of their window operators at `f e` and `f e'` does not vanish. -/
theorem trace_spineWin_sum_ne_zero_iff {ι : Type} (s : Finset ι) (f : ι → R.Reg → L.K)
    (hfs : ∀ e ∈ s, R.star (f e) = f e) (hff : ∀ e ∈ s, R.prod (f e) (f e) = f e)
    {z : R.Reg → L.K} (hzs : R.star z = z) (hzz : R.prod z z = z) (hz : z = ∑ e ∈ s, f e)
    {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []} (hc : IsCapSystem c)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) (j : ℕ) (hj : j < R.capCount c) :
    Matrix.trace (R.spineWin laws z (Expr.comp m c) ℓ (j + 1) * R.spineWin laws z (Expr.comp m c) ℓ' (j + 1)) ≠ 0 ↔
      ∃ e ∈ s, ∃ e' ∈ s, Matrix.trace (R.spineWin laws (f e) (Expr.comp m c) ℓ (j + 1) *
        R.spineWin laws (f e') (Expr.comp m c) ℓ' (j + 1)) ≠ 0 := by
  rw [R.spineWin_sum_cut laws s f hfs hff hzs hzz hz m hc ℓ j hj,
    R.spineWin_sum_cut laws s f hfs hff hzs hzz hz m hc ℓ' j hj]
  exact R.trace_sum_layerWin_ne_zero_iff laws s s f f hc j hj _ _

/-- **The kernel of the local cap order at the root over the atoms below it** (the fused reading;
Lemma 15.23): before the `j`-th cap of `m ; c` at two labellings with the comp label before the cap `1`, if the
root is the sum of the self-adjoint idempotents `f a` over `S`, the sum of the kernel of the passed states over the
columns of `L_h` does not vanish exactly when, for some pair `a, a'` in `S`, the trace of the product of the window
operator of the first labelling at `f a` with that of the second at `f a'` does not vanish. -/
theorem sum_spineK0_ne_zero_iff_atoms (hs : R.Snake) (hb : R.StandardBends) (hself : R.star R.root = R.root)
    {ι : Type} (S : Finset ι) (f : ι → R.Reg → L.K) (hfs : ∀ a ∈ S, R.star (f a) = f a)
    (hff : ∀ a ∈ S, R.prod (f a) (f a) = f a) (hroot : R.root = ∑ a ∈ S, f a)
    {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []} (hc : IsCapSystem c)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) (j : ℕ) (hj : j < R.capCount c)
    (hl : R.lastLab (Expr.comp m c) ℓ (j + 1) = 1) (hl' : R.lastLab (Expr.comp m c) ℓ' (j + 1) = 1) :
    (∑ s, ∑ s', R.spineK0 laws (Expr.comp m c) ℓ (R.rootStart s) ℓ' (R.rootStart s') (j + 1)) ≠ 0 ↔
      ∃ a ∈ S, ∃ a' ∈ S, Matrix.trace (R.spineWin laws (f a) (Expr.comp m c) ℓ (j + 1) *
        R.spineWin laws (f a') (Expr.comp m c) ℓ' (j + 1)) ≠ 0 := by
  have hj1 : j + 1 < R.capCount (Expr.comp m c) := by simp only [RecordDatum.capCount]; omega
  rw [R.sum_spineK0_eq_trace_spineWin laws hs hb hself _ ℓ ℓ' hj1 hl hl', map_ne_zero L.complexEmbedding]
  exact R.trace_spineWin_sum_ne_zero_iff laws S f hfs hff hself laws.root_idem hroot m hc ℓ ℓ' j hj

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
