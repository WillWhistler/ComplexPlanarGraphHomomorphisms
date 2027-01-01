module

public import SymPlGH.Hardness.Ordinary.RecordTable
public import SymPlGH.Hardness.Ordinary.RecordAlgebra
public import SymPlGH.Paper.NeutralRecord.RecordAlgebra
public import SymPlGH.Paper.NeutralRecord.CouponChain
public import SymPlGH.Paper.NeutralRecord.CouponTables
public import SymPlGH.Paper.NeutralRecord.CouponTorsion
public import SymPlGH.Paper.NeutralRecord.RecordValue
public import SymPlGH.Paper.NeutralRecord.RecordGen
public import SymPlGH.Paper.NeutralRecord.RecordWords
public import SymPlGH.Paper.NeutralRecord.RecordTable

@[expose] public section

attribute [local simp] Function.swap

/-!
# The entries of the record table (Section 38)

On compiler data at neutral terminals (`NeutralCompilerData`, Lemma 38.3).

Lemma 38.5: the entry of the cyclic word is
`κ_K^k Π (m c_{a_l}) [matching] |Tr(R_{a_k} ⋯ R_{a_1})|²`. The record table
is a sum over words of pairs of tags of the products of their coefficients
and the traces of the two words of residual matrices on `F`-labels
(`recTab_eq_neutral`). The trace of a word of the `R̂_a` is the residual trace of the
reversed word on matching words (`trace_wordProd_rHat_neutral`), and `Tr(G_a G_a^*)`
is the record weight of a live tag (`gPair_self_neutral`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open CompilerFactorization Residual Moments Chart
open scoped BigOperators ComplexConjugate Classical Kronecker

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  {C : SeparatedChart P L X} {M : Matrix (Fin L.order) (Fin L.order) P.field.K} {r : ℝ}
  (D : NeutralCompilerData C M r) {t₀ : ℕ} (enc : D.F.Tag → Fin t₀ → Fin C.h)

/-- The record matrix is a sum of Kronecker products of residual matrices with pair coefficients. -/
theorem kMat_eq_sum_neutral (τ : List (Fin C.h)) :
    kMat_neutral D enc τ = ∑ p : D.F.Tag × D.F.Tag, pairCoef_neutral D enc p (τ.take t₀) (τ.drop t₀) •
      Matrix.kroneckerMap (· * ·) (rHat_neutral D p.1) ((rHat_neutral D p.2).map conj) := by
  ext x y
  simp only [kMat_neutral, kFv_eq_sum_neutral, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.map_apply, smul_eq_mul]

/-- **The record table as a sum over words of pairs of tags.** -/
theorem recTab_eq_neutral (k : ℕ) (o : List (Fin C.h)) :
    recTab_neutral D enc k o = ∑ pw : Fin k → D.F.Tag × D.F.Tag,
      (∏ j, pairCoef_neutral D enc (pw j) ((oBlocks_neutral k (2 * t₀) o j).take t₀) ((oBlocks_neutral k (2 * t₀) o j).drop t₀)) *
        (Matrix.trace (wordProd (rHat_neutral D) k (fun j => (pw j).1)) *
          conj (Matrix.trace (wordProd (rHat_neutral D) k (fun j => (pw j).2)))) := by
  unfold recTab_neutral
  rw [show kMat_neutral D enc = fun τ => ∑ p : D.F.Tag × D.F.Tag, pairCoef_neutral D enc p (τ.take t₀) (τ.drop t₀) •
      Matrix.kroneckerMap (· * ·) (rHat_neutral D p.1) ((rHat_neutral D p.2).map conj) from funext (kMat_eq_sum_neutral D enc)]
  have hs := wordProd_sum_smul (fun p (τ : List (Fin C.h)) => pairCoef_neutral D enc p (τ.take t₀) (τ.drop t₀))
    (fun p : D.F.Tag × D.F.Tag => Matrix.kroneckerMap (· * ·) (rHat_neutral D p.1) ((rHat_neutral D p.2).map conj)) k
    (oBlocks_neutral k (2 * t₀) o)
  beta_reduce at hs
  rw [hs, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun pw _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul,
    wordProd_kronecker (fun p : D.F.Tag × D.F.Tag => rHat_neutral D p.1) (fun p => (rHat_neutral D p.2).map conj),
    Matrix.trace_kronecker, wordProd_comp (rHat_neutral D) Prod.fst,
    wordProd_comp (fun t => (rHat_neutral D t).map conj) Prod.snd, wordProd_map (starRingEnd ℂ),
    ← AddMonoidHom.map_trace]

/-- **The trace of a word of the `R̂_a`.** -/
theorem trace_wordProd_rHat_neutral (k : ℕ) (w : Fin (k + 1) → D.F.Tag) :
    Matrix.trace (wordProd (rHat_neutral D) (k + 1) w) =
      D.F.φ (if D.F.Matching (fun i => w (Fin.rev i)) then
        Matrix.trace (wordProd D.F.R (k + 1) (fun i => w (Fin.rev i))) else 0) := by
  unfold rHat_neutral
  rw [wordProd_transpose (fun t => (rTil D.F t).map D.F.φ), Matrix.trace_transpose,
    wordProd_map D.F.φ, ← AddMonoidHom.map_trace, trace_wordProd_rTil]

/-- The pair weight vanishes when either tag is dead. -/
theorem gPair_dead_neutral {t t' : D.F.Tag} (h : D.F.G t = 0 ∨ D.F.G t' = 0) : gPair_neutral D t t' = 0 := by
  unfold gPair_neutral
  rcases h with h | h <;> simp [h]

/-- The pair weight of a live tag with itself is the record weight of the tag. -/
theorem gPair_self_neutral (t : D.F.Tag) (h : D.F.G t ≠ 0) : gPair_neutral D t t = D.F.φ (recordWeight_neutral D t) := by
  have e : gPair_neutral D t t = D.F.φ (Matrix.trace (D.F.G t * ((D.F.G t).map D.σ).transpose)) := by
    unfold gPair_neutral
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      map_sum, map_mul, D.σ_conj]
    rw [Finset.sum_comm]
  have hne : Matrix.trace (D.F.G t * ((D.F.G t).map D.σ).transpose) ≠ 0 := by
    intro h0
    apply h
    have h1 : gPair_neutral D t t = 0 := by rw [e, h0, map_zero]
    unfold gPair_neutral at h1
    simp only [Complex.mul_conj] at h1
    have h2 : ∀ y' y, Complex.normSq (D.F.φ (D.F.G t y y')) = 0 := by
      have h1' : ∑ y', ∑ y, Complex.normSq (D.F.φ (D.F.G t y y')) = 0 := by exact_mod_cast h1
      intro y' y
      have hy' := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
        Complex.normSq_nonneg _)).mp h1' y' (Finset.mem_univ _)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hy' y
        (Finset.mem_univ _)
    ext y y'
    have := h2 y' y
    rw [Complex.normSq_eq_zero, map_eq_zero_iff _ D.F.φ.injective] at this
    simpa using this
  rw [e]
  unfold recordWeight_neutral
  rw [ite_eq_right hne]

/-- The residual matrix of a dead tag is zero. -/
theorem r_dead_neutral {t : D.F.Tag} (h : D.F.G t = 0) : D.F.R t = 0 := by
  have hact : actTag C D.graph D.qn (D.tag t) = 0 := by
    ext x y
    rw [← D.G_eq, h]
    simp
  ext p p'
  apply D.F.φ.injective
  rw [D.R_eq, Matrix.zero_apply, map_zero]
  unfold resTag
  rw [ite_eq_right (fun h' => h' hact)]
  rfl

end SymPlGH.Hardness.Ordinary
