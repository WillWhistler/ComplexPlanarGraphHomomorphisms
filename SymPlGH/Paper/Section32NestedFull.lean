module

public import SymPlGH.Paper.Section32CrossingTestFull
public import SymPlGH.Paper.Section32NestedPrintedAdjoinable
public import SymPlGH.Hardness.Ordinary.OrdinaryNecessityClosed

/-!
# Nested partitions for insertable matrices, in full (Lemma 32.7)

Lemma 32.7 with "insertable" as printed (Section 31): the indicators of `X` and of `ann(X)` and
the matrix `Y` are members of an insertable list on indices (`IndexListInsertable`), or, more
generally, matrices insertable together with a palette carrying the edge (`InsertableTogether`).

* `InsertableTogether.nestedSquare`: the pendant square `|v|²` of an insertable matrix is
  insertable (the two paths that define `v` in parallel).
* `crossedTests_together`: Lemma 32.7 for matrices insertable together with a palette, from the
  crossed tests at the level of the problem of `P` (`crossedTestsStatement`), whose insertable
  matrices are those insertable together with the palette.
* `crossedTests_full`: **Lemma 32.7** as printed.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Together

open Matrix SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Channel
open SymPlGH.Hardness.Ordinary.Outer SymPlGH.Hardness.Ordinary.Chart SymPlGH.TwoSorted SymPlGH.Core
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH
open SymPlGH.Paper.Together SymPlGH.Paper.IndexInsertable SymPlGH.Hardness.Ordinary.NoPump
open SymPlGH.GHStatement (Presentation IsTuringHard)
open scoped BigOperators Matrix Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {Pal₀ : ClassPalette P}

/-- **The pendant square of an insertable matrix is insertable**: the two paths that define `v`,
in parallel, are a plane network over the edge and the matrix. -/
theorem InsertableTogether.nestedSquare (hedge : Pal₀.Carries (edgeQbar P))
    {T : Matrix (Fin L.order) (Fin L.order) ℝ} (hT : InsertableTogether L Pal₀ T) :
    InsertableTogether L Pal₀ (nestedSquare L.core T) := by
  obtain ⟨R, hR, hread⟩ := hT
  have hC : ClassTogether L Pal₀ (squareClass L R) := by
    refine ClassTogether.physicalNetwork hedge ![R] (fun i => by fin_cases i; exact hR) ?_
    rw [classPullback_squareClass hread]
    let S := insert (edgeQbar P) (Set.range fun i => classPullback L (![R] i))
    have e : PlanarBinaryGraphValue S (edgeQbar P) := .of_label _ _ (Set.mem_insert _ _)
    have t : PlanarBinaryGraphValue S (classPullback L R) :=
      .of_label _ _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
    have bundle := e.pointwise_pow (L.period - 1)
      (Nat.sub_pos_of_lt L.toPeriodicLift.two_le_period)
    have out := bundle.transpose.mul (e.hadamard t)
    have inn := e.transpose.mul (bundle.hadamard t)
    have key : (fun z y => pathOutQbar L R z y * pathInQbar L R z y) =
        Matrix.of fun z y =>
          ((Matrix.of fun i j => edgeQbar P i j ^ (L.period - 1)).transpose *
            Matrix.of fun i j => edgeQbar P i j * classPullback L R i j) z y *
          ((edgeQbar P).transpose * Matrix.of fun i j =>
            Matrix.of (fun i j => edgeQbar P i j ^ (L.period - 1)) i j * classPullback L R i j) z y := by
      funext z y
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, pathOutQbar, pathInQbar,
        classPullback]
    rw [key]
    exact out.hadamard inn
  obtain ⟨γc, hγc⟩ := exists_qbar_reading (isAlgebraic_scale L)
  let γ : Qbar := (γc ^ (L.period - 1) * γc) ^ 2 * (L.rowSize : Qbar) ^ 2
  have hγ : SymPlGH.Bridge.qbarComplexEmbedding γ =
      (L.scale ^ (L.period - 1) * L.scale) ^ 2 * (L.rowSize : ℂ) ^ 2 := by
    simp only [γ, map_mul, map_pow, hγc, map_natCast]
  have hγ0 : (L.scale ^ (L.period - 1) * L.scale) ^ 2 * (L.rowSize : ℂ) ^ 2 ≠ 0 := by
    have := L.scale_ne_zero
    have : (L.rowSize : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr L.rowSize_pos.ne'
    positivity
  refine ⟨γ⁻¹ • squareClass L R, hC.smul _, fun i j => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hγ, squareClass, paths_image hread,
    classRep_spec, classRep_spec]
  exact inv_mul_cancel_left₀ hγ0 _

/-- The class average of a partition of uniform width with an insertable indicator is
insertable. -/
theorem InsertableTogether.classAverage (X : Setoid (Fin L.order)) (a : ℕ)
    (wX : ClassAverageWidth X a)
    (indX : InsertableTogether L Pal₀ (fun u v : Fin L.order => if X.r u v then (1 : ℝ) else 0)) :
    InsertableTogether L Pal₀ (matrixClassAverage X) := by
  have sm := indX.smul ((a : Qbar)⁻¹) ((a : ℝ)⁻¹) (qbar_natCast_inv a)
  rw [matrixClassAverage_eq X a wX]
  exact sm

/-- **Lemma 32.7 (nested partitions)** for matrices insertable together with a palette `Pal₀`
that carries the edge. -/
theorem crossedTests_together (nonhard : ¬ IsTuringHard P) (L : OrdLift P)
    (Pal₀ : ClassPalette P) (hedge : Pal₀.Carries (edgeQbar P))
    (X : Setoid (Fin L.order)) (a e : ℕ) (T : Matrix (Fin L.order) (Fin L.order) ℝ)
    (wX : ClassAverageWidth X a) (wE : ClassAverageWidth (hadamardColumnDual L.core core_isHadamard X) e)
    (sat : a * e = Fintype.card (Fin L.order)) (incl : X ≤ hadamardColumnDual L.core core_isHadamard X)
    (indX : InsertableTogether L Pal₀ (fun u v : Fin L.order => if X.r u v then (1 : ℝ) else 0))
    (indE : InsertableTogether L Pal₀ (fun u v : Fin L.order =>
      if (hadamardColumnDual L.core core_isHadamard X).r u v then (1 : ℝ) else 0))
    (avT : InsertableTogether L Pal₀ T) (hT : T.IsSymm) (psd : T.PosSemidef) (nn : ∀ i j, 0 ≤ T i j)
    (off : ∀ y y', ¬ X.r y y' → T y y' = 0) :
    (∀ y₀, LocalRankOne (nestedNorm L.core X T y₀)) ∧ LocalRankOne (nestedProfile L.core X T) := by
  have hsym : ∀ i j, L.core i j = L.core j i := fun i j =>
    (congrFun (congrFun L.core_symmetric i) j).symm
  exact crossedTestsStatement P nonhard L.core core_isHadamard hsym (InsertableTogether L Pal₀)
    (InsertableTogether.levelAccess hedge) (fun A c hA => hA.natSmul c) (fun _ _ hA hB => hA.mul hB)
    (fun _ hA => hA.transpose) (fun _ hA => InsertableTogether.nestedSquare hedge hA) X a e T
    (InsertableTogether.classAverage X a wX indX) (InsertableTogether.classAverage _ e wE indE)
    wX wE sat incl avT hT psd nn off

/-- **Lemma 32.7 (nested partitions).** Suppose that the problem of `P` is not #P-hard. Let `X`
be a saturated partition (parts of `a` indices, the parts of `ann(X)` of `e` indices, `a e = m`)
that refines `ann(X)`, such that the indicators of `X` and of `ann(X)` are insertable, and let `T`
be an insertable symmetric matrix on indices with nonnegative entries, positive semidefinite, that
vanishes between different parts of `X` (the two indicators and `T` are members of an insertable
list `Xs`). Then each disc value of `T` and the matrix of the disc vectors of `T` satisfy the
rank-one equation at their nonzero entries. -/
theorem crossedTests_full (nonhard : ¬ IsTuringHard P) (L : OrdLift P)
    (X : Setoid (Fin L.order)) (a e : ℕ) (T : Matrix (Fin L.order) (Fin L.order) ℝ)
    (wX : ClassAverageWidth X a) (wE : ClassAverageWidth (hadamardColumnDual L.core core_isHadamard X) e)
    (sat : a * e = Fintype.card (Fin L.order)) (incl : X ≤ hadamardColumnDual L.core core_isHadamard X)
    {k : ℕ} (Xs : Fin k → Matrix (Fin L.order) (Fin L.order) ℂ) (ins : IndexListInsertable L Xs)
    (iX : Fin k) (hiX : ∀ u v, Xs iX u v = ((if X.r u v then (1 : ℝ) else 0 : ℝ) : ℂ))
    (iE : Fin k) (hiE : ∀ u v, Xs iE u v =
      ((if (hadamardColumnDual L.core core_isHadamard X).r u v then (1 : ℝ) else 0 : ℝ) : ℂ))
    (iT : Fin k) (hiT : ∀ u v, Xs iT u v = (T u v : ℂ))
    (hT : T.IsSymm) (psd : T.PosSemidef) (nn : ∀ i j, 0 ≤ T i j)
    (off : ∀ y y', ¬ X.r y y' → T y y' = 0) :
    (∀ y₀, LocalRankOne (nestedNorm L.core X T y₀)) ∧ LocalRankOne (nestedProfile L.core X T) := by
  obtain ⟨Pal₀, hedge, mem⟩ := exists_palette_of_indexListInsertable ins
  exact crossedTests_together nonhard L Pal₀ hedge X a e T wX wE sat incl (mem iX _ hiX)
    (mem iE _ hiE) (mem iT T hiT) hT psd nn off

/-- **Lemma 32.7 (nested partitions).** The printed statement: `SymPlGH.Paper.Together.crossedTests_full`. -/
alias _root_.SymPlGH.Paper.NestedPrinted.crossedTests_printed := SymPlGH.Paper.Together.crossedTests_full

end SymPlGH.Paper.Together
