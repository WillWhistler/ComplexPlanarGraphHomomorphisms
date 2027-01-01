module

public import SymPlGH.Paper.Section20MinimumNormalize
public import SymPlGH.Problem.EdgeScaledFiniteQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedSingleResidueEdgeScale

/-!
# Exact presentations with the minimum norm convention of Lemma 20.4

The ratio of the two normalisations belongs to the coefficient field:
each reference magnitude is positive rational by the profile law. Multiply
the finite lift by the reciprocal of the ratio. The resulting presentation
agrees entry by entry with the printed table after renumbering the copies.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Magnitudes

open PlanarCounting.Statement

/-- The inverse of a positive rational scale, in the original coefficient field. -/
def undoScale (F : ExactFieldPresentation) {c : ℝ} (hc : ∃ z : ℚ, 0 < z ∧ c = z) : F.K :=
  ((Classical.choose hc : ℚ) : F.K)⁻¹

theorem undoScale_spec (F : ExactFieldPresentation) {c : ℝ} (hc : ∃ z : ℚ, 0 < z ∧ c = z) :
    F.complexEmbedding (undoScale F hc) * (c : ℂ) = 1 := by
  have hn : ((Classical.choose hc : ℚ) : ℂ) ≠ 0 := by
    exact_mod_cast (Classical.choose_spec hc).1.ne'
  rw [undoScale, map_inv₀, map_ratCast]
  have he : (c : ℂ) = ((Classical.choose hc : ℚ) : ℂ) := by
    exact (congrArg Complex.ofReal (Classical.choose_spec hc).2).trans (Complex.ofReal_ratCast _)
  rw [he, inv_mul_cancel₀ hn]

theorem undoScale_cancel (F : ExactFieldPresentation) {c : ℝ} (hc : ∃ z : ℚ, 0 < z ∧ c = z)
    {x y : ℂ} (h : x = (c : ℂ) * y) : F.complexEmbedding (undoScale F hc) * x = y := by
  rw [h, ← mul_assoc, undoScale_spec, one_mul]

theorem undoScale_ne_zero (F : ExactFieldPresentation) {c : ℝ} (hc : ∃ z : ℚ, 0 < z ∧ c = z) :
    undoScale F hc ≠ 0 := by
  intro h
  have e := undoScale_spec F hc
  rw [h, map_zero, zero_mul] at e
  exact zero_ne_one e

end SymPlGH.Paper.Magnitudes

namespace SymPlGH.Structure.OrdinaryLift.Input

open SymPlGH.Paper.Magnitudes SymPlGH.GHStatement SymPlGH.Assembly PlanarCounting.Statement
open scoped BigOperators

variable {q : ℕ} (I : Input q)

theorem referenceScale_rational : ∃ z : ℚ, 0 < z ∧ I.referenceScale = z := by
  obtain ⟨z, hz, he⟩ := magnitude_rational I.positive I.positive I.specialized I.pass.1 I.ostar
  exact ⟨z * z, mul_pos hz hz, by unfold referenceScale; rw [he, Rat.cast_mul]⟩

variable {n : ℝ → ℕ} (adm : Admissible I.A n)

/-- The exact presentation of the printed ordinary block without magnitudes. -/
abbrev minimumLift :=
  (I.printedLift adm).edgeScale (undoScale I.P.field I.referenceScale_rational)

/-- Equality with the printed block up to the numbering of the copies. -/
theorem minimumLift_entry :
    ∃ e : Fin (EdgeProblem.ordinary (I.minimumLift adm)).rows ≃ Fin (Fintype.card (Copies I.A n)),
      ∀ i j, (EdgeProblem.ordinary (I.minimumLift adm)).entry i j =
        symmetricWithoutMagnitudes I.A n (e i) (e j) := by
  obtain ⟨e, he⟩ := I.printedLift_entry adm
  refine ⟨e, fun i j => ?_⟩
  change I.P.field.complexEmbedding
    (undoScale I.P.field I.referenceScale_rational * (I.printedLift adm).interaction.table i j) = _
  rw [map_mul]
  exact undoScale_cancel I.P.field I.referenceScale_rational (he i j)

theorem minimumLift_value {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (a : ℕ) (G : MultiGraph V E) :
    graphValue (raisedTable a (EdgeProblem.ordinary (I.minimumLift adm)).entry) G =
      graphValue (raisedTable a (symmetricWithoutMagnitudes I.A n)) G := by
  obtain ⟨e, he⟩ := I.minimumLift_entry adm
  simpa only [Complex.ofReal_one, one_pow, one_mul] using
    (graphValue_raised_relabel (B := symmetricWithoutMagnitudes I.A n)
      (A := (EdgeProblem.ordinary (I.minimumLift adm)).entry) e zero_lt_one
      (fun i j => by rw [Complex.ofReal_one, one_mul]; exact he i j) a G)

/-- Lemma 20.4, on every multigraph with the exact minimum-normalised lift. -/
theorem minimumLift_value_formula {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (a : ℕ) (G : MultiGraph V E) :
    graphValue (raisedTable a I.A) G =
      (∏ v, localFactorRaised I.A n a (graphDegree G v)) *
        graphValue (raisedTable a (EdgeProblem.ordinary (I.minimumLift adm)).entry) G := by
  rw [I.minimumLift_value]
  exact graphValue_raised_eq_prod I.positive I.specialized I.a_symm I.pass.1 adm a G

end SymPlGH.Structure.OrdinaryLift.Input

namespace SymPlGH.Structure.SortedLift.Input

open SymPlGH.Paper.Magnitudes SymPlGH.GHStatement SymPlGH.Assembly PlanarCounting.Statement
open scoped BigOperators

variable {l r : ℕ} (I : Input l r)

theorem referenceScale_rational : ∃ z : ℚ, 0 < z ∧ I.referenceScale = z := by
  obtain ⟨z, hz, he⟩ := magnitude_rational I.posL I.posR I.rows.specialized I.rows.law I.rows.ostar
  obtain ⟨w, hw, hf⟩ := magnitude_rational I.posR I.posL I.cols.specialized I.cols.law I.cols.ostar
  exact ⟨z * w, mul_pos hz hw, by unfold referenceScale; rw [he, hf, Rat.cast_mul]⟩

variable (n n' : ℝ → ℕ)

/-- Exact two-sided presentation with minimum normalisation on each shore. -/
abbrev minimumPres :=
  (I.liftPresWith (I.rows.printedMultiplicity n) (I.cols.printedMultiplicity n')).edgeScaled
    (undoScale I.F I.referenceScale_rational)

/-- The edge problem of the same minimum-normalised block. -/
abbrev minimumLift := EdgeProblem.sorted I.F (I.minimumPres n n').block

theorem minimumLift_entry :
    ∃ (e : Fin (I.minimumLift n n').rows ≃ Fin (Fintype.card (Copies I.rows.A n)))
      (f : Fin (I.minimumLift n n').cols ≃ Fin (Fintype.card (Copies I.cols.A n'))),
      ∀ i j, (I.minimumLift n n').entry i j =
        withoutMagnitudes I.rows.A n n' (e i) (f j) := by
  obtain ⟨e, f, he⟩ := I.printedLift_entry n n'
  refine ⟨e, f, fun i j => ?_⟩
  change I.F.complexEmbedding (undoScale I.F I.referenceScale_rational *
    (show I.F.K from (I.liftPresWith (I.rows.printedMultiplicity n) (I.cols.printedMultiplicity n')).block i j)) = _
  rw [map_mul]
  exact undoScale_cancel I.F I.referenceScale_rational (he i j)

theorem minimumLift_value {V W E : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] [Fintype E] (a : ℕ) (left : E → V) (right : E → W) :
    bipartiteValue (raisedTable a (I.minimumLift n n').entry) left right =
      bipartiteValue (raisedTable a (withoutMagnitudes I.rows.A n n')) left right := by
  obtain ⟨e, f, he⟩ := I.minimumLift_entry n n'
  simpa only [Complex.ofReal_one, one_pow, one_mul] using
    (bipartiteValue_raised_relabel (B := withoutMagnitudes I.rows.A n n')
      (A := (I.minimumLift n n').entry) e f zero_lt_one
      (fun i j => by rw [Complex.ofReal_one, one_mul]; exact he i j) a left right)

/-- Lemma 20.4, with the exact two-sided minimum-normalised lift. -/
theorem minimumLift_value_formula {V W E : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] [Fintype E] (adm : Admissible I.rows.A n) (adm' : Admissible I.cols.A n')
    (a : ℕ) (left : E → V) (right : E → W) :
    bipartiteValue (raisedTable a I.rows.A) left right =
      (∏ v, localFactorRaised I.rows.A n a (degree left v)) *
        (∏ w, localFactorRaised I.cols.A n' a (degree right w)) *
          bipartiteValue (raisedTable a (I.minimumLift n n').entry) left right := by
  rw [I.minimumLift_value]
  exact bipartiteValue_raised_eq_prod I.posL I.posR I.rows.specialized I.rows.law I.cols.law
    adm adm' a left right

end SymPlGH.Structure.SortedLift.Input
