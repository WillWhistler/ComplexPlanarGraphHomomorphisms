module

public import SymPlGH.Bridge.XZZExplicitPhysicalEndpointRows
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3PhysicalValue

/-!
# The literal XZZ histogram in the paid coefficient order

The two degree constraints on the doubled-polygon histogram give
unique positions in the explicit degree-three column lists. This
module identifies the selected positions with the source cover
condition, before the oracle answer grid is attached.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.XZZ
open Matrix
open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open scoped BigOperators

variable {V E : Type} [Fintype E] [DecidableEq (Dart E)]
    {G : MultiGraph V E}

/-- The cycle histogram's first two exponents, with its total degree
certified by the literal polygon edge count. -/
noncomputable def xzzCycleHistogramDegreeIndex
    (R : RotationRows G) (τ : Dart (E × Fin 2) → Bool) :
    DegreeThreeIndex (4 * Fintype.card E) := by
  have hsum :
      caiFuXZZCycleStateCount R τ 0 +
      caiFuXZZCycleStateCount R τ 1 +
      caiFuXZZCycleStateCount R τ 2 =
        4 * Fintype.card E := by
    simpa [Fin.sum_univ_three] using
      caiFuXZZ_cycleCounts_total R τ
  refine ⟨(⟨caiFuXZZCycleStateCount R τ 0, by omega⟩,
    ⟨caiFuXZZCycleStateCount R τ 1, by omega⟩), ?_⟩
  dsimp
  omega

/-- The doubled cross-edge histogram's first two exponents. -/
noncomputable def xzzCrossHistogramDegreeIndex
    (R : RotationRows G) (τ : Dart (E × Fin 2) → Bool) :
    DegreeThreeIndex (2 * Fintype.card E) := by
  have hsum :
      caiFuXZZCrossStateCount R τ 0 +
      caiFuXZZCrossStateCount R τ 1 +
      caiFuXZZCrossStateCount R τ 2 =
        2 * Fintype.card E := by
    simpa [Fin.sum_univ_three] using
      caiFuXZZ_crossCounts_total R τ
  refine ⟨(⟨caiFuXZZCrossStateCount R τ 0, by omega⟩,
    ⟨caiFuXZZCrossStateCount R τ 1, by omega⟩), ?_⟩
  dsimp
  omega

/-- Flat row-major coefficient position of one concrete assignment. -/
noncomputable def xzzExplicitHistogramIndex
    (R : RotationRows G) (τ : Dart (E × Fin 2) → Bool) :
    Fin ((explicitDegreeThreeIndices (4 * Fintype.card E)).length *
      (explicitDegreeThreeIndices (2 * Fintype.card E)).length) :=
  finProdFinEquiv
    ((explicitDegreeThreeEquiv _).symm
        (xzzCycleHistogramDegreeIndex R τ),
      (explicitDegreeThreeEquiv _).symm
        (xzzCrossHistogramDegreeIndex R τ))

/-- The histogram index of a selection is a selected coefficient index exactly when the selection
    satisfies the coefficient condition. -/
theorem xzzExplicitHistogramIndex_selected_iff
    (R : RotationRows G) (τ : Dart (E × Fin 2) → Bool) :
    xzzExplicitHistogramIndex R τ ∈
      explicitSelectedCoefficientIndices
        (4 * Fintype.card E) (2 * Fintype.card E) ↔
      caiFuXZZCycleStateCount R τ 1 = 0 ∧
        caiFuXZZCrossStateCount R τ 0 = 0 := by
  rw [mem_explicitSelectedCoefficientIndices_iff]
  simp [xzzExplicitHistogramIndex,
    xzzCycleHistogramDegreeIndex,
    xzzCrossHistogramDegreeIndex]

/-- Number of literal doubled-polygon assignments in one printed
coefficient position. -/
noncomputable def xzzExplicitHistogramCoefficientNat
    (R : RotationRows G)
    (index : Fin ((explicitDegreeThreeIndices
        (4 * Fintype.card E)).length *
      (explicitDegreeThreeIndices
        (2 * Fintype.card E)).length)) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun τ : Dart (E × Fin 2) → Bool =>
      xzzExplicitHistogramIndex R τ = index)).card

private theorem sum_map_eq_sum_toFinset
    {α : Type*} [DecidableEq α]
    (l : List α) (h : l.Nodup) (f : α → ℕ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
      simp [Finset.sum_insert, hx, ih hxs]

private theorem selected_fiber_sum
    {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (g : α → β) (selected : List β) (h : selected.Nodup) :
    (selected.map fun index =>
      (Finset.univ.filter (fun a : α => g a = index)).card).sum =
      (Finset.univ.filter (fun a : α => g a ∈ selected)).card := by
  rw [sum_map_eq_sum_toFinset selected h]
  simpa only [List.mem_toFinset] using
    (Finset.sum_card_fiberwise_eq_card_filter
      (s := Finset.univ) (t := selected.toFinset) (g := g))

private theorem weighted_fiber_sum
    {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (g : α → β) (weight : β → ℚ) :
    (∑ index : β,
      weight index *
        ((Finset.univ.filter (fun a : α => g a = index)).card : ℚ)) =
      ∑ a : α, weight (g a) := by
  classical
  have h := Finset.sum_fiberwise_of_maps_to'
    (s := Finset.univ) (t := Finset.univ) (g := g)
    (by simp) weight
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm]
    using h

/-- The entire selected coefficient sum is exactly the public source
vertex-cover count, before casting it into the rational solver field. -/
theorem xzzExplicitSelectedHistogramSum_eq_sourceCovers
    [Fintype V] [DecidableEq E]
    (R : RotationRows G)
    (hincident : ∀ v : V, ∃ a : Dart E, (G.dartPair a).1 = v) :
    ((explicitSelectedCoefficientIndices
        (4 * Fintype.card E) (2 * Fintype.card E)).map
      (fun index => (Finset.univ.filter
        (fun τ : Dart (E × Fin 2) → Bool =>
          xzzExplicitHistogramIndex R τ = index)).card)).sum =
      Nat.card {cover : Finset V // ∀ e : E,
        G.src e ∈ cover ∨ G.dst e ∈ cover} := by
  classical
  let selected := explicitSelectedCoefficientIndices
    (4 * Fintype.card E) (2 * Fintype.card E)
  have hsum := selected_fiber_sum
    (xzzExplicitHistogramIndex R) selected
    (explicitSelectedCoefficientIndices_nodup _ _)
  calc
    (selected.map (fun index => (Finset.univ.filter
        (fun τ : Dart (E × Fin 2) → Bool =>
          xzzExplicitHistogramIndex R τ = index)).card)).sum =
        (Finset.univ.filter
          (fun τ : Dart (E × Fin 2) → Bool =>
            xzzExplicitHistogramIndex R τ ∈ selected)).card := hsum
    _ = Nat.card {τ : Dart (E × Fin 2) → Bool //
          caiFuXZZCycleStateCount R τ 1 = 0 ∧
            caiFuXZZCrossStateCount R τ 0 = 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      apply congrArg Finset.card
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact xzzExplicitHistogramIndex_selected_iff R τ
    _ = Nat.card {cover : Finset V // ∀ e : E,
          G.src e ∈ cover ∨ G.dst e ∈ cover} :=
      caiFuXZZ_selectedHistogram_card_eq_finsetCovers R hincident

/-- The coefficient vector in the rational field used by the paid
two-grid solver. -/
noncomputable def xzzExplicitHistogramCoefficientRat
    (R : RotationRows G)
    (index : Fin ((explicitDegreeThreeIndices
        (4 * Fintype.card E)).length *
      (explicitDegreeThreeIndices
        (2 * Fintype.card E)).length)) : ℚ :=
  xzzExplicitHistogramCoefficientNat R index

/-- A histogram coefficient counts the selections with that histogram. -/
theorem xzzExplicitHistogramCoefficientRat_eq_filterCard
    [DecidableEq E] (R : RotationRows G)
    (index : Fin ((explicitDegreeThreeIndices
        (4 * Fintype.card E)).length *
      (explicitDegreeThreeIndices
        (2 * Fintype.card E)).length)) :
    xzzExplicitHistogramCoefficientRat R index =
      ((Finset.univ.filter
        (fun τ : Dart (E × Fin 2) → Bool =>
          xzzExplicitHistogramIndex R τ = index)).card : ℚ) := by
  classical
  simp only [xzzExplicitHistogramCoefficientRat,
    xzzExplicitHistogramCoefficientNat]
  congr 1
  congr 1
  ext τ
  simp

/-- Every row of the explicit two-grid matrix acting on the literal
fiber-count vector is the sum of the row weight over all assignments. -/
theorem xzzExplicitGridRow_eq_assignmentSum
    [DecidableEq E]
    (R : RotationRows G)
    (row : Fin ((explicitDegreeThreeIndices
        (4 * Fintype.card E)).length *
      (explicitDegreeThreeIndices
        (2 * Fintype.card E)).length)) :
    let matrix := xzzRationalKroneckerFlatMatrix
      (explicitPhysicalEndpointRatMatrix (4 * Fintype.card E))
      (explicitPhysicalEndpointRatMatrix (2 * Fintype.card E))
    (matrix *ᵥ (fun index =>
      ((Finset.univ.filter
        (fun τ : Dart (E × Fin 2) → Bool =>
          xzzExplicitHistogramIndex R τ = index)).card : ℚ))) row =
      ∑ τ : Dart (E × Fin 2) → Bool,
        matrix row (xzzExplicitHistogramIndex R τ) := by
  classical
  intro matrix
  simpa only [Matrix.mulVec, dotProduct] using
    (weighted_fiber_sum (xzzExplicitHistogramIndex R)
      (fun index => matrix row index))

/-- The matrix entry at a concrete assignment's coefficient position
is its six-count block monomial. -/
theorem xzzExplicitGridEntry_eq_histogramMonomial
    (R : RotationRows G) (τ : Dart (E × Fin 2) → Bool)
    (cycleRow : Fin (explicitDegreeThreeIndices
        (4 * Fintype.card E)).length)
    (crossRow : Fin (explicitDegreeThreeIndices
        (2 * Fintype.card E)).length) :
    xzzRationalKroneckerFlatMatrix
        (explicitPhysicalEndpointRatMatrix (4 * Fintype.card E))
        (explicitPhysicalEndpointRatMatrix (2 * Fintype.card E))
        (finProdFinEquiv (cycleRow, crossRow))
        (xzzExplicitHistogramIndex R τ) =
      caiFuXZZHistogramMonomial (caiFuXZZHistogramKey R τ)
        (xzzCappedTransfer (cycleRow.val + 1))
        (xzzCappedTransfer (crossRow.val + 1)) := by
  have hcycle :
      4 * Fintype.card E - caiFuXZZCycleStateCount R τ 0 -
        caiFuXZZCycleStateCount R τ 1 =
        caiFuXZZCycleStateCount R τ 2 := by
    have hsum := caiFuXZZ_cycleCounts_total R τ
    simp only [Fin.sum_univ_three] at hsum
    omega
  have hcross :
      2 * Fintype.card E - caiFuXZZCrossStateCount R τ 0 -
        caiFuXZZCrossStateCount R τ 1 =
        caiFuXZZCrossStateCount R τ 2 := by
    have hsum := caiFuXZZ_crossCounts_total R τ
    simp only [Fin.sum_univ_three] at hsum
    omega
  unfold xzzExplicitHistogramIndex
  rw [xzzRationalKroneckerFlatMatrix_apply_pair]
  simp [explicitPhysicalEndpointRatMatrix,
    explicitDegreeThreeMonomialEquiv,
    degreeThreeIndexToMonomial,
    xzzCycleHistogramDegreeIndex,
    xzzCrossHistogramDegreeIndex,
    caiFuXZZHistogramMonomial,
    caiFuXZZHistogramKey, Fin.prod_univ_three,
    hcycle, hcross]

/-- The exact rational answer at each printed pair of cap lengths is
one row of the explicit interpolation system. -/
theorem xzzFig3ReplacedGraph_coverCount_eq_explicitGridRow
    [Fintype V] [DecidableEq E]
    (R : RotationRows G)
    (cycleRow : Fin (explicitDegreeThreeIndices
        (4 * Fintype.card E)).length)
    (crossRow : Fin (explicitDegreeThreeIndices
        (2 * Fintype.card E)).length) :
    let matrix := xzzRationalKroneckerFlatMatrix
      (explicitPhysicalEndpointRatMatrix (4 * Fintype.card E))
      (explicitPhysicalEndpointRatMatrix (2 * Fintype.card E))
    (Nat.card {selected // XzzGraphCover
      (xzzFig3ReplacedGraph R cycleRow.val crossRow.val) selected} : ℚ) =
      (matrix *ᵥ (fun index =>
        ((Finset.univ.filter
          (fun τ : Dart (E × Fin 2) → Bool =>
            xzzExplicitHistogramIndex R τ = index)).card : ℚ)))
        (finProdFinEquiv (cycleRow, crossRow)) := by
  classical
  intro matrix
  have hrow := xzzExplicitGridRow_eq_assignmentSum R
    (finProdFinEquiv (cycleRow, crossRow))
  have hpartition :=
    caiFuXZZBlockPartition_eq_histogramSum
      (K := ℚ) R
      (xzzCappedTransfer (cycleRow.val + 1))
      (xzzCappedTransfer (crossRow.val + 1))
  calc
    (Nat.card {selected // XzzGraphCover
        (xzzFig3ReplacedGraph R cycleRow.val crossRow.val)
          selected} : ℚ) =
      ∑ key ∈ Finset.univ.image (caiFuXZZHistogramKey R),
        (Finset.univ.filter
          (fun τ : Dart (E × Fin 2) → Bool =>
            caiFuXZZHistogramKey R τ = key)).card •
          caiFuXZZHistogramMonomial key
            (xzzCappedTransfer (cycleRow.val + 1))
            (xzzCappedTransfer (crossRow.val + 1)) :=
      xzzFig3ReplacedGraph_coverCount_eq_rationalHistogram
        R cycleRow.val crossRow.val
    _ = ∑ τ : Dart (E × Fin 2) → Bool,
          caiFuXZZHistogramMonomial
            (caiFuXZZHistogramKey R τ)
            (xzzCappedTransfer (cycleRow.val + 1))
            (xzzCappedTransfer (crossRow.val + 1)) := by
      rw [← hpartition]
      apply Finset.sum_congr rfl
      intro τ _
      simpa [caiFuXZZHistogramMonomial,
        caiFuXZZHistogramKey] using
        (caiFuXZZBlockWeight_eq_histogram R τ
          (xzzCappedTransfer (cycleRow.val + 1))
          (xzzCappedTransfer (crossRow.val + 1)))
    _ = ∑ τ : Dart (E × Fin 2) → Bool,
          matrix (finProdFinEquiv (cycleRow, crossRow))
            (xzzExplicitHistogramIndex R τ) := by
      apply Finset.sum_congr rfl
      intro τ _
      exact (xzzExplicitGridEntry_eq_histogramMonomial
        R τ cycleRow crossRow).symm
    _ = (matrix *ᵥ (fun index =>
        ((Finset.univ.filter
          (fun τ : Dart (E × Fin 2) → Bool =>
            xzzExplicitHistogramIndex R τ = index)).card : ℚ)))
        (finProdFinEquiv (cycleRow, crossRow)) := hrow.symm

/-- Rational form of the selected histogram sum; this is the exact
readout type of the paid interpolation solver. -/
theorem xzzExplicitSelectedHistogramRatSum_eq_sourceCovers
    [Fintype V] [DecidableEq E]
    (R : RotationRows G)
    (hincident : ∀ v : V, ∃ a : Dart E, (G.dartPair a).1 = v) :
    ((explicitSelectedCoefficientIndices
        (4 * Fintype.card E) (2 * Fintype.card E)).map
      (fun index => ((Finset.univ.filter
        (fun τ : Dart (E × Fin 2) → Bool =>
          xzzExplicitHistogramIndex R τ = index)).card : ℚ))).sum =
      (Nat.card {cover : Finset V // ∀ e : E,
        G.src e ∈ cover ∨ G.dst e ∈ cover} : ℚ) := by
  have h := xzzExplicitSelectedHistogramSum_eq_sourceCovers
    R hincident
  have hcast := congrArg (fun value : ℕ => (value : ℚ)) h
  calc
    ((explicitSelectedCoefficientIndices
        (4 * Fintype.card E) (2 * Fintype.card E)).map
      (fun index => ((Finset.univ.filter
        (fun τ : Dart (E × Fin 2) → Bool =>
          xzzExplicitHistogramIndex R τ = index)).card : ℚ))).sum =
      (((explicitSelectedCoefficientIndices
        (4 * Fintype.card E) (2 * Fintype.card E)).map
        (fun index => (Finset.univ.filter
          (fun τ : Dart (E × Fin 2) → Bool =>
            xzzExplicitHistogramIndex R τ = index)).card)).sum : ℚ) := by
      rw [Nat.cast_list_sum]
      simp only [List.map_map, Function.comp_def]
    _ = _ := hcast

/-- The selected histogram coefficients sum to the number of vertex covers of the source. -/
theorem xzzExplicitSelectedCoefficientRatSum_eq_sourceCovers
    [Fintype V] [DecidableEq E]
    (R : RotationRows G)
    (hincident : ∀ v : V, ∃ a : Dart E, (G.dartPair a).1 = v) :
    ((explicitSelectedCoefficientIndices
        (4 * Fintype.card E) (2 * Fintype.card E)).map
      (xzzExplicitHistogramCoefficientRat R)).sum =
      (Nat.card {cover : Finset V // ∀ e : E,
        G.src e ∈ cover ∨ G.dst e ∈ cover} : ℚ) := by
  have hfun : xzzExplicitHistogramCoefficientRat R =
      (fun index => ((Finset.univ.filter
        (fun τ : Dart (E × Fin 2) → Bool =>
          xzzExplicitHistogramIndex R τ = index)).card : ℚ)) := by
    funext index
    exact xzzExplicitHistogramCoefficientRat_eq_filterCard R index
  rw [hfun]
  exact xzzExplicitSelectedHistogramRatSum_eq_sourceCovers
    R hincident

/-- Oracle answers ordered by the explicit physical cycle/cross grid. -/
noncomputable def xzzExplicitGraphAnswers
    [Fintype V] [DecidableEq E] (R : RotationRows G) : List ℚ :=
  List.ofFn fun row : Fin
    ((explicitDegreeThreeIndices (4 * Fintype.card E)).length *
      (explicitDegreeThreeIndices (2 * Fintype.card E)).length) =>
    let pair := finProdFinEquiv.symm row
    (Nat.card {selected // XzzGraphCover
      (xzzFig3ReplacedGraph R pair.1.val pair.2.val) selected} : ℚ)

/-- The complete list of actual graph-query values is the right-hand
side of the paid two-grid linear system. -/
theorem xzzExplicitGraphAnswers_eq_matrixVector
    [Fintype V] [DecidableEq E] (R : RotationRows G) :
    let matrix := xzzRationalKroneckerFlatMatrix
      (explicitPhysicalEndpointRatMatrix (4 * Fintype.card E))
      (explicitPhysicalEndpointRatMatrix (2 * Fintype.card E))
    xzzExplicitGraphAnswers R =
      List.ofFn (matrix *ᵥ xzzExplicitHistogramCoefficientRat R) := by
  classical
  intro matrix
  unfold xzzExplicitGraphAnswers
  apply List.ofFn_inj.mpr
  funext row
  let pair := finProdFinEquiv.symm row
  have hrow : finProdFinEquiv (pair.1, pair.2) = row :=
    finProdFinEquiv.apply_symm_apply row
  have h := xzzFig3ReplacedGraph_coverCount_eq_explicitGridRow
    R pair.1 pair.2
  have hcoeff :
      (fun index => ((Finset.univ.filter
        (fun τ : Dart (E × Fin 2) → Bool =>
          xzzExplicitHistogramIndex R τ = index)).card : ℚ)) =
        xzzExplicitHistogramCoefficientRat R := by
    funext index
    exact (xzzExplicitHistogramCoefficientRat_eq_filterCard
      R index).symm
  rw [hcoeff, hrow] at h
  exact h

/-- The query data supplied to the paid readout: explicit exponent
columns, physical cap rows, and actual replaced-graph answers. -/
noncomputable def xzzExplicitPhysicalQueryData
    [Fintype V] [DecidableEq E] (R : RotationRows G) :=
  (((List.ofFn (xzzExplicitExponentWords (4 * Fintype.card E)),
      List.ofFn (xzzExplicitCapTriple (4 * Fintype.card E))),
    (List.ofFn (xzzExplicitExponentWords (2 * Fintype.card E)),
      List.ofFn (xzzExplicitCapTriple (2 * Fintype.card E)))),
    xzzExplicitGraphAnswers R)

/-- The physical query data is the explicit grid data. -/
theorem xzzExplicitPhysicalQueryData_eq_gridData
    [Fintype V] [DecidableEq E] (R : RotationRows G) :
    xzzExplicitPhysicalQueryData R =
      xzzExplicitGridData
        (4 * Fintype.card E) (2 * Fintype.card E)
        (xzzExplicitHistogramCoefficientRat R) := by
  simp only [xzzExplicitPhysicalQueryData, xzzExplicitGridData]
  rw [xzzExplicitGraphAnswers_eq_matrixVector R]

/-- With actual graph answers in the printed order, the paid
interpolation and selected-sum program returns the original
vertex-cover count. Generating those query instances and collecting their
answers is paid by the graph-word printer. -/
theorem xzzExplicitPhysicalSelectedSumProgram_eq_sourceCovers
    [Fintype V] [DecidableEq E]
    (R : RotationRows G)
    (hincident : ∀ v : V, ∃ a : Dart E, (G.dartPair a).1 = v) :
    xzzPhysicalSelectedCoefficientSumProgram.run
      ((explicitSelectedCoefficientIndices
        (4 * Fintype.card E) (2 * Fintype.card E)).map Fin.val,
        xzzExplicitPhysicalQueryData R) =
      (Nat.card {cover : Finset V // ∀ e : E,
        G.src e ∈ cover ∨ G.dst e ∈ cover} : ℚ) := by
  rw [xzzExplicitPhysicalQueryData_eq_gridData]
  exact (xzzExplicitSelectedCoefficientSumProgram_correct
    (4 * Fintype.card E) (2 * Fintype.card E)
    (xzzExplicitHistogramCoefficientRat R)).trans
      (xzzExplicitSelectedCoefficientRatSum_eq_sourceCovers
        R hincident)

end SymPlGH.Bridge
