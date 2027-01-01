module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZDoublePolygon

/-!
# XZZ cycle and cross-edge state histograms

The first graph of Xia–Zhang–Zhao Section 3.1 has two disjoint edge
classes: cycle edges and doubled cross edges. A symmetric two-terminal
block assigns one weight to each of the endpoint-selection counts
zero, one, and two. The six-count histogram below is the exact finite
product grouping used before their two-dimensional interpolation.
-/

@[expose] public section

namespace SymPlGH.Bridge

noncomputable section

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization

variable {V E : Type} [DecidableEq (Dart E)]
variable {K : Type*}
variable {G : MultiGraph V E}

/-- Selection count of two terminal bits, with the one-selected case
identifying the two symmetric orders. -/
def caiFuXZZEdgeState (first second : Bool) : Fin 3 :=
  ⟨first.toNat + second.toNat, by cases first <;> cases second <;> decide⟩

/-- An edge with no selected endpoint has state `0`. -/
@[simp] theorem caiFuXZZEdgeState_false_false :
    caiFuXZZEdgeState false false = 0 := rfl

/-- An edge with only its first endpoint selected has state `1`. -/
@[simp] theorem caiFuXZZEdgeState_true_false :
    caiFuXZZEdgeState true false = 1 := rfl

/-- An edge with only its second endpoint selected has state `1`. -/
@[simp] theorem caiFuXZZEdgeState_false_true :
    caiFuXZZEdgeState false true = 1 := rfl

/-- An edge with both endpoints selected has state `2`. -/
@[simp] theorem caiFuXZZEdgeState_true_true :
    caiFuXZZEdgeState true true = 2 := rfl

/-- An edge has state `1` exactly when its endpoints differ. -/
theorem caiFuXZZEdgeState_eq_one_iff (first second : Bool) :
    caiFuXZZEdgeState first second = 1 ↔ first ≠ second := by
  cases first <;> cases second <;> decide

/-- An edge has nonzero state exactly when one of its endpoints is selected. -/
theorem caiFuXZZEdgeState_ne_zero_iff (first second : Bool) :
    caiFuXZZEdgeState first second ≠ 0 ↔
      first = true ∨ second = true := by
  cases first <;> cases second <;> decide

/-- The state of a cycle edge under a colouring. -/
def caiFuXZZCycleEdgeState (R : RotationRows G)
    (τ : Dart (E × Fin 2) → Bool) (a : Dart (E × Fin 2)) : Fin 3 :=
  caiFuXZZEdgeState
    (τ ((caiFuXZZDoublePolygon (G := G) R).src (.inr a)))
    (τ ((caiFuXZZDoublePolygon (G := G) R).dst (.inr a)))

/-- The state of a cross edge under a colouring. -/
def caiFuXZZCrossEdgeState (R : RotationRows G)
    (τ : Dart (E × Fin 2) → Bool) (e : E × Fin 2) : Fin 3 :=
  caiFuXZZEdgeState
    (τ ((caiFuXZZDoublePolygon (G := G) R).src (.inl e)))
    (τ ((caiFuXZZDoublePolygon (G := G) R).dst (.inl e)))

/-- The number of cycle edges in a given state. -/
noncomputable def caiFuXZZCycleStateCount [Fintype E]
    (R : RotationRows G) (τ : Dart (E × Fin 2) → Bool)
    (state : Fin 3) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun a : Dart (E × Fin 2) =>
      caiFuXZZCycleEdgeState R τ a = state)).card

/-- The number of cross edges in a given state. -/
noncomputable def caiFuXZZCrossStateCount [Fintype E]
    (R : RotationRows G) (τ : Dart (E × Fin 2) → Bool)
    (state : Fin 3) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun e : E × Fin 2 =>
      caiFuXZZCrossEdgeState R τ e = state)).card

/-- The cycle state counts of a dart labelling sum to four times the number of edges. -/
theorem caiFuXZZ_cycleCounts_total [Fintype E]
    (R : RotationRows G) (τ : Dart (E × Fin 2) → Bool) :
    (∑ state : Fin 3, caiFuXZZCycleStateCount R τ state) =
      4 * Fintype.card E := by
  classical
  unfold caiFuXZZCycleStateCount
  calc
    (∑ state : Fin 3,
        (Finset.univ.filter
          (fun a : Dart (E × Fin 2) =>
            caiFuXZZCycleEdgeState R τ a = state)).card) =
        Fintype.card (Dart (E × Fin 2)) := by
          simpa using (Finset.sum_card_fiberwise_eq_card_filter
            (s := Finset.univ) (t := Finset.univ)
            (g := caiFuXZZCycleEdgeState R τ))
    _ = _ := caiFuXZZDoublePolygon_vertex_card

/-- The cross state counts of a dart labelling sum to twice the number of edges. -/
theorem caiFuXZZ_crossCounts_total [Fintype E]
    (R : RotationRows G) (τ : Dart (E × Fin 2) → Bool) :
    (∑ state : Fin 3, caiFuXZZCrossStateCount R τ state) =
      2 * Fintype.card E := by
  classical
  unfold caiFuXZZCrossStateCount
  calc
    (∑ state : Fin 3,
        (Finset.univ.filter
          (fun e : E × Fin 2 =>
            caiFuXZZCrossEdgeState R τ e = state)).card) =
        Fintype.card (E × Fin 2) := by
          simpa using (Finset.sum_card_fiberwise_eq_card_filter
            (s := Finset.univ) (t := Finset.univ)
            (g := caiFuXZZCrossEdgeState R τ))
    _ = _ := by simp [Fintype.card_prod, Nat.mul_comm]

/-- The cycle-edge middle category vanishes exactly when every
polygon edge has equal selected endpoint bits. -/
theorem caiFuXZZ_cycleMiddle_zero_iff [Fintype E]
    (R : RotationRows G) (τ : Dart (E × Fin 2) → Bool) :
    caiFuXZZCycleStateCount R τ 1 = 0 ↔
      ∀ a, τ ((caiFuXZZDoublePolygon R).src (.inr a)) =
        τ ((caiFuXZZDoublePolygon R).dst (.inr a)) := by
  classical
  simp [caiFuXZZCycleStateCount, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, caiFuXZZCycleEdgeState,
    caiFuXZZEdgeState_eq_one_iff]

/-- The cross-edge zero category vanishes exactly when every doubled
external edge is covered. -/
theorem caiFuXZZ_crossZero_zero_iff [Fintype E]
    (R : RotationRows G) (τ : Dart (E × Fin 2) → Bool) :
    caiFuXZZCrossStateCount R τ 0 = 0 ↔
      ∀ e : E × Fin 2,
        τ ((caiFuXZZDoublePolygon R).src (.inl e)) = true ∨
        τ ((caiFuXZZDoublePolygon R).dst (.inl e)) = true := by
  classical
  unfold caiFuXZZCrossStateCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h e
    exact (caiFuXZZEdgeState_ne_zero_iff _ _).mp (h (x := e))
  · intro h e
    exact (caiFuXZZEdgeState_ne_zero_iff _ _).mpr (h e)

/-- The coefficient isolated in XZZ Equation (4) is exactly the fiber
with no mixed cycle edges and no uncovered doubled cross edges. -/
theorem caiFuXZZ_selectedHistogram_iff [Fintype E]
    (R : RotationRows G) (τ : Dart (E × Fin 2) → Bool) :
    caiFuXZZCycleStateCount R τ 1 = 0 ∧
      caiFuXZZCrossStateCount R τ 0 = 0 ↔
        CaiFuXZZSelectedCoefficientCondition R τ := by
  have hcross :
      (∀ e : E × Fin 2,
        τ ((caiFuXZZDoublePolygon R).src (.inl e)) = true ∨
        τ ((caiFuXZZDoublePolygon R).dst (.inl e)) = true) ↔
      (∀ e : E × Fin 2, τ (e, true) = true ∨ τ (e, false) = true) := Iff.rfl
  exact and_congr (caiFuXZZ_cycleMiddle_zero_iff R τ)
    ((caiFuXZZ_crossZero_zero_iff R τ).trans hcross)

/-- The selected six-count coefficient is the original vertex-cover
count in the public finite-set convention. -/
theorem caiFuXZZ_selectedHistogram_card_eq_finsetCovers
    [Fintype V] [Fintype E] (R : RotationRows G)
    (hincident : ∀ v : V, ∃ a : Dart E, (G.dartPair a).1 = v) :
    Nat.card {τ : Dart (E × Fin 2) → Bool //
      caiFuXZZCycleStateCount R τ 1 = 0 ∧
        caiFuXZZCrossStateCount R τ 0 = 0} =
      Nat.card {cover : Finset V // ∀ e : E,
        G.src e ∈ cover ∨ G.dst e ∈ cover} := by
  calc
    _ = Nat.card {τ : Dart (E × Fin 2) → Bool //
        CaiFuXZZSelectedCoefficientCondition R τ} :=
          Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _)
            (fun τ => caiFuXZZ_selectedHistogram_iff R τ))
    _ = _ := caiFuXZZ_selectedCoefficient_card_eq_finsetCovers R hincident

/-- Product grouping by a finite state map. -/
private theorem prod_by_state {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [CommMonoid K] (state : ι → κ) (weight : κ → K) :
    (∏ i, weight (state i)) =
      ∏ j, weight j ^ (Finset.univ.filter (fun i => state i = j)).card := by
  classical
  calc
    (∏ i, weight (state i)) =
        ∏ j, ∏ i ∈ Finset.univ with state i = j, weight j := by
          simpa using (Finset.prod_fiberwise'
            (s := Finset.univ) (g := state) (f := weight)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j hj
      simp

/-- Group a finite sum by its attained histogram keys. -/
private theorem sum_by_key {ι κ : Type*} [Fintype ι]
    [DecidableEq κ] [AddCommMonoid K]
    (key : ι → κ) (weight : κ → K) :
    (∑ i, weight (key i)) =
      ∑ k ∈ Finset.univ.image key,
        ((Finset.univ.filter (fun i => key i = k)).card • weight k) := by
  classical
  calc
    (∑ i, weight (key i)) =
        ∑ k ∈ Finset.univ.image key,
          ∑ i ∈ Finset.univ with key i = k, weight k := by
            symm
            simpa using (Finset.sum_fiberwise_of_maps_to'
              (s := Finset.univ)
              (t := Finset.univ.image key)
              (g := key)
              (fun i hi => Finset.mem_image_of_mem key hi) weight)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.sum_const]

/-- Weight of a doubled-polygon boundary assignment after replacing
all cycle and cross edges by symmetric two-terminal blocks. -/
def caiFuXZZBlockWeight [Fintype E] [CommMonoid K]
    (R : RotationRows G) (τ : Dart (E × Fin 2) → Bool)
    (cycleWeight crossWeight : Fin 3 → K) : K :=
  (∏ a : Dart (E × Fin 2), cycleWeight (caiFuXZZCycleEdgeState R τ a)) *
    ∏ e : E × Fin 2, crossWeight (caiFuXZZCrossEdgeState R τ e)

/-- Exact six-count monomial used in the XZZ block interpolation. The
exponents are computed from literal cycle and doubled cross-edge lists. -/
theorem caiFuXZZBlockWeight_eq_histogram [Fintype E] [CommMonoid K]
    (R : RotationRows G) (τ : Dart (E × Fin 2) → Bool)
    (cycleWeight crossWeight : Fin 3 → K) :
    caiFuXZZBlockWeight R τ cycleWeight crossWeight =
      (∏ state : Fin 3,
        cycleWeight state ^ caiFuXZZCycleStateCount R τ state) *
      (∏ state : Fin 3,
        crossWeight state ^ caiFuXZZCrossStateCount R τ state) := by
  unfold caiFuXZZBlockWeight caiFuXZZCycleStateCount caiFuXZZCrossStateCount
  rw [prod_by_state (caiFuXZZCycleEdgeState R τ) cycleWeight,
    prod_by_state (caiFuXZZCrossEdgeState R τ) crossWeight]

/-- The six exponents: three cycle categories and three cross-edge
categories, each computed from the literal edge occurrence list. -/
def caiFuXZZHistogramKey [Fintype E] (R : RotationRows G)
    (τ : Dart (E × Fin 2) → Bool) :
    (Fin 3 → ℕ) × (Fin 3 → ℕ) :=
  (caiFuXZZCycleStateCount R τ, caiFuXZZCrossStateCount R τ)

/-- The monomial of a pair of state histograms. -/
def caiFuXZZHistogramMonomial [CommMonoid K]
    (key : (Fin 3 → ℕ) × (Fin 3 → ℕ))
    (cycleWeight crossWeight : Fin 3 → K) : K :=
  (∏ state : Fin 3, cycleWeight state ^ key.1 state) *
    ∏ state : Fin 3, crossWeight state ^ key.2 state

/-- The complete two-block partition sum grouped by attainable
six-count histograms. Each coefficient is the number of selected
vertex assignments in that histogram fiber. -/
theorem caiFuXZZBlockPartition_eq_histogramSum
    [Fintype E] [DecidableEq E] [CommSemiring K]
    (R : RotationRows G) (cycleWeight crossWeight : Fin 3 → K) :
    (∑ τ : Dart (E × Fin 2) → Bool,
      caiFuXZZBlockWeight R τ cycleWeight crossWeight) =
    ∑ key ∈ Finset.univ.image (caiFuXZZHistogramKey R),
      (Finset.univ.filter
        (fun τ : Dart (E × Fin 2) → Bool =>
          caiFuXZZHistogramKey R τ = key)).card •
        caiFuXZZHistogramMonomial key cycleWeight crossWeight := by
  have hpoint (τ : Dart (E × Fin 2) → Bool) :
      caiFuXZZBlockWeight R τ cycleWeight crossWeight =
        caiFuXZZHistogramMonomial
          (caiFuXZZHistogramKey R τ) cycleWeight crossWeight := by
    exact caiFuXZZBlockWeight_eq_histogram R τ cycleWeight crossWeight
  simp_rw [hpoint]
  exact sum_by_key (caiFuXZZHistogramKey R)
    (fun key => caiFuXZZHistogramMonomial key cycleWeight crossWeight)

end

end SymPlGH.Bridge
