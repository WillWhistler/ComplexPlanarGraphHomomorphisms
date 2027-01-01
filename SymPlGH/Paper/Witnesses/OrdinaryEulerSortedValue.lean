module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerSortedInput

/-!
# The pinned value through the sorted sheet

Pinned one-face evaluation of ordinary sheets with all odd moments zero, for the one-face theorem of Section 48,
with the leaf rule of Section 16. For an even pinned plane input `J` with consistent pins, the pinned value of
the sorted sheet `B(x, α) = β_x² Λ(i x, α)` on the leafed sorted query (`sortedInput`), up to one
factor `κ_v` per left vertex of the query, is the class-level value of the query in
`pinnedValue_eq_paidQuery` (`sortedValue_eq`). At an old pinned vertex of colour `y` the factor
corrects the degree, `κ_v = β_y^{2d - deg v}`; at a free old vertex it is the leaf factor
`√n^{c v}`; at any other left vertex it is the class size times `√n^{c v}`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.ProjectingSpider SymPlGH.TwoSorted
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing SymPlGH.Assembly SymPlGH.Evaluation.Parity
open SymPlGH.Hardness.Ordinary
open scoped Classical BigOperators

/-- Scaling the left weights by constants scales the weighted value by their product. -/
theorem weightedEdgeTableValue_smul_left {L R K : Type*} [Fintype L] [Fintype R] [CommSemiring K]
    (g : SymPlGH.TwoSorted.GraphCode) (h : g.Valid) (A : Fin g.edges.length → L → R → K)
    (κ : Fin g.leftVertices → K) (w : Fin g.leftVertices → L → K)
        (u : Fin g.rightVertices → R → K) :
    weightedEdgeTableValue g h A (fun v a => κ v * w v a) u =
        (∏ v, κ v) * weightedEdgeTableValue g h A w u := by
  unfold weightedEdgeTableValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- The weighted value read through a ring map. -/
theorem map_weightedEdgeTableValue {L R K K' : Type*} [Fintype L] [Fintype R] [CommSemiring K]
    [CommSemiring K'] (φ : K →+* K') (g : SymPlGH.TwoSorted.GraphCode) (h : g.Valid)
    (A : Fin g.edges.length → L → R → K) (w : Fin g.leftVertices → L → K)
        (u : Fin g.rightVertices → R → K) :
    φ (weightedEdgeTableValue g h A w u) =
      weightedEdgeTableValue g h (fun e x y => φ (A e x y)) (fun v x => φ (w v x))
          (fun v y => φ (u v y)) := by
  unfold weightedEdgeTableValue
  simp [map_sum, map_mul, map_prod]

/-- The degree of a code graph is its selected degree over all edges. -/
theorem selectedDegree_univ (g : PlanarCounting.Statement.GraphCode) (h : g.Valid)
    (v : Fin g.vertices) :
    (codeGraph g h).selectedDegree Finset.univ v = PlanarCounting.Statement.MultiGraph.degree
        (g.toGraph h) v := by
  unfold PlanarHom.MultiGraph.selectedDegree PlanarCounting.Statement.MultiGraph.degree
  rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
  rfl

theorem modEq_free {T₂ d deg : ℕ} (hT : 0 < T₂) (hdeg : Even deg) :
    2 * (d + (deg / 2 + (T₂ - 1) * d) % T₂) ≡ deg [MOD 2 * T₂] := by
  have h1 : d + (deg / 2 + (T₂ - 1) * d) % T₂ ≡ deg / 2 [MOD T₂] := by
    have := (Nat.mod_modEq (deg / 2 + (T₂ - 1) * d) T₂).add_left d
    refine this.trans ?_
    have e : d + (deg / 2 + (T₂ - 1) * d) = deg / 2 + T₂ * d := by
      obtain ⟨t, rfl⟩ : ∃ t, T₂ = t + 1 := ⟨T₂ - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    rw [e]
    show (deg / 2 + T₂ * d) % T₂ = (deg / 2) % T₂
    simp [Nat.add_mul_mod_self_left]
  have h2 := h1.mul_left' 2
  obtain ⟨k, hk⟩ := hdeg
  rw [show 2 * (deg / 2) = deg by omega] at h2
  exact h2

theorem modEq_copy {T₂ d : ℕ} (hT : 0 < T₂) : 2 * (d + ((T₂ - 1) * d) % T₂) ≡ 0 [MOD 2 * T₂] := by
  have h1 : d + ((T₂ - 1) * d) % T₂ ≡ 0 [MOD T₂] := by
    have := (Nat.mod_modEq ((T₂ - 1) * d) T₂).add_left d
    refine this.trans ?_
    have e : d + (T₂ - 1) * d = T₂ * d := by
      obtain ⟨t, rfl⟩ : ∃ t, T₂ = t + 1 := ⟨T₂ - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    rw [e]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  simpa using h1.mul_left' 2

namespace PinnedFaceInput

variable {q : ℕ} (P : Presentation q) (L : OrdLift P) (J : PinnedFaceInput q)
  (even : ∀ v, Even ((codeGraph J.graph J.valid).selectedDegree Finset.univ v)) (period T₂ : ℕ)

/-- **The factor at a left vertex of the sorted query**: `β_y^{2d + (T - 1) deg v}` at an old
vertex pinned to `y`, `√n^{c v}` at a free old vertex, and the class size times `√n^{c v}` at
every other left vertex. -/
def sortedFactor (v : Fin (J.queryJ even period).val.leftVertices) : ℂ :=
  Sum.elim
    (fun u => (J.pinOf u).elim ((Real.sqrt L.order : ℂ) ^ J.leafCount even period T₂ v.val)
      fun y => L.rowPhase y ^ (2 * leftDegree (J.queryJ even period).val v +
        (L.period - 1) * PlanarCounting.Statement.MultiGraph.degree (J.graph.toGraph J.valid) u))
    (fun _ => (L.rowSize : ℂ) * (Real.sqrt L.order : ℂ) ^ J.leafCount even period T₂ v.val)
    ((J.readJ even).left.symm v)

/-- The pin weight of the sorted input at an old vertex is the pin weight of `J`. -/
theorem sortedPinWeight_old (hc : J.Consistent) (o : ℕ) (u : Fin J.graph.vertices) (x : Fin q) :
    (Double.pinWeight (Q := J.leafQuery even period T₂) (J.sortedPins' even period T₂ o)
      ((J.readJ even).left (.inl u)) x : ℂ) = pinWeight J.pinOf u x := by
  unfold Double.pinWeight pinWeight
  have key : (∀ p ∈ J.sortedPins' even period T₂ o, p.1.val = ((J.readJ even).left (.inl u)).val →
      p.2 = Fin.castAdd o x) ↔ ∀ p ∈ J.pins, p.1 = u → p.2 = x := by
    constructor
    · intro h p hp hpu
      have := h _ (List.mem_map_of_mem hp) (by
        rw [hpu]; exact (Fin.val_castAdd _ _).trans ((J.readJ even).oldAt u))
      exact Fin.castAdd_injective _ _ this
    · intro h p hp hv
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
      simp only [(J.readJ even).oldAt] at hv
      rw [h p' hp' (Fin.ext hv)]
  cases hpo : J.pinOf u with
  | none =>
    simp only [Option.elim_none]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (key.mpr fun p hp hpu => absurd hpu
        ((J.pinOf_eq_none u).mp hpo p hp)))]
  | some y =>
    simp only [Option.elim_some]
    have hy := J.mem_of_pinOf hpo
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left_of_eq_true _ _ (eq_true (key.mpr fun p hp hpu => hc _ hp _ hy hpu)),
          ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hxy (key.mp h _ hy rfl).symm)),
          ite_eq_right_of_eq_false _ _ (eq_false hxy)]

/-- The pin weight of the sorted input is one at the left vertices that are not old. -/
theorem sortedPinWeight_new (o : ℕ) (a) (x : Fin q) :
    (Double.pinWeight (Q := J.leafQuery even period T₂) (J.sortedPins' even period T₂ o)
      ((J.readJ even).left (.inr a)) x : ℂ) = 1 := by
  unfold Double.pinWeight
  refine ite_eq_left_of_eq_true _ _ (eq_true ?_)
  intro p hp hv
  exfalso
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
  simp only at hv
  have := (J.readJ even).left.injective (Fin.ext hv)
  cases this

theorem old_lt (u : Fin J.graph.vertices) : ((J.readJ even).left (.inl u)).val <
    J.graph.vertices := by
  rw [(J.readJ even).oldAt]; exact u.isLt

theorem new_ge (b) : J.graph.vertices ≤ ((J.readJ even).left (.inr b)).val := by
  by_contra hlt
  push Not at hlt
  have e : (J.readJ even).left (.inl ⟨_, hlt⟩) = (J.readJ even).left (.inr b) :=
    Fin.ext ((J.readJ even).oldAt _)
  cases (J.readJ even).left.injective e

theorem leafCount_old (u : Fin J.graph.vertices) :
    J.leafCount even period T₂ ((J.readJ even).left (.inl u)).val =
      if (J.pinOf u).isSome then 0 else
        (PlanarCounting.Statement.MultiGraph.degree (J.graph.toGraph J.valid) u / 2 +
          (T₂ - 1) * leftDegree (J.queryJ even period).val ((J.readJ even).left (.inl u))) %
              T₂ := by
  have hq : ((J.readJ even).left (.inl u)).val < (J.queryJ even period).val.leftVertices :=
    ((J.readJ even).left (.inl u)).isLt
  unfold leafCount queryDegree
  simp only [J.old_lt even u, hq, dite_true]
  have hu : (⟨((J.readJ even).left (.inl u)).val, J.old_lt even u⟩ : Fin J.graph.vertices) = u :=
    Fin.ext ((J.readJ even).oldAt u)
  rw [hu]
  rfl

theorem leafCount_new (b) :
    J.leafCount even period T₂ ((J.readJ even).left (.inr b)).val =
      ((T₂ - 1) * leftDegree (J.queryJ even period).val ((J.readJ even).left (.inr b))) % T₂ := by
  have hq : ((J.readJ even).left (.inr b)).val < (J.queryJ even period).val.leftVertices :=
    ((J.readJ even).left (.inr b)).isLt
  unfold leafCount queryDegree
  simp only [not_lt.mpr (J.new_ge even b), hq, dite_true, dite_false]
  rfl

section Pointwise

variable {Q C : Type} [Fintype Q] [DecidableEq Q] [DecidableEq C] (cls : Q → C) (β : Q → ℂ) {T : ℕ}
  (hβ : ∀ x, β x ^ T = 1) (a : C) (sq : ℂ)

include hβ in
theorem pointwise_pinned (hT : 0 < T) (y : Q) (d deg : ℕ) :
    (∑ x ∈ Finset.univ.filter (fun x => cls x = a), (β x ^ 2) ^ (d + 0) * (if x = y then 1 else 0))
        * sq ^ 0 =
      β y ^ (2 * d + (T - 1) * deg) *
        ∑ x, if cls x = a then (if x = y then (1 : ℂ) else 0) * β x ^ deg else 0 := by
  rw [Finset.sum_filter, pow_zero, mul_one, add_zero, Finset.sum_eq_single y
      (fun x _ hx => by simp [hx]) (by simp),
    Finset.sum_eq_single y (fun x _ hx => by simp [hx]) (by simp)]
  simp only [ite_true, mul_one, one_mul]
  split_ifs
  · rw [← pow_mul, ← pow_add]
    have : 2 * d + (T - 1) * deg + deg = 2 * d + T * deg := by
      obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    rw [this, pow_add, pow_mul (β y) T deg, hβ y, one_pow, mul_one]
  · simp

include hβ in
omit [DecidableEq Q] in
theorem pointwise_free (d c deg : ℕ) (hmod : 2 * (d + c) ≡ deg [MOD T]) :
    (∑ x ∈ Finset.univ.filter (fun x => cls x = a), (β x ^ 2) ^ (d + c) * (1 : ℂ)) * sq ^ c =
      sq ^ c * ∑ x, if cls x = a then (1 : ℂ) * β x ^ deg else 0 := by
  rw [Finset.sum_filter, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [mul_one, one_mul, ← pow_mul]
    exact pow_eq_pow_of_mod (hβ x) hmod
  · rfl

include hβ in
omit [DecidableEq Q] in
theorem pointwise_new (d c : ℕ) (hmod : 2 * (d + c) ≡ 0 [MOD T]) :
    (∑ x ∈ Finset.univ.filter (fun x => cls x = a), (β x ^ 2) ^ (d + c) * (1 : ℂ)) * sq ^ c =
      ((Finset.univ.filter (fun x => cls x = a)).card * sq ^ c) * 1 := by
  rw [mul_one]
  congr 1
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_one, ← pow_mul, Nat.cast_one]
  exact pow_eq_one_of_dvd (hβ x) (Nat.modEq_zero_iff_dvd.mp hmod)

end Pointwise

variable {P L J even period T₂}

/-- **The factor at one left vertex**: the class weight of the sorted input, times the leaf factor,
is `κ_v` times the class weight of the replacement. -/
theorem sorted_pointwise (hc : J.Consistent) (hT : 2 * T₂ = L.period) (hT0 : 0 < T₂)
    (Λ : Matrix (Fin L.order) (Fin L.order) ℂ) (hrow : ∀ a, ∑ α, Λ a α = (Real.sqrt L.order : ℂ))
    (v : Fin (J.queryJ even period).val.leftVertices) (a : Fin L.order) :
    (∑ x ∈ Finset.univ.filter (fun x => L.rowClass x = a),
        (L.rowPhase x ^ 2) ^ leftDegree (J.leafQuery even period T₂) v *
          (Double.pinWeight (Q := J.leafQuery even period T₂)
              (J.sortedPins' even period T₂ L.order) v x : ℂ)) *
      (∑ α, Λ a α) ^ J.leafCount even period T₂ v.val =
      J.sortedFactor P L even period T₂ v * (J.readJ even).weights (classPinWeight P L J) v a := by
  have hβ : ∀ x, L.rowPhase x ^ L.period = 1 := lift_rowPhase_pow_period L
  have hTpos : 0 < L.period := by omega
  rw [hrow, Leaves.leftDegree_addLeaves]
  rcases h : (J.readJ even).left.symm v with u | b
  · obtain rfl : v = (J.readJ even).left (.inl u) := ((Equiv.symm_apply_eq _).mp h)
    have hw : (J.readJ even).weights (classPinWeight P L J) ((J.readJ even).left (.inl u)) a =
        classPinWeight P L J u a := congrFun (ReverseFaceEmissionRead.weights_old _ _ _) a
    have hf : J.sortedFactor P L even period T₂ ((J.readJ even).left (.inl u)) =
        (J.pinOf u).elim ((Real.sqrt L.order : ℂ) ^ J.leafCount even period T₂
            ((J.readJ even).left (.inl u)).val)
          fun y => L.rowPhase y ^ (2 * leftDegree (J.queryJ even period).val
              ((J.readJ even).left (.inl u)) +
            (L.period - 1) * PlanarCounting.Statement.MultiGraph.degree
                (J.graph.toGraph J.valid) u) := by
      unfold sortedFactor
      rw [Equiv.symm_apply_apply]
      rfl
    rw [hw, hf, J.leafCount_old even period T₂ u]
    simp_rw [J.sortedPinWeight_old even period T₂ hc L.order u]
    unfold classPinWeight
    have heven : Even (PlanarCounting.Statement.MultiGraph.degree (J.graph.toGraph J.valid) u) := by
      rw [← selectedDegree_univ]; exact even u
    obtain hpo | ⟨y, hpo⟩ := (J.pinOf u).eq_none_or_eq_some
    · simp only [hpo, Option.isSome_none, Bool.false_eq_true, ite_false, Option.elim_none,
          pinWeight]
      exact pointwise_free L.rowClass L.rowPhase hβ a _ _ _ _
          (by rw [← hT]; exact modEq_free hT0 heven)
    · simp only [hpo, Option.isSome_some, ite_true, Option.elim_some, pinWeight]
      exact pointwise_pinned L.rowClass L.rowPhase hβ a _ hTpos y _ _
  · obtain rfl : v = (J.readJ even).left (.inr b) := ((Equiv.symm_apply_eq _).mp h)
    have hw : (J.readJ even).weights (classPinWeight P L J) ((J.readJ even).left (.inr b)) a =
        1 := by
      unfold ReverseFaceEmissionRead.weights
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    have hf : J.sortedFactor P L even period T₂ ((J.readJ even).left (.inr b)) =
        (L.rowSize : ℂ) * (Real.sqrt L.order : ℂ) ^ J.leafCount even period T₂
            ((J.readJ even).left (.inr b)).val := by
      unfold sortedFactor
      rw [Equiv.symm_apply_apply]
      rfl
    rw [hw, hf, J.leafCount_new even period T₂ b]
    simp_rw [J.sortedPinWeight_new even period T₂ L.order b]
    have hcard : ((Finset.univ.filter (fun x => L.rowClass x = a)).card : ℂ) = L.rowSize := by
      rw [← Fintype.card_subtype, L.row_card a]
    rw [← hcard]
    exact pointwise_new L.rowClass L.rowPhase hβ a _ _ _ (by rw [← hT]; exact modEq_copy hT0)

/-- **The pinned value of the sorted sheet on the sorted input** (for Theorem 48.2): it is
`∏_v κ_v` times the class-level value of the replacement with the pin class weights of `J`. -/
theorem sortedValue_eq (F : PlanarCounting.Statement.ExactFieldPresentation)
    (B : Fin q → Fin L.order → F.K)
    (Λ : Matrix (Fin L.order) (Fin L.order) ℂ)
    (hB : ∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α)
    (hrow : ∀ a, ∑ α, Λ a α = (Real.sqrt L.order : ℂ))
    (hc : J.Consistent) (hT : 2 * T₂ = L.period) (hT0 : 0 < T₂) (hp : 2 ≤ period)
        (hpin : J.pins ≠ []) :
    F.complexEmbedding (pinnedValue (EdgeProblem.sorted F B).member.2
      (J.sortedInput even period T₂ hp hpin L.order)) =
      (∏ v, J.sortedFactor P L even period T₂ v) *
        weightedEdgeTableValue (J.queryJ even period).val
            (Classical.choose (J.queryJ even period).property)
          (fun _ => Λ) ((J.readJ even).weights (classPinWeight P L J)) (fun _ _ => 1) := by
  have hpins : ∀ p ∈ (J.sortedInput even period T₂ hp hpin L.order).pins,
      ∃ v : Fin (J.leafQuery even period T₂).leftVertices, ∃ x : Fin q,
        p.1.val = v.val ∧ p.2 = Fin.castAdd L.order x := by
    intro p hp'
    obtain ⟨p', -, rfl⟩ := List.mem_map.mp hp'
    exact ⟨_, p'.2, rfl, rfl⟩
  have hne : (J.sortedInput even period T₂ hp hpin L.order).pins ≠ [] := by
    change List.map _ J.pins ≠ []
    simpa using hpin
  rw [Double.pinnedValue_eq F B (J.leafQuery_valid even period T₂) _ rfl hpins hne,
    map_weightedEdgeTableValue]
  have hA : (fun (_ : Fin (J.leafQuery even period T₂).edges.length) (x : Fin q)
      (α : Fin L.order) =>
      F.complexEmbedding (B x α)) = fun _ x α => L.rowPhase x ^ 2 * Λ (L.rowClass x) α := by
    funext _ x α; exact hB x α
  have hW : (fun (v : Fin (J.leafQuery even period T₂).leftVertices) (x : Fin q) =>
      F.complexEmbedding (Double.pinWeight (Q := J.leafQuery even period T₂)
        (J.sortedInput even period T₂ hp hpin L.order).pins v x)) =
      fun v x => (Double.pinWeight (Q := J.leafQuery even period T₂)
          (J.sortedPins' even period T₂ L.order) v x : ℂ) := by
    funext v x
    rw [show (J.sortedInput even period T₂ hp hpin L.order).pins =
        J.sortedPins' even period T₂ L.order from rfl]
    unfold Double.pinWeight
    split_ifs with h1 h2 h2 <;> first | exact absurd h1 h2 | exact absurd h2 h1 | simp
  have hR : (fun (_ : Fin (J.leafQuery even period T₂).rightVertices) (_ : Fin L.order) =>
      F.complexEmbedding 1) = fun _ _ => (1 : ℂ) := by funext _ _; simp
  rw [hA, hW, hR]
  have h3 := weightedEdgeTableValue_classes (K := ℂ) (J.leafQuery even period T₂)
      (J.leafQuery_valid even period T₂)
    L.rowClass (fun x => L.rowPhase x ^ 2) (fun a α => Λ a α)
    (fun v x => (Double.pinWeight (Q := J.leafQuery even period T₂)
        (J.sortedPins' even period T₂ L.order) v x : ℂ))
    (fun _ _ => 1)
  refine h3.trans ?_
  have h4 := Leaves.addLeaves_value (Classical.choose (J.queryJ even period).property)
    (J.leafCount even period T₂) (J.leafQuery_valid even period T₂) (fun a α => Λ a α)
    (fun v a => ∑ x ∈ Finset.univ.filter (fun x => L.rowClass x = a),
      (L.rowPhase x ^ 2) ^ leftDegree (J.leafQuery even period T₂) v *
        (Double.pinWeight (Q := J.leafQuery even period T₂)
            (J.sortedPins' even period T₂ L.order) v x : ℂ))
  refine h4.trans (Eq.trans ?_ (weightedEdgeTableValue_smul_left (J.queryJ even period).val
    (Classical.choose (J.queryJ even period).property) (fun _ => Λ)
        (J.sortedFactor P L even period T₂)
    ((J.readJ even).weights (classPinWeight P L J)) (fun _ _ => 1)))
  simp only [sorted_pointwise hc hT hT0 Λ hrow]

end PinnedFaceInput

end SymPlGH.Paper.Witnesses
