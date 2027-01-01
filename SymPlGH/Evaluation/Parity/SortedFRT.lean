module

public import SymPlGH.Evaluation.Parity.SortedCriterion
public import SymPlGH.Evaluation.Parity.ChainValue
public import SymPlGH.FiniteType.Powers

/-!
# From ordinary FRT to sorted FRT in the all-even case

See Section 16. By the
boundary criterion (`evenSorted_frt_iff`) it suffices that every sorted
two-mark table at two row-shore marks has torsion ratios. A table of a
graph with an edge between vertices of one sort is zero. A properly
sorted graph is a bipartite incidence; its physical colours contract to
the row classes (`incidenceSum_eq_classes`), and the triangle
chain of the incidence (`Incidence.exists_ordered_chainDrawing_withExactValue`)
turns its regular block value into a chain value with the core on its
sides. That chain, with every conjugate side taken `N - 1` times and
loops correcting the degrees, is an ordinary two-mark graph whose
physical value is the same chain value times a constant and a root of
unity at each assignment of the marks (`chainPinnedValue_eq`). Ordinary
FRT gives the ordinary tensor torsion ratios through its parallel powers
(`hasTorsionRatios_of_ordinaryMarked`), and the two tables differ by a
nonzero constant and roots of unity (`hasTorsionRatios_of_scaled`).

* `allEvenSortedFRT`: ordinary FRT gives FRT of the sorted sheet.
* `allEvenSortedTransfer`: `AllEvenSortedTransfer` holds.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom SymPlGH SymPlGH.ProjectingSpider SymPlGH.TwoSorted PlanarCounting.Statement
open SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.FiniteType
open scoped BigOperators Classical Matrix

section Torsion

/-- An ordinary two-mark tensor of a matrix with finite raw type has
torsion ratios: its positive pointwise powers are ordinary tensors too,
and they fall on finitely many rays. -/
theorem hasTorsionRatios_of_ordinaryMarked {C K : Type} [Fintype C] [Field K]
    (M : Matrix C C K) (frt : OrdinaryFRT M) {f : (Fin 2 → C) → K}
    (hf : f ∈ ordinaryMarkedTensors M 2) : HasTorsionRatios f :=
  hasTorsionRatios_of_finite_powerRays f
    (((ordinaryFRT_iff_distinct M).mp frt 2).subset
      (Set.image_mono (Set.range_subset_iff.mpr fun j =>
        pow_mem_orderedBoundaryGraphValues_two _ hf j)))

/-- Torsion ratios descend along a field embedding into `ℂ`. -/
theorem hasTorsionRatios_of_map {K : Type} [Field K] (ι : K →+* ℂ) {I : Type*} {f : I → K}
    (h : HasTorsionRatios fun i => ι (f i)) : HasTorsionRatios f := by
  intro i j hi hj
  obtain ⟨n, hn, hp⟩ :=
    (h i j ((map_ne_zero ι).mpr hi) ((map_ne_zero ι).mpr hj)).exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ι.injective ?_⟩
  rw [map_pow, map_div₀, hp, map_one]

/-- Torsion ratios pass along a field embedding into `ℂ` and along a
change of index. -/
theorem hasTorsionRatios_map_comp {K : Type} [Field K] (ι : K →+* ℂ) {I J : Type*} {f : I → K}
    (h : HasTorsionRatios f) (g : J → I) : HasTorsionRatios fun j => ι (f (g j)) := by
  intro i j hi hj
  have hi' : f (g i) ≠ 0 := fun e => hi (by simp only [e, map_zero])
  have hj' : f (g j) ≠ 0 := fun e => hj (by simp only [e, map_zero])
  obtain ⟨n, hn, hp⟩ := (h (g i) (g j) hi' hj').exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  rw [← map_div₀, ← map_pow, hp, map_one]

/-- **Tables equal up to a constant and roots of unity** share torsion
ratios: if `A' i κ₁ u i = κ₂ A i u' i` with `A`, `A'` killed by `N`
and `κ₁ ≠ 0`, torsion ratios of `u'` give torsion ratios of `u`. -/
theorem hasTorsionRatios_of_scaled {I : Type*} {u u' A A' : I → ℂ} {κ₁ κ₂ : ℂ} {N : ℕ}
    (hN : 0 < N) (hA : ∀ i, A i ^ N = 1) (hA' : ∀ i, A' i ^ N = 1) (hκ : κ₁ ≠ 0)
    (h : ∀ i, A' i * (κ₁ * u i) = κ₂ * A i * u' i) (hu' : HasTorsionRatios u') :
    HasTorsionRatios u := by
  have hne {z : ℂ} (hz : z ^ N = 1) : z ≠ 0 := fun e => by
    rw [e, zero_pow hN.ne'] at hz
    exact zero_ne_one hz
  intro i j hi hj
  have hκ₂ : κ₂ ≠ 0 := fun e => by
    have := h i
    rw [e, zero_mul, zero_mul] at this
    exact mul_ne_zero (hne (hA' i)) (mul_ne_zero hκ hi) this
  have hu'ne (k : I) (hk : u k ≠ 0) : u' k ≠ 0 := fun e => by
    have := h k
    rw [e, mul_zero] at this
    exact mul_ne_zero (hne (hA' k)) (mul_ne_zero hκ hk) this
  have ei : u i = κ₂ * A i * u' i / (A' i * κ₁) := by
    rw [← h i]; field_simp [hne (hA' i)]
  have ej : u j = κ₂ * A j * u' j / (A' j * κ₁) := by
    rw [← h j]; field_simp [hne (hA' j)]
  have key : u i / u j = (A i * A' j / (A j * A' i)) * (u' i / u' j) := by
    rw [ei, ej]
    field_simp [hne (hA i), hne (hA j), hne (hA' i), hne (hA' j), hu'ne j hj]
  obtain ⟨n, hn, hp⟩ := (hu' i j (hu'ne i hi) (hu'ne j hj)).exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨N * n, Nat.mul_pos hN hn, ?_⟩
  rw [key, mul_pow, pow_mul, div_pow, mul_pow, mul_pow, hA, hA', hA, hA', mul_comm N n,
    pow_mul, hp]
  simp

/-- A product of powers of `N`-th roots of unity is one. -/
theorem prod_pow_pow_eq_one {ι : Type*} [Fintype ι] {N : ℕ} (z : ι → ℂ) (d : ι → ℕ)
    (hz : ∀ i, z i ^ N = 1) : (∏ i, z i ^ d i) ^ N = 1 := by
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]

end Torsion

variable {q : ℕ} {P : Presentation q} (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1)
  (h2 : 2 ≤ L.order) (frt : (EdgeProblem.ordinary P).FRT)
  (G Λ : Matrix (Fin L.order) (Fin L.order) ℂ) (hΛ : Λ = (Real.sqrt L.order : ℂ) • G)
  (hGu : Gᴴ * G = 1) (hcol : ∀ r, ∑ c, G c r = 1) (tri : TriangleLaw L.core G)

/-- The edge of an ordinary sheet is the physical edge of its lift. -/
theorem ordinary_entry (x x' : Fin q) :
    P.field.complexEmbedding (P.interaction.table x x') =
      physicalEdge L.rowClass L.rowPhase L.core L.scale x x' := by
  have h := L.entry x x'
  rw [← L.class_eq, ← L.phase_eq] at h
  exact h

/-- Colour counts of the classes of an ordinary lift. -/
theorem classMoment_zero (i : Fin L.order) :
    classMoment L.rowClass L.rowPhase i 0 = (L.rowSize : ℂ) := by
  simp only [classMoment, pow_zero, Finset.sum_boole]
  rw [← L.row_card i, Fintype.card_subtype]

include hdiag frt hΛ hGu hcol tri in
/-- **A properly or improperly sorted two-mark table** at two row-shore
marks of an ordered boundary drawing has torsion ratios. -/
theorem sortedTable_hasTorsionRatios (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K)
    (hB : ∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α)
    {V E : Type} [Fintype V] [Fintype E] (Gs : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
    (D : OrderedBoundaryDrawing Gs) (sort : V → Fin 2) :
    HasTorsionRatios fun p : Fin q × Fin q =>
      typedBoundaryGraphValue Gs (fun _ => doubleTable (Matrix.of B)) shoreOf
        (Sum.elim (fun _ => 0) sort) ![Sum.inl p.1, Sum.inl p.2] := by
  by_cases improper : ∃ e, markSort sort (Gs.src e) = markSort sort (Gs.dst e)
  · obtain ⟨e, he⟩ := improper
    intro i _ hi _
    exact absurd (typed_eq_zero_of_improper (B := Matrix.of B) Gs _ e he _) hi
  simp only [not_exists] at improper
  set cls := L.rowClass
  set β := L.rowPhase
  set N := L.toPeriodicLift.period
  have hNpos : 0 < N := L.toPeriodicLift.period_pos
  have hNeven : Even N := L.toPeriodicLift.period_even
  have hβ : ∀ x, β x ^ N = 1 := L.toPeriodicLift.rowPhase_pow_period
  set I := sortedIncidence Gs sort improper
  obtain ⟨D', centres⟩ := exists_incidencePortDrawing Gs sort improper D
  have hsym : ∀ a b, L.core a b = L.core b a := fun a b =>
    congrFun (congrFun L.core_symmetric b) a
  have htri : TriangleLaw (L.core.map (RingHom.id ℂ)) G := by
    convert tri
    ext a b
    rfl
  have hblock : Λ.map (RingHom.id ℂ) = (RingHom.id ℂ (Real.sqrt L.order : ℂ)) • G := by
    rw [hΛ]
    ext a b
    simp
  obtain ⟨order, out, -, -, -, hev, hval⟩ :=
    I.exists_ordered_chainDrawing_withExactValue (markPorts sort) D' centres (RingHom.id ℂ)
      (starRingEnd ℂ) (fun _ => rfl) L.core Λ G (Real.sqrt L.order : ℂ) hsym hGu hcol htri hblock
      (classField cls (fun x => β x ^ 2) I)
  set Y := Σ r : RightV sort, Fin (chainInternalCount order.legs r)
  set Γ := toPlanarHomGraph (chainGraph I order.legs)
  have hports : (markPorts sort).trans ⟨Sum.inl, Sum.inl_injective⟩ =
      loopPorts (W0 := {v // sort v = 0}) (Y := Y) :=
    Function.Embedding.ext fun _ => rfl
  obtain ⟨D2⟩ := OrderedPortDrawing.nonempty_withLoops out
  rw [hports] at D2
  set k := allCopies Γ (chainConj I order) N (chainTarget I)
  let ι := P.field.complexEmbedding
  let t' : (Fin 2 → Fin q) → P.field.K := fun pins =>
    pinnedPlaneGraphValue (withLoops Γ)
      (fun e => Matrix.of fun i j => (Matrix.of P.interaction.table) i j ^ k e) loopPorts pins
  have hmem : t' ∈ ordinaryMarkedTensors (Matrix.of P.interaction.table) 2 :=
    pinnedValue_mem_ordinaryMarkedTensors _ (withLoops Γ) loopPorts D2 k
  have htor := hasTorsionRatios_map_comp ι
    (hasTorsionRatios_of_ordinaryMarked _ frt hmem) (fun p : Fin q × Fin q => ![p.1, p.2])
  have hconj : ∀ a a', L.core a a' ^ (N - 1) = star (L.core a a') := fun a a' =>
    (star_eq_pow_pred_of_torsion hNpos (L.toPeriodicLift.core_pow_period a a')).symm
  -- the ordinary value
  have hord (y : Fin 2 → Fin q) : ι (t' y) =
      L.scale ^ (∑ e, k e) *
        (∏ i, β (y i) ^ weightedDegree (withLoops Γ) k (.inl (.inl i))) *
        (L.rowSize : ℂ) ^ Fintype.card Y *
        order.rowBoundaryChainValue (fun i : Fin 2 => (Sum.inl i : Fin 2 ⊕ {v // sort v = 0}))
          (Matrix.of L.core) (Matrix.of fun a a' => star (L.core a a'))
          (classField cls (fun x => β x ^ 2) I) (fun i => cls (y i)) := by
    have hc := chainPinnedValue_eq I order N hNeven L.toPeriodicLift.two_le_period
      (fun v => by
        have := hev v
        unfold PlanarCounting.Statement.MultiGraph.degree at this
        convert this using 3 <;> (ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl))
      cls β L.core L.scale L.rowSize hβ hdiag hconj (classMoment_zero L) y
    refine Eq.trans ?_ hc
    unfold t' pinnedPlaneGraphValue
    rw [map_sum]
    refine Finset.sum_congr rfl fun col _ => ?_
    split_ifs
    · simp only [map_prod, map_pow, Matrix.of_apply]
      exact Finset.prod_congr rfl fun e _ => by rw [ordinary_entry L]
    · exact map_zero ι
  -- the sorted value
  have hsorted (y : Fin 2 → Fin q) :
      F.complexEmbedding (typedBoundaryGraphValue Gs (fun _ => doubleTable (Matrix.of B)) shoreOf
        (Sum.elim (fun _ => 0) sort) (fun i => Sum.inl (y i))) =
      (∏ i, (β (y i) ^ 2) ^ leftDegree I (.inl i)) *
        I.rowBoundaryBlockValue (fun i : Fin 2 => (Sum.inl i : Fin 2 ⊕ {v // sort v = 0})) Λ
          (classField cls (fun x => β x ^ 2) I) (fun i => cls (y i)) := by
    rw [← incidenceSum_eq_classes cls (fun x => β x ^ 2) Λ I y]
    have := typed_eq_incidenceSum Gs sort improper y (Matrix.of B)
    unfold markSort at this
    rw [this]
    simp only [map_sum, map_prod, Matrix.of_apply, hB]
    exact Finset.sum_congr (by congr!) fun a _ => Finset.sum_congr (by congr!) fun b _ => rfl
  refine hasTorsionRatios_of_map F.complexEmbedding
    (hasTorsionRatios_of_scaled (N := N)
      (A := fun p : Fin q × Fin q => ∏ i, (β (![p.1, p.2] i) ^ 2) ^ leftDegree I (.inl i))
      (A' := fun p : Fin q × Fin q =>
        ∏ i, β (![p.1, p.2] i) ^ weightedDegree (withLoops Γ) k (.inl (.inl i)))
      (κ₁ := L.scale ^ (∑ e, k e) * (L.rowSize : ℂ) ^ Fintype.card Y *
        (L.order : ℂ) ^ triangleCount I.rightDegrees)
      (κ₂ := (Real.sqrt L.order : ℂ) ^ Fintype.card E)
      hNpos
      (fun p => prod_pow_pow_eq_one _ _ fun i => by rw [← pow_mul, mul_comm, pow_mul, hβ, one_pow])
      (fun p => prod_pow_pow_eq_one _ _ fun i => hβ _)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ L.scale_ne_zero)
        (pow_ne_zero _ (by exact_mod_cast L.rowSize_pos.ne')))
        (pow_ne_zero _ (by exact_mod_cast L.order_pos.ne')))
      (fun p => ?_) htor)
  have hy : (![Sum.inl p.1, Sum.inl p.2] : Fin 2 → Fin q ⊕ Fin L.order) =
      fun i => Sum.inl (![p.1, p.2] i) := by
    funext i
    fin_cases i <;> rfl
  rw [hy, hsorted, hord]
  have hv := hval (fun i => cls (![p.1, p.2] i))
  have e1 : I.rowBoundaryBlockValue (fun i : Fin 2 => (Sum.inl i : Fin 2 ⊕ {v // sort v = 0})) Λ
      (classField cls (fun x => β x ^ 2) I) (fun i => cls (![p.1, p.2] i)) =
      I.rowBoundaryBlockValue (markPorts sort) Λ
      (classField cls (fun x => β x ^ 2) I) (fun i => cls (![p.1, p.2] i)) := rfl
  have e2 : order.rowBoundaryChainValue (fun i : Fin 2 => (Sum.inl i : Fin 2 ⊕ {v // sort v = 0}))
      (Matrix.of L.core) (Matrix.of fun a a' => star (L.core a a'))
      (classField cls (fun x => β x ^ 2) I) (fun i => cls (![p.1, p.2] i)) =
      order.rowBoundaryChainValue (markPorts sort) L.core (L.core.map (starRingEnd ℂ))
      (classField cls (fun x => β x ^ 2) I) (fun i => cls (![p.1, p.2] i)) := rfl
  rw [e1, e2]
  linear_combination
    ((∏ i, β (![p.1, p.2] i) ^ weightedDegree (withLoops Γ) k (.inl (.inl i))) *
      (L.scale ^ (∑ e, k e) * (L.rowSize : ℂ) ^ Fintype.card Y) *
      (∏ i, (β (![p.1, p.2] i) ^ 2) ^ leftDegree I (.inl i))) * hv

include hdiag h2 frt hΛ hGu hcol tri in
/-- **From ordinary FRT to sorted FRT** (Theorem 16.8): in
the all-even case the sorted sheet of an ordinary sheet with finite raw
type has finite raw type. -/
theorem allEvenSortedFRT (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K)
    (hB : ∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) :
    (EdgeProblem.sorted F B).FRT := by
  rw [evenSorted_frt_iff L hdiag h2 frt G Λ hΛ hGu tri F B hB]
  rintro t ⟨V, E, _, _, Gs, ⟨D⟩, -, -, sort, rfl⟩
  exact sortedTable_hasTorsionRatios L hdiag frt G Λ hΛ hGu hcol tri F B hB Gs D sort

/-- **The two reductions of the all-even case** (Section 16): ordinary FRT gives FRT of the sorted sheet, and an
evaluator of the sorted sheet evaluates the ordinary sheet. -/
theorem allEvenSortedTransfer : AllEvenSortedTransfer :=
  fun P L hdiag h2 hodd frt G Λ F B hΛ hGu hcol tri hB =>
    ⟨allEvenSortedFRT L hdiag h2 frt G Λ hΛ hGu hcol tri F B hB,
      allEvenValueTransfer P L hdiag h2 hodd frt G Λ F B hΛ hGu hcol tri hB⟩

end SymPlGH.Evaluation.Parity
