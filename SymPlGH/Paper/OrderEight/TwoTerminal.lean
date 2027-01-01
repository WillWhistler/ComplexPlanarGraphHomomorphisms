module

public import SymPlGH.Paper.OrderEight.Values
public import SymPlGH.Paper.OpeningPeriod

/-!
# Finite type of the four forms of `C` from two-terminal torsion

Let `M` be a matrix over `ℚ(i)` whose entries are fourth roots of unity and whose values on
plane multigraphs lie in `{0} ∪ {u (1 + i)^k : u⁴ = 1}`. For two values `a`, `b` of graphs with
the same ordered terminals on the outer face, the pairing `∑ conj(a x) b(x)` is the value of a
plane graph: glue the graph of `b` to the mirror image of the graph of `a`, every edge of the
latter carrying `conj M`, which is three parallel edges carrying `M`. So the pairing lies in
the value set.

For a two-terminal value `f` the entrywise powers `f^k`, `k ≥ 1`, are again two-terminal values
(parallel copies). Their pairings lie in the value set, which is `0` together with a finitely
generated group, so the powers of `f` span finitely many lines, and the nonzero entries of `f`
have torsion ratios. This uses only the values on plane multigraphs, not finite type: **every
two-terminal value of `M` is torsion, whatever the degrees of the terminals and whether or not
the graph is connected.**

For the bipartite blocks of `C` and `C ⊗ ε`, a two-terminal gadget with both terminals on the
left and a side at every vertex has the value of the same gadget for the symmetric matrix, or
zero. So it is torsion as well.

The criterion of finite type at a period of a presentation (connected gadgets with two distinct
terminals, both of degree exactly the period) then gives finite type of `C`, of `C ⊗ ε` and of
both blocks, at the full period of any lift.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.FiniteType SymPlGH.Paper
open scoped Classical

section Generic

variable {q : ℕ} (M : Matrix (Fin q) (Fin q) GaussianRat)

/-- **The pairing of two values with matching terminals** lies in the value set: for values
`a`, `b` of graphs with the same `n` ordered terminals on the outer face,
`∑ₓ conj(a x) b(x) ∈ {0} ∪ {u (1 + i)^k : u⁴ = 1}`. -/
theorem pairing_isGaussValue (hM : ∀ a b, M a b ^ 4 = 1)
    (hval : ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
      G.IsPlane → IsGaussValue (partitionFunction G M))
    {n : ℕ} {a b : (Fin n → Fin q) → GaussianRat} (ha : a ∈ ordinaryMarkedTensors M n)
    (hb : b ∈ ordinaryMarkedTensors M n) :
    IsGaussValue (∑ x, star (a x) * b x) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, A, memA, rfl⟩ := ha
  obtain ⟨W, F, _, _, H, ⟨R⟩, B, memB, rfl⟩ := hb
  let adjoint : E → Matrix (Fin q) (Fin q) GaussianRat :=
    fun e => (A e).map (starRingEnd GaussianRat)
  have hlabels : ∀ e, Sum.elim B adjoint e ∈
      ({M, M.map star} : Set (Matrix (Fin q) (Fin q) GaussianRat)) := by
    rintro (e | e)
    · exact Or.inl (memB e)
    · refine Or.inr ?_
      have hA : A e = M := memA e
      simp only [Sum.elim_inr, adjoint, hA]
      rfl
  have h := labelledPlaneGraphValue_isGaussValue M hM hval
    (SymPlGH.closedBoundaryPairGraph H G) (R.closedBoundaryPair_planar D) (Sum.elim B adjoint)
    hlabels
  rw [SymPlGH.closedBoundaryPairGraph_value H G B adjoint] at h
  convert h using 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [SymPlGH.boundaryGraphValue_map_labels, starRingEnd_apply, mul_comm]

/-- **Every two-terminal value is torsion**: the nonzero entries of the value of a graph with
two distinct ordered terminals on the outer face, of any degrees, have ratios of finite order.
The proof uses only the value set on plane multigraphs. -/
theorem marked_two_hasTorsionRatios (hM : ∀ a b, M a b ^ 4 = 1)
    (hval : ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
      G.IsPlane → IsGaussValue (partitionFunction G M))
    {f : (Fin 2 → Fin q) → GaussianRat} (hf : f ∈ ordinaryMarkedTensors M 2) :
    SymPlGH.HasTorsionRatios f := by
  refine hasTorsionRatios_of_finite_powerRays f
    (SymPlGH.finite_projectiveRays_of_coordinateUnitGram toComplex.toRingHom
      (starRingEnd GaussianRat) (fun x => toComplex_star x) valueGroup valueGroup_fg _ ?_)
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact (pairing_isGaussValue M hM hval (pow_mem_orderedBoundaryGraphValues_two _ hf i)
    (pow_mem_orderedBoundaryGraphValues_two _ hf j)).mem_unitValuesWithZero

/-- **Torsion at every degree**: for every `ℓ`, the connected two-terminal gadgets with both
terminals of degree exactly `ℓ` have torsion values. -/
theorem exactFlat_of_isGaussValue (hM : ∀ a b, M a b ^ 4 = 1)
    (hval : ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
      G.IsPlane → IsGaussValue (partitionFunction G M)) (ℓ : ℕ) :
    OrdinaryExactFlat M ℓ := by
  rintro t ⟨V, E, _, _, G, hD, -, -, rfl⟩ p p' hp hp'
  have hf : SymPlGH.boundaryGraphValue G (fun _ => M) (fun _ => 1) ∈
      ordinaryMarkedTensors M 2 := ⟨V, E, inferInstance, inferInstance, G, hD, fun _ => M,
        fun _ => rfl, rfl⟩
  exact marked_two_hasTorsionRatios M hM hval hf ![p.1, p.2] ![p'.1, p'.2] hp hp'

theorem readOnShores_pair (T : (Fin 2 → Fin q) → GaussianRat) (a b : Fin q) :
    readOnShores (fun _ => (0 : Fin 2)) T ![Sum.inl a, Sum.inl b] = T ![a, b] := by
  have hshore : ∀ i, shoreOf ((![Sum.inl a, Sum.inl b] : Fin 2 → Fin q ⊕ Fin q) i) = 0 := by
    intro i; fin_cases i <;> rfl
  have hstrip : strip ∘ (![Sum.inl a, Sum.inl b] : Fin 2 → Fin q ⊕ Fin q) = ![a, b] := by
    funext i; fin_cases i <;> rfl
  simp only [readOnShores, LinearMap.coe_mk, AddHom.coe_mk, hshore, implies_true, ite_true, hstrip]

/-- **Torsion at every degree, bipartite block of a symmetric matrix**: for every `ℓ`, the
connected two-terminal gadgets with sides, both terminals on the left and of degree exactly `ℓ`,
have torsion values. -/
theorem sortedExactFlat_of_isGaussValue (hsym : ∀ a b, M a b = M b a)
    (hM : ∀ a b, M a b ^ 4 = 1)
    (hval : ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
      G.IsPlane → IsGaussValue (partitionFunction G M)) (ℓ : ℕ) :
    SortedExactFlat M ℓ := by
  rintro t ⟨V, E, _, _, G, hD, -, -, sort, rfl⟩ p p' hp hp'
  have hf : SymPlGH.boundaryGraphValue G (fun _ => M) (fun _ => 1) ∈
      ordinaryMarkedTensors M 2 := ⟨V, E, inferInstance, inferInstance, G, hD, fun _ => M,
        fun _ => rfl, rfl⟩
  simp only [Matrix.of_apply, typedValue_eq M hsym G (fun _ => 0) sort] at hp hp' ⊢
  split_ifs at hp hp' ⊢ with hprop
  · simp only [readOnShores_pair] at hp hp' ⊢
    exact marked_two_hasTorsionRatios M hM hval hf ![p.1, p.2] ![p'.1, p'.2] hp hp'
  · exact absurd rfl hp

/-- **Every two-terminal value of the bipartite block of a symmetric matrix is torsion**: for a
gadget with a side declared at every vertex and its two terminals on any sides, of any degrees,
the nonzero entries have ratios of finite order. -/
theorem sorted_two_hasTorsionRatios (hsym : ∀ a b, M a b = M b a)
    (hM : ∀ a b, M a b ^ 4 = 1)
    (hval : ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
      G.IsPlane → IsGaussValue (partitionFunction G M))
    {word : Fin 2 → Fin 2} {f : (Fin 2 → Fin q ⊕ Fin q) → GaussianRat}
    (hf : f ∈ sortedMarkedTensors M word) : SymPlGH.HasTorsionRatios f := by
  obtain ⟨V, E, _, _, G, hD, sort, rfl⟩ := hf
  have hg : SymPlGH.boundaryGraphValue G (fun _ => M) (fun _ => 1) ∈
      ordinaryMarkedTensors M 2 := ⟨V, E, inferInstance, inferInstance, G, hD, fun _ => M,
        fun _ => rfl, rfl⟩
  intro x y hx hy
  rw [typedValue_eq M hsym G word sort] at hx hy ⊢
  split_ifs at hx hy ⊢
  · by_cases cx : ∀ i, shoreOf (x i) = word i
    swap
    · simp only [readOnShores, LinearMap.coe_mk, AddHom.coe_mk, cx, ite_false] at hx
      exact absurd rfl hx
    by_cases cy : ∀ i, shoreOf (y i) = word i
    swap
    · simp only [readOnShores, LinearMap.coe_mk, AddHom.coe_mk, cy, ite_false] at hy
      exact absurd rfl hy
    simp only [readOnShores, LinearMap.coe_mk, AddHom.coe_mk, cx, cy, implies_true, ite_true]
      at hx hy ⊢
    exact marked_two_hasTorsionRatios M hM hval hg _ _ hx hy
  · exact absurd rfl hx

end Generic

/-! ### The four forms of `C` -/

/-- **Two-terminal values of `C` are torsion**, at any degrees, from the value set alone. -/
theorem orderEight_marked_two_hasTorsionRatios {f : (Fin 2 → Fin 8) → GaussianRat}
    (hf : f ∈ ordinaryMarkedTensors orderEight 2) : SymPlGH.HasTorsionRatios f :=
  marked_two_hasTorsionRatios orderEight orderEight_pow_four (fun G hG => orderEight_value G hG) hf

/-- Two-terminal values of `C ⊗ ε` are torsion, at any degrees. -/
theorem orderEightTwin_marked_two_hasTorsionRatios {f : (Fin 2 → Fin 16) → GaussianRat}
    (hf : f ∈ ordinaryMarkedTensors orderEightTwin 2) : SymPlGH.HasTorsionRatios f :=
  marked_two_hasTorsionRatios orderEightTwin orderEightTwin_pow_four
    (fun G hG => orderEightTwin_value G hG) hf

/-- **`C` is torsion at every degree**: for every `ℓ`, every connected gadget of `C` with two
distinct terminals of degree exactly `ℓ` has a torsion value. -/
theorem orderEight_exactFlat (ℓ : ℕ) : OrdinaryExactFlat orderEight ℓ :=
  exactFlat_of_isGaussValue orderEight orderEight_pow_four (fun G hG => orderEight_value G hG) ℓ

/-- `C ⊗ ε` is torsion at every degree. -/
theorem orderEightTwin_exactFlat (ℓ : ℕ) : OrdinaryExactFlat orderEightTwin ℓ :=
  exactFlat_of_isGaussValue orderEightTwin orderEightTwin_pow_four
    (fun G hG => orderEightTwin_value G hG) ℓ

/-- The bipartite block `C` is torsion at every degree, for gadgets with sides. -/
theorem orderEight_sortedExactFlat (ℓ : ℕ) : SortedExactFlat orderEight ℓ :=
  sortedExactFlat_of_isGaussValue orderEight orderEight_symm orderEight_pow_four
    (fun G hG => orderEight_value G hG) ℓ

/-- The bipartite block `C ⊗ ε` is torsion at every degree, for gadgets with sides. -/
theorem orderEightTwin_sortedExactFlat (ℓ : ℕ) : SortedExactFlat orderEightTwin ℓ :=
  sortedExactFlat_of_isGaussValue orderEightTwin orderEightTwin_symm orderEightTwin_pow_four
    (fun G hG => orderEightTwin_value G hG) ℓ

/-- Two-terminal values of the bipartite block `C` are torsion, for terminals on any sides. -/
theorem orderEight_sorted_two_hasTorsionRatios {word : Fin 2 → Fin 2}
    {f : (Fin 2 → Fin 8 ⊕ Fin 8) → GaussianRat} (hf : f ∈ sortedMarkedTensors orderEight word) :
    SymPlGH.HasTorsionRatios f :=
  sorted_two_hasTorsionRatios orderEight orderEight_symm orderEight_pow_four
    (fun G hG => orderEight_value G hG) hf

/-- Two-terminal values of the bipartite block `C ⊗ ε` are torsion, for terminals on any sides. -/
theorem orderEightTwin_sorted_two_hasTorsionRatios {word : Fin 2 → Fin 2}
    {f : (Fin 2 → Fin 16 ⊕ Fin 16) → GaussianRat}
    (hf : f ∈ sortedMarkedTensors orderEightTwin word) : SymPlGH.HasTorsionRatios f :=
  sorted_two_hasTorsionRatios orderEightTwin orderEightTwin_symm orderEightTwin_pow_four
    (fun G hG => orderEightTwin_value G hG) hf

/-! ### Finite type by the two-terminal criterion -/

/-- **`C` has finite type**, by the criterion of finite type at the full period of a lift of
`C`, from torsion at every degree. -/
theorem orderEight_hasFiniteType : HasFiniteType orderEightPresentation := by
  obtain ⟨L⟩ := SymPlGH.Paper.ordinaryLift_of_isTwinnedHadamard orderEight_isTwinnedHadamard
    toComplex.toRingHom
  have := SymPlGH.FiniteType.ExactFieldPresentation.numberField orderEightPresentation.field
  rw [HasFiniteType, SymPlGH.Paper.finiteType_iff_ordinaryFRT]
  exact (SymPlGH.Paper.OpeningPeriod.ordinary_frt_iff_exactFlat_of_isPeriod L
    L.isPeriod_period).2 (orderEight_exactFlat _)

/-- `C ⊗ ε` has finite type, by the two-terminal criterion. -/
theorem orderEightTwin_hasFiniteType :
    HasFiniteType orderEightTwinPresentation := by
  obtain ⟨L⟩ := SymPlGH.Paper.ordinaryLift_of_isTwinnedHadamard
    orderEightTwin_isTwinnedHadamard toComplex.toRingHom
  have := SymPlGH.FiniteType.ExactFieldPresentation.numberField orderEightTwinPresentation.field
  rw [HasFiniteType, SymPlGH.Paper.finiteType_iff_ordinaryFRT]
  exact (SymPlGH.Paper.OpeningPeriod.ordinary_frt_iff_exactFlat_of_isPeriod L
    L.isPeriod_period).2 (orderEightTwin_exactFlat _)

/-- The bipartite block `C` has finite type, by the two-terminal criterion. -/
theorem orderEight_hasFiniteTypeBlock :
    HasFiniteTypeBlock gaussianField orderEight := by
  obtain ⟨P⟩ := SymPlGH.Paper.periodicLift_of_isTwinnedHadamardBlock
    orderEight_isTwinnedHadamardBlock toComplex.toRingHom
  have := SymPlGH.FiniteType.ExactFieldPresentation.numberField gaussianField
  show SymPlGH.Paper.FiniteTypeBlock (Matrix.of orderEight)
  rw [SymPlGH.Paper.finiteTypeBlock_iff_sortedFRT]
  exact (SymPlGH.Paper.OpeningPeriod.sorted_frt_iff_exactFlat_of_isPeriod P
    P.isPeriod_period).2 (orderEight_sortedExactFlat _)

/-- The bipartite block `C ⊗ ε` has finite type, by the two-terminal criterion. -/
theorem orderEightTwin_hasFiniteTypeBlock :
    HasFiniteTypeBlock gaussianField orderEightTwin := by
  obtain ⟨P⟩ := SymPlGH.Paper.periodicLift_of_isTwinnedHadamardBlock
    orderEightTwin_isTwinnedHadamardBlock toComplex.toRingHom
  have := SymPlGH.FiniteType.ExactFieldPresentation.numberField gaussianField
  show SymPlGH.Paper.FiniteTypeBlock (Matrix.of orderEightTwin)
  rw [SymPlGH.Paper.finiteTypeBlock_iff_sortedFRT]
  exact (SymPlGH.Paper.OpeningPeriod.sorted_frt_iff_exactFlat_of_isPeriod P
    P.isPeriod_period).2 (orderEightTwin_sortedExactFlat _)

end SymPlGH.Paper.OrderEight
