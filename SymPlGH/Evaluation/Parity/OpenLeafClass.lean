module

public import SymPlGH.Evaluation.Parity.OpenLeafValue

/-!
# The leaf rule at an open boundary

See Lemma 16.7: for any desired
`W(2r)` at most `L - 1` leaves bring the left degree to `r mod L`, and
`W(0)/t` gives a plain sum. Bare left labels are recovered by restriction to
one representative per class and division by its phase to twice the degree.

For the sorted sheet `B(x, α) = μ β_x² G(i(x), α)`, with `G` of row sums one,
the physical sorted tensor of the leaf graph at two row-shore marks is a
nonzero constant times a root of unity times the pure-block tensor of the
query with the moment weights (`exists_rowTensor_of_blockQuery`): summing a
left vertex of degree `d` over the physical colours of its class gives
`W(2d)`, each leaf adds one to `d` at the cost of the row sum `μ β_x²`, and at
a pinned mark the colour is fixed and only the phase `β_x^{2d}` remains.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom PlanarHom.MultiGraph SymPlGH SymPlGH.FiniteType
open SymPlGH.TwoSorted SymPlGH.ProjectingSpider SymPlGH.GHStatement SymPlGH.Hardness.Ordinary
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {q : ℕ} {P : Presentation q} (L : OrdLift P)
variable (query : PlaneInput) (ports : Fin 2 ↪ Fin query.val.leftVertices)

/-- The degree of a left vertex in the query. -/
def qdeg (a : Fin query.val.leftVertices) : ℕ :=
  (Finset.univ.filter fun e => qleft query e = a).card

/-- The class-level block tensor of the query, without vertex weights. -/
def qblock (G : Matrix (Fin L.order) (Fin L.order) ℂ) (left : Fin query.val.leftVertices → Fin L.order) : ℂ :=
  ∑ Y : Fin query.val.rightVertices → Fin L.order, ∏ e, G (left (qleft query e)) (Y (qright query e))

open SymPlGH.ProjectingSpider.ReverseFaceOrderedTensor (pinRows)

/-- The pure-block tensor of the query as a sum over left class colours. -/
theorem blockTensor_eq (G : Matrix (Fin L.order) (Fin L.order) ℂ) (scale : ℂ)
    (paid : Fin query.val.leftVertices → Fin L.order → ℂ) (pin : Fin 2 → Fin L.order) :
    reverseFaceBlockTensor (scale • G) query ports paid pin =
      scale ^ query.val.edges.length * ∑ left : Fin query.val.leftVertices → Fin L.order,
        (∏ a, paid a (left a) * ∏ i, if ports i = a then (if pin i = left a then (1 : ℂ) else 0) else 1) *
          qblock L query G left := by
  classical
  unfold reverseFaceBlockTensor weightedEdgeTableValue qblock
  simp only [pinRows, Finset.prod_const_one, mul_one, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun left _ => Finset.sum_congr rfl fun Y _ => ?_
  ring_nf

/-- Pinning the ports, written vertex by vertex. -/
theorem prod_pins {A C : Type} [Fintype A] [DecidableEq A] [DecidableEq C] (pts : Fin 2 ↪ A)
    (X : A → C) (x : Fin 2 → C) :
    (∏ i, if X (pts i) = x i then (1 : ℂ) else 0) =
      ∏ a, ∏ i, if pts i = a then (if X a = x i then (1 : ℂ) else 0) else 1 := by
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_ite_eq Finset.univ (pts i)]
  simp

/-- **The physical leaf tensor on classes.** -/
theorem leafTensor_classes (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K) (μ : ℂ)
    (G : Matrix (Fin L.order) (Fin L.order) ℂ) (hrow : ∀ c, ∑ r, G c r = 1)
    (hB : ∀ x α, F.complexEmbedding (B x α) = μ * L.rowPhase x ^ 2 * G (L.rowClass x) α)
    (k : Fin query.val.leftVertices → ℕ) (x : Fin 2 → Fin q) :
    F.complexEmbedding (leafTensor query ports k (Matrix.of B) (fun i => Sum.inl (x i))) =
      μ ^ (query.val.edges.length + Fintype.card (LeafSite query k)) *
        ∑ left : Fin query.val.leftVertices → Fin L.order,
          (∏ a, ∑ y, if L.rowClass y = left a then
            (∏ i, if ports i = a then (if y = x i then (1 : ℂ) else 0) else 1) *
              (L.rowPhase y ^ 2) ^ (qdeg query a + k a) else 0) * qblock L query G left := by
  unfold leafTensor
  rw [typed_reindexOrderedPorts (leafGraph query k) (leafPorts query ports k) _ shoreOf
    (leafSort query k) (fun i => rfl), leaf_sum]
  have regroup := sum_regroup_classes L.rowClass
    (fun a y => (∏ i, if ports i = a then (if y = x i then (1 : ℂ) else 0) else 1) *
      (L.rowPhase y ^ 2) ^ (qdeg query a + k a)) (qblock L query G)
  refine Eq.trans ?_ (congrArg (fun z => μ ^ (query.val.edges.length + Fintype.card (LeafSite query k)) * z)
    regroup)
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [map_mul, map_sum, map_prod, Matrix.of_apply, hB]
  have leaves (s : LeafSite query k) :
      (∑ α, μ * L.rowPhase (X s.1) ^ 2 * G (L.rowClass (X s.1)) α) = μ * L.rowPhase (X s.1) ^ 2 := by
    rw [← Finset.mul_sum, hrow, mul_one]
  simp only [leaves]
  have pins : (∏ i, F.complexEmbedding (if X (ports i) = x i then 1 else 0)) =
      ∏ v, ∏ i, if ports i = v then (if X v = x i then (1 : ℂ) else 0) else 1 := by
    rw [← prod_pins ports X x]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have edges : (∑ Y : Fin query.val.rightVertices → Fin L.order, ∏ e,
      μ * L.rowPhase (X (qleft query e)) ^ 2 * G (L.rowClass (X (qleft query e))) (Y (qright query e))) =
      μ ^ query.val.edges.length * (∏ v, (L.rowPhase (X v) ^ 2) ^ qdeg query v) *
        qblock L query G (L.rowClass ∘ X) := by
    have fib : (∏ e, L.rowPhase (X (qleft query e)) ^ 2) = ∏ v, (L.rowPhase (X v) ^ 2) ^ qdeg query v := by
      rw [← Finset.prod_fiberwise' Finset.univ (qleft query) (fun v => L.rowPhase (X v) ^ 2)]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [Finset.prod_const]
      rfl
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, fib, qblock,
      Finset.mul_sum, Function.comp_apply]
  have leafs : (∏ s : LeafSite query k, μ * L.rowPhase (X s.1) ^ 2) =
      μ ^ Fintype.card (LeafSite query k) * ∏ v, (L.rowPhase (X v) ^ 2) ^ k v := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.prod_sigma]
    refine congrArg (HMul.hMul _) ?_
    refine Finset.prod_congr rfl fun v _ => ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [pins, edges, leafs]
  simp only [pow_add, Finset.prod_mul_distrib]
  ring

/-- The moment of order zero is the class size. -/
theorem liftMoment_zero (j : Fin L.order) : liftMoment L j 0 = (L.rowSize : ℂ) := by
  simp only [liftMoment, pow_zero, Finset.sum_boole]
  rw [← L.row_card j, Fintype.card_subtype]

/-- A moment weight of the query is a nonzero multiple of an even moment. -/
theorem exists_evenMoment_of_paid (w : Fin L.order → ℂ)
    (hw : w = (fun _ => 1) ∨ ∃ d : ℕ, w = fun i => liftMoment L i (2 * d)) :
    ∃ (m : ℕ) (c : ℂ), c ≠ 0 ∧ ∀ j, liftMoment L j (2 * m) = c * w j := by
  rcases hw with rfl | ⟨d, rfl⟩
  · exact ⟨0, L.rowSize, Nat.cast_ne_zero.mpr L.rowSize_pos.ne', fun j => by
      rw [mul_zero, liftMoment_zero, mul_one]⟩
  · exact ⟨d, 1, one_ne_zero, fun j => (one_mul _).symm⟩

/-- Periodicity of the even moments. -/
theorem liftMoment_period_shift (j : Fin L.order) (d m : ℕ) :
    liftMoment L j (2 * (L.period * d + m)) = liftMoment L j (2 * m) := by
  have hper : ∀ x, L.rowPhase x ^ L.period = 1 := fun x => L.toPeriodicLift.rowPhase_pow_period x
  rw [← liftMoment_mod L hper, ← liftMoment_mod L hper j (2 * m)]
  congr 1
  rw [mul_add, show 2 * (L.period * d) = L.period * (2 * d) by ring, Nat.mul_add_mod]

/-- **The leaf rule at an open boundary** (for Theorem 16.8): the physical sorted tensor
of the leaf graph is a nonzero constant times a root of unity times the
pure-block tensor of the query with its moment weights. -/
theorem exists_rowTensor_of_blockQuery (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K)
    (μ : ℂ) (hμ : μ ≠ 0) (G : Matrix (Fin L.order) (Fin L.order) ℂ) (hrow : ∀ c, ∑ r, G c r = 1)
    (hB : ∀ x α, F.complexEmbedding (B x α) = μ * L.rowPhase x ^ 2 * G (L.rowClass x) α)
    (scale : ℂ) (hscale : scale ≠ 0) (paid : Fin query.val.leftVertices → Fin L.order → ℂ)
    (ordered : query.HasOrderedBoundary (ports.trans Function.Embedding.inl))
    (hpaid : ∀ a, paid a = (fun _ => 1) ∨ ∃ d : ℕ, paid a = fun i => liftMoment L i (2 * d))
    (hports : ∀ i, paid (ports i) = fun _ => 1) :
    ∃ f ∈ rowTensors (Matrix.of B) 2, ∃ κ : ℂ, κ ≠ 0 ∧ ∃ A : (Fin 2 → Fin q) → ℂ,
      (∀ x, A x ^ L.period = 1) ∧
      ∀ x, F.complexEmbedding (f fun i => Sum.inl (x i)) =
        κ * A x * reverseFaceBlockTensor (scale • G) query ports paid (L.rowClass ∘ x) := by
  classical
  choose m c hc hm using fun a => exists_evenMoment_of_paid L (paid a) (hpaid a)
  let k : Fin query.val.leftVertices → ℕ := fun a =>
    if ∃ i, ports i = a then 0 else (L.period - 1) * qdeg query a + m a
  let A : (Fin 2 → Fin q) → ℂ := fun x => ∏ a,
    if h : ∃ i, ports i = a then (L.rowPhase (x h.choose) ^ 2) ^ qdeg query a else 1
  refine ⟨leafTensor query ports k (Matrix.of B), leafTensor_mem query ports k _ ordered,
    μ ^ (query.val.edges.length + Fintype.card (LeafSite query k)) * (scale ^ query.val.edges.length)⁻¹ *
      ∏ a, (if ∃ i, ports i = a then 1 else c a), ?_, A, ?_, fun x => ?_⟩
  · refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hμ) (inv_ne_zero (pow_ne_zero _ hscale)))
      (Finset.prod_ne_zero_iff.mpr fun a _ => ?_)
    split_ifs
    · exact one_ne_zero
    · exact hc a
  · intro x
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun a _ => ?_
    split_ifs
    · rw [show ((L.rowPhase (x _) ^ 2) ^ qdeg query a) ^ L.period =
          (L.rowPhase (x _) ^ L.period) ^ (2 * qdeg query a) by ring,
        L.toPeriodicLift.rowPhase_pow_period, one_pow]
    · exact one_pow _
  have vertex (a : Fin query.val.leftVertices) (j : Fin L.order) :
      (∑ y, if L.rowClass y = j then
        (∏ i, if ports i = a then (if y = x i then (1 : ℂ) else 0) else 1) *
          (L.rowPhase y ^ 2) ^ (qdeg query a + k a) else 0) =
      ((if ∃ i, ports i = a then 1 else c a) *
        (if h : ∃ i, ports i = a then (L.rowPhase (x h.choose) ^ 2) ^ qdeg query a else 1)) *
        (paid a j * ∏ i, if ports i = a then (if (L.rowClass ∘ x) i = j then (1 : ℂ) else 0) else 1) := by
    by_cases hp : ∃ i, ports i = a
    · obtain ⟨i₀, rfl⟩ := hp
      have hch : (⟨i₀, rfl⟩ : ∃ i, ports i = ports i₀).choose = i₀ :=
        ports.injective (⟨i₀, rfl⟩ : ∃ i, ports i = ports i₀).choose_spec
      have one (f : Fin 2 → ℂ) : (∏ i, if ports i = ports i₀ then f i else 1) = f i₀ := by
        simp only [ports.injective.eq_iff]
        rw [Finset.prod_ite_eq' Finset.univ i₀]
        simp
      have hex : ∃ i, ports i = ports i₀ := ⟨i₀, rfl⟩
      have hk : k (ports i₀) = 0 := by simp only [k, hex, ite_true]
      simp only [one, hk, add_zero, hports i₀, one_mul, hex, dite_true, ite_true, hch, Function.comp_apply]
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single (x i₀)]
      · by_cases hj : L.rowClass (x i₀) = j <;> simp [hj]
      · intro y _ hy
        simp [hy]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hk : k a = (L.period - 1) * qdeg query a + m a := by simp only [k, hp, ite_false]
      have none (f : Fin 2 → ℂ) : (∏ i, if ports i = a then f i else 1) = 1 :=
        Finset.prod_eq_one fun i _ => by
          have ne : ports i ≠ a := fun h => hp ⟨i, h⟩
          simp [ne]
      simp only [none, hk, hp, ite_false, dite_false, mul_one, one_mul]
      obtain ⟨P', hP'⟩ : ∃ P', L.period = P' + 1 :=
        ⟨L.period - 1, (Nat.succ_pred_eq_of_pos L.toPeriodicLift.period_pos).symm⟩
      have e : qdeg query a + ((L.period - 1) * qdeg query a + m a) = L.period * qdeg query a + m a := by
        rw [hP', Nat.add_sub_cancel]
        ring
      rw [e, ← hm a j, ← liftMoment_period_shift L j (qdeg query a) (m a)]
      unfold liftMoment
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← pow_mul]
  rw [leafTensor_classes L query ports F B μ G hrow hB k x, blockTensor_eq L query ports G scale paid]
  simp only [vertex, Finset.prod_mul_distrib, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  field_simp
  ring

end SymPlGH.Evaluation.Parity
